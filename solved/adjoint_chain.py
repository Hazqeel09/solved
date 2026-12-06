"""Weighted forward + backward rematerialisation on chains of blocks: exhaustive oracle.

A *block* is ``(in_weight, ops)`` with ops ``(name, inputs, weight, cost, scratch, has_params,
saves)``: ``inputs`` and ``saves`` name ops of the block or ``"in"``; the last op is the block
output. The training graph has the forward ops, a backward node for every tensor (it reads the
gradient of each consumer and the tensors that consumer saves) and an emitted parameter-gradient
sink for each op with parameters. The input ``x0`` and the seed gradient ``g_L`` are sources; every
other node may be recomputed any number of times. A step computing ``v`` needs all its
predecessors resident and peaks at resident weight + ``w(v)`` + scratch (no sliding); deleting is
free. ``training_min_time`` is the least total cost with peak at most ``cap`` over **all**
schedules, found by Dijkstra over (resident set, emitted set); it is exponential in the number of
nodes and meant for graphs of about twenty nodes.
"""

import heapq

BACKWARD_SCALE = 2


def training_graph(blocks):
    """Return ``(names, preds, weights, costs, scratch, emit)`` of the whole training graph."""
    count = len(blocks)
    names, preds, weights, costs, scratch, emit = [], [], [], [], [], []

    def add(name, parents, weight, cost, scr=0):
        names.append(name)
        preds.append(parents)
        weights.append(weight)
        costs.append(cost)
        scratch.append(scr)

    add("x0", [], blocks[0][0], 0)
    add(f"g{count}", [], blocks[-1][1][-1][2], 0)
    for i, (_, ops) in enumerate(blocks, 1):
        last = ops[-1][0]

        def fwd(v, i=i, last=last):
            return f"x{i - 1}" if v == "in" else (f"x{i}" if v == last else f"{i}.{v}")

        for op in ops:
            add(fwd(op[0]), [fwd(p) for p in op[1]], op[2], op[3], op[4])
    for i in range(count, 0, -1):
        win, ops = blocks[i - 1]
        last = ops[-1][0]
        by_name = {op[0]: op for op in ops}
        consumers = {"in": [], **{op[0]: [] for op in ops}}
        for op in ops:
            for p in op[1]:
                consumers[p].append(op[0])

        def fwd(v, i=i, last=last):
            return f"x{i - 1}" if v == "in" else (f"x{i}" if v == last else f"{i}.{v}")

        def grad(v, i=i, last=last):
            return f"g{i}" if v == last else (f"g{i - 1}" if v == "in" else f"{i}.b:{v}")

        for v in [op[0] for op in ops][::-1][1:] + ["in"]:
            parents = []
            for u in consumers[v]:
                parents.append(grad(u))
                parents += [fwd(s) for s in by_name[u][6]]
            if v == "in":
                weight, cost, scr = win, max([by_name[u][3] for u in consumers["in"]] + [1]), 0
            else:
                weight, cost, scr = by_name[v][2], by_name[v][3], by_name[v][4]
            add(grad(v), list(dict.fromkeys(parents)), weight, BACKWARD_SCALE * cost, scr)
        for op in ops:
            if op[5]:
                parents = list(dict.fromkeys([grad(op[0]), *[fwd(s) for s in op[6]]]))
                add(f"{i}.pg:{op[0]}", parents, 0, BACKWARD_SCALE * op[3])
                emit.append(len(names) - 1)
    return names, preds, weights, costs, scratch, emit


def training_min_time(blocks, cap):
    """Least total cost with peak at most ``cap`` over all schedules, or ``None``."""
    names, preds, weights, costs, scratch, emit = training_graph(blocks)
    index = {name: i for i, name in enumerate(names)}
    n = len(names)
    pred_mask = [sum(1 << index[p] for p in ps) for ps in preds]
    emit_bit = {v: k for k, v in enumerate(emit)}
    all_emitted = (1 << len(emit)) - 1
    start = (1 << index["x0"]) | (1 << index[f"g{len(blocks)}"])
    goal = 1 << index["g0"]
    best = {(start, 0): 0}
    heap = [(0, start, 0)]
    while heap:
        time, resident, emitted = heapq.heappop(heap)
        if best.get((resident, emitted)) != time:
            continue
        if resident & goal and emitted == all_emitted:
            return time
        held = sum(weights[i] for i in range(n) if resident >> i & 1)
        for v in range(n):
            if resident >> v & 1:
                nxt, ntime = (resident ^ (1 << v), emitted), time
            else:
                if costs[v] == 0 or pred_mask[v] & resident != pred_mask[v]:
                    continue
                if v in emit_bit and emitted >> emit_bit[v] & 1:
                    continue
                if held + weights[v] + scratch[v] > cap:
                    continue
                if v in emit_bit:
                    nxt = (resident, emitted | 1 << emit_bit[v])
                else:
                    nxt = (resident | 1 << v, emitted)
                ntime = time + costs[v]
            if ntime < best.get(nxt, ntime + 1):
                best[nxt] = ntime
                heapq.heappush(heap, (ntime, *nxt))
    return None


def _op(name, inputs, weight, cost, scratch, params, saves):
    return (name, tuple(inputs), weight, cost, scratch, bool(params), tuple(saves))


LOSS = _op("l", ["in"], 0, 1, 0, 0, ["in", "l"])

# Three instances from a randomised search in which the optimum over all schedules is strictly
# below the optimum over persistent schedules with contiguous backward episodes (a block-chain
# dynamic program in the style of Beaumont et al., arXiv 1911.13214). Each entry is
# (blocks, cap, optimum over all schedules).
BREAKERS = {
    # a block input is regenerated just in time inside a later backward episode, and the
    # by-products of that regeneration are reused
    "cross_block_regeneration": (
        [
            (
                1,
                [
                    _op("o0", ["in"], 1, 3, 1, 1, ["in", "o0"]),
                    _op("o1", ["o0", "in"], 3, 2, 0, 1, ["o0", "in", "o1"]),
                ],
            ),
            (
                3,
                [
                    _op("o0", ["in"], 3, 1, 0, 0, ["in"]),
                    _op("o1", ["o0"], 4, 2, 1, 0, ["o0", "o1"]),
                ],
            ),
            (4, [LOSS]),
        ],
        15,
        42,
    ),
    # a block input is regenerated from the previous block's partially stored internals
    "regeneration_from_stored_set": (
        [
            (
                3,
                [
                    _op("o0", ["in"], 3, 3, 1, 0, ["in"]),
                    _op("o1", ["in", "o0"], 1, 1, 0, 1, ["o0", "o1"]),
                ],
            ),
            (
                1,
                [
                    _op("o0", ["in"], 3, 3, 0, 0, ["in", "o0"]),
                    _op("o1", ["o0"], 4, 2, 1, 0, ["o0"]),
                ],
            ),
            (4, [LOSS]),
        ],
        17,
        39,
    ),
    # a checkpoint is dropped and recomputed later (non-persistent), on a chain of one-op blocks
    "non_persistent_checkpoint": (
        [
            (3, [_op("o", ["in"], 4, 2, 0, 0, ["in"])]),
            (4, [_op("o", ["in"], 1, 1, 0, 0, [])]),
            (1, [_op("o", ["in"], 2, 3, 0, 1, ["in"])]),
            (2, [_op("o", ["in"], 3, 3, 0, 0, ["in"])]),
            (3, [LOSS]),
        ],
        10,
        42,
    ),
}
