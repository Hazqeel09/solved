"""Tests for multi-beam converging Gaussian optics, voxel contrast, and pointing-jitter bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.voxel_optics import (
    beam_separation_distance,
    gaussian_axial_irradiance,
    max_pointing_offset_for_retention,
    multibeam_contrast_ratio,
    pointing_jitter_fluence,
    rayleigh_range,
)


class VoxelOpticsTests(unittest.TestCase):
    def test_gaussian_envelope_and_half_peak_rayleigh(self) -> None:
        p0, w0, lam = 1.0, 5e-4, 1.55e-6
        z_r = rayleigh_range(w0, lam)
        i_peak = gaussian_axial_irradiance(p0, w0, lam, 0.0)
        i_zr = gaussian_axial_irradiance(p0, w0, lam, z_r)
        self.assertAlmostEqual(i_zr, i_peak / 2.0, places=12)
        self.assertLess(gaussian_axial_irradiance(p0, w0, lam, 2.0 * z_r), i_zr)

    def test_multibeam_contrast_and_separation(self) -> None:
        c0 = multibeam_contrast_ratio(Fraction(8), Fraction(0), Fraction(1, 2))
        c1 = multibeam_contrast_ratio(Fraction(8), Fraction(1, 2), Fraction(1, 2))
        self.assertEqual(c0, Fraction(8))
        self.assertEqual(c1, Fraction(16))

        z_sep = beam_separation_distance(Fraction(1, 2000), Fraction(2), Fraction(2, 5))
        self.assertEqual(z_sep, Fraction(1, 200))

    def test_pointing_jitter_strehl_and_tolerance(self) -> None:
        w = 1e-3
        eta = 0.8
        d_max = max_pointing_offset_for_retention(w, eta)
        phi_tot = pointing_jitter_fluence(10.0, w, [d_max, -d_max, d_max / 2.0, 0.0])
        self.assertGreaterEqual(phi_tot, 4.0 * 10.0 * eta - 1e-12)
        self.assertLessEqual(phi_tot, 4.0 * 10.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            rayleigh_range(0.0, 1.5e-6)
        with self.assertRaises(ValueError):
            multibeam_contrast_ratio(Fraction(1, 2), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            max_pointing_offset_for_retention(1e-3, 1.0)


if __name__ == "__main__":
    unittest.main()
