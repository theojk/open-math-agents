"""Run with python3 -B tests/test_sierpinski_global345.py."""

import json
from pathlib import Path
import subprocess
import sys
import unittest

RESEARCH = Path(__file__).resolve().parents[1] / "research"
sys.path.insert(0, str(RESEARCH))

from sierpinski_check_factor_pairs import SOURCE
from sierpinski_check_global345 import direct_pair_rows


class Global345Test(unittest.TestCase):
    def test_direct_exclusion_export(self):
        output = subprocess.check_output(
            [sys.executable, "-B", str(RESEARCH / "sierpinski_check_global345.py"), "--json"],
            text=True,
        )
        result = json.loads(output)
        self.assertEqual(result["direct_cell_count"], 295)
        self.assertEqual(
            result["surviving_mod345"],
            [0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342],
        )
        self.assertEqual(len(result["admissible_mod345"]), 20)
        self.assertEqual(len(result["direct_pair_rows"]), 16)
        for row in result["direct_pair_rows"]:
            self.assertEqual(row["residue"], row["factor"] * row["cofactor_residue"])

    def test_direct_pair_row_checks_quadratic_coefficient(self):
        covers = json.loads(SOURCE.read_text())
        row = next(row for stage in covers["209"]["stages"] for row in stage["rows"]
                   if (row["l"], row["j"]) == (15, 13))
        row["poly"][1][2] = str(int(row["poly"][1][2]) + 1)
        with self.assertRaises(AssertionError):
            direct_pair_rows(covers)


if __name__ == "__main__":
    unittest.main()
