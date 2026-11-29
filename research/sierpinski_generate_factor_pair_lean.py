#!/usr/bin/env python3
"""Print the generated Lean declarations for the checked factor-pair data."""

import argparse
from hashlib import sha256
import json

from sierpinski_check_437 import CHECKPOINT
from sierpinski_check_factor_pairs import SOURCE, TYPE_I, TYPE_II, canonical

DIGEST = "e338c37d6bd05749bc0efd7d42f464e50cc2ebec0407e6188eade8adf0c8898c"
LIFT_DIGEST = "eef8412a59e672103fd311cef3558ee35b9cbd82f4cbed44acc80f0c01d28c3f"


def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"


def lean_tuple(*fields):
    return "⟨" + ", ".join(map(str, fields)) + "⟩"


def row(period, residue, kind, polys):
    assert kind in TYPE_I | TYPE_II
    return lean_tuple(period, residue, str(kind in TYPE_I).lower(),
                      *(lean_list(canonical(map(int, coeffs))) for coeffs in polys))


def stage_rows(stage):
    rows = [row(r["l"], r["j"], r["type"], r["poly"]) for r in stage["rows"]]
    return "[\n        " + ",\n        ".join(rows) + "]" if rows else "[]"


def stages(cover):
    for stage in cover["stages"]:
        ell = stage["q"]
        witness = cover["finite"][str(ell)]
        finite = row(0, ell, witness["kind"], ([witness[key]] for key in "rskhw"))
        rows = stage_rows(stage)
        separator = ", " if rows == "[]" else ",\n      "
        yield f"⟨{ell}, {lean_list(stage['remain'])}, {rows}{separator}{finite}⟩"


def print_base():
    raw = SOURCE.read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    covers = json.loads(raw)
    pairs = [f"({factor}, {cover['stages'][-1]['M']})" for factor, cover in covers.items()]
    print("/-- The factor-pair products and their final stage moduli. -/")
    print("def moduli : List (ℕ × ℕ) :=")
    lines = [", ".join(pairs[i:i + 4]) for i in range(0, len(pairs), 4)]
    print("  [" + ",\n    ".join(lines) + "]\n")
    print("private def stages : ℕ → List Stage")
    for factor, cover in covers.items():
        print(f"  | {factor} => [\n    " + ",\n    ".join(stages(cover)) + "]")
    print("  | _ => []")


def print_437_lifts():
    # Match the LF Git blob even when the checkout uses CRLF.
    raw = CHECKPOINT.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == LIFT_DIGEST
    declarations = []
    for stage in json.loads(raw):
        ell = stage["q"]
        declarations.append(
            f"private def stage{ell} : ResidueStage :=\n"
            f"  ⟨{ell}, {lean_list(stage['remain'])}, {stage_rows(stage)}⟩"
        )
    print("\n\n".join(declarations))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lift-437", action="store_true", help="generate the d=437 lift")
    if parser.parse_args().lift_437:
        print_437_lifts()
    else:
        print_base()


if __name__ == "__main__":
    main()
