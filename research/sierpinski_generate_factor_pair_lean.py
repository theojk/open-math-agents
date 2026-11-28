#!/usr/bin/env python3
"""Print the generated Lean declarations for the checked factor-pair data."""

from hashlib import sha256
import json

from sierpinski_check_factor_pairs import SOURCE, TYPE_I, TYPE_II, canonical

DIGEST = "e338c37d6bd05749bc0efd7d42f464e50cc2ebec0407e6188eade8adf0c8898c"


def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"


def lean_tuple(*fields):
    return "⟨" + ", ".join(map(str, fields)) + "⟩"


def row(period, residue, kind, polys):
    assert kind in TYPE_I | TYPE_II
    return lean_tuple(period, residue, str(kind in TYPE_I).lower(),
                      *(lean_list(canonical(map(int, coeffs))) for coeffs in polys))


def stages(cover):
    for stage in cover["stages"]:
        ell = stage["q"]
        witness = cover["finite"][str(ell)]
        finite = row(0, ell, witness["kind"], ([witness[key]] for key in "rskhw"))
        rows = [row(r["l"], r["j"], r["type"], r["poly"]) for r in stage["rows"]]
        rendered = "[\n        " + ",\n        ".join(rows) + "],\n      " if rows else "[], "
        yield f"⟨{ell}, {lean_list(stage['remain'])}, {rendered}{finite}⟩"


def main():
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


if __name__ == "__main__":
    main()
