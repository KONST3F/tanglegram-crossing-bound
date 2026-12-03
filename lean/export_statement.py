"""Export the standalone Left to Solve statement from the checked model."""

import argparse
from pathlib import Path


ROOT = Path(__file__).resolve().parent
TARGET = ROOT / "left-to-solve" / "statements" / "tanglegram-bounded-by-bad-quartets.lean"

DECLARATION = """
namespace OMA.S_tanglegram_bounded_by_bad_quartets

/-- The question at the end of §1 of arXiv:2505.00163. -/
theorem main :
    ∃ B : Nat → Nat, ∀ T : Tanglegrams.Tanglegram,
      T.crossingNumber ≤ B T.badQuartets.card := by
  sorry

end OMA.S_tanglegram_bounded_by_bad_quartets
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the exported file is current")
    args = parser.parse_args()
    model = (ROOT / "Tanglegrams" / "Model.lean").read_text(encoding="utf-8")
    expected = "/- Generated from Tanglegrams/Model.lean by export_statement.py. -/\n"
    expected += model.rstrip() + "\n" + DECLARATION
    if args.check:
        if not TARGET.exists() or TARGET.read_text(encoding="utf-8") != expected:
            parser.exit(1, "The standalone Lean statement is not current.\n")
        return
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(expected, encoding="utf-8")


if __name__ == "__main__":
    main()
