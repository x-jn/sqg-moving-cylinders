"""Check the Mathlib-only benchmark against the lift specification."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
spec = (root / 'PartialSQG/Spec.lean').read_text()
suffix = 'end PartialSQG\n'
assert spec.endswith(suffix)
src = spec.removesuffix(suffix) + '''/-! These placeholders are isolated Comparator inputs. -/
theorem moving_cylinders : liftTheorem := by sorry
theorem dissipative_sqg : viscousTheorem := by sorry
theorem covering_count : countTheorem := by sorry
theorem exceptional_times : sliceTheorem := by sorry

end PartialSQG
'''
target = root / 'Challenge.lean'
if sys.argv[1:] == ['--write']:
    target.write_text(src)
elif sys.argv[1:] or target.read_text() != src:
    raise SystemExit('Challenge.lean differs from the independent specification')
