import BHW.Mid.Check
import BHW.Mid.Caps

/-! # The checks for the `i`-th representative -/

namespace BHW

def c1 (i : ℕ) : Bool := chk1 (reps.getD i 0) (dat.getD i (0, [])).1
def c2 (i : ℕ) : Bool := chk2 (reps.getD i 0) (dat.getD i (0, [])).2

end BHW
