import BHW.Hand.Main
import BHW.Mid.Middle

/-! # The theorem on `τ(k)` -/

open Finset

namespace BHW

/-- For `k ≥ 4` one has `τ(k) = 2^(k-4)`, and the caps that attain it are exactly the images under `GL(k,2)` of
the blown-up Clebsch cap. -/
theorem bhw (k : ℕ) (hk : 4 ≤ k) : tau k = 2 ^ (k - 4) ∧
    ∀ S : Finset (V k), IsCap S →
      (t S = 2 ^ (k - 4) ↔ ∃ g : V k ≃ₗ[ZMod 2] V k, S = (clebschBlowup k).image g) :=
  bhw_of_middle middle k hk

end BHW
