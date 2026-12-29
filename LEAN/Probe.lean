import Symmetry
open Finset BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Graph
def trial (e : ℕ) (z : Bool) :=
  options (rootTable (0 : Nat) 1 2 e) (single z ∅)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem rootLengths :
    (trial 0 false).length = 4 ∧ (trial 0 true).length = 5 ∧
    (trial 1 false).length = 4 ∧ (trial 1 true).length = 4 := by
  decide +kernel
#print axioms rootLengths
end BL.Graph
