import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
namespace BL.Arithmetic
/-- Degree d = 1 + k/f. Clear the denominator in the two Moore bounds. -/
def six (f k : ℕ) := 2*(f*f + k*f + k*k)
def seven (f k : ℕ) := f^3 + (f+k)*(f*f + k*f + k*k)

def passes (D f z r : ℕ) : Bool :=
  let k := 5*f + 2*r - 7*D
  decide (f < k ∧
    (f^3 < six f k ∨
      (D = 6 ∧ ((42 ≤ f ∧ f ≤ 46) ∨
        (12 ≤ f ∧ f ≤ 14 ∧
          ((z = 0 ∧ r ≤ 1 ∧ f^4 < seven f (5*f-42)) ∨
          (0 < z ∧ z ≤ 2 ∧ r = 0 ∧ f^3 < six f (5*f-36))))))))

def region (D f z : ℕ) :=
  (List.range ((D-z)*(D-z-1)/2+1)).all (passes D f z)

def checkD (D : ℕ) :=
  (List.range (D/2+1)).all fun z =>
    (List.range 49).all fun f => decide (f+D < 18+z ∨ 49+z < f+D) || region D f z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem cleared : checkD 2 && checkD 4 && checkD 6 := by decide +kernel

theorem jump4 {m e old z r D f : ℕ} (lo : 27 ≤ 2*m+e) (hi : 2*m+e ≤ 89)
    (parity : e ≤ 1) (before : old ≤ 1) (defD : D = 4+2*e-2*old)
    (zz : z ≤ D/2) (defF : f = m+e+4-D+z) (ry : r ≤ (D-z)*(D-z-1)/2) :
    passes D f z r = true := by
  have a : D = 2 ∨ D = 4 ∨ D = 6 := by omega
  have b : checkD D = true := by
    have := cleared
    simp only [Bool.and_eq_true] at this
    rcases a with h|h|h <;> rw [h] <;> simp [this.1.1,this.1.2,this.2]
  unfold checkD at b
  have q := List.all_eq_true.mp b z (List.mem_range.mpr (by omega))
  have p := List.all_eq_true.mp q f (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at p
  have s : region D f z = true := p.resolve_left (by omega)
  exact List.all_eq_true.mp s r (List.mem_range.mpr (by omega))
end BL.Arithmetic
