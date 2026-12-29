import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
P12, numerical part. We need only the upper bound on the first frame and
the crude incidence estimate on the second. The proof uses no search.
-/

namespace BL.Cross
open Finset

/-- The two rows of the prefix bound E of P12, before maximizing over z. -/
def entry (l r t z : ℤ) : ℤ :=
  if r = 0 then
    min (min 21 (z+10)) (5*z/2) + (l+3-z)*t/(t+1)
  else
    min (min (z+14) (5*z/2)) (24 + max 0 (z-5)*r/(r+1)) +
      (if t < 3 then (l+3-z)*t/(t+1) else l+3-z)

def lowcap (l r t : ℤ) (hl : 0 ≤ l) : ℤ :=
  (Icc 3 (l+3)).sup' (nonempty_Icc.mpr (by omega)) (entry l r t)

/-- E on the minimum frame gives an integral loss beyond the linear bound.
Writing x = 3h+10-l, the conclusion is x(t+2) ≥ 3h+2. -/
theorem first_loss {l h t : ℤ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (h₁ : 2*l+3 ≤ 3*h + lowcap l 0 t hl) :
    3*h+2 ≤ (3*h+10-l)*(t+2) := by
  obtain ⟨z, _, hz⟩ := exists_mem_eq_sup'
    (s := Icc 3 (l+3)) (nonempty_Icc.mpr (by omega)) (entry l 0 t)
  unfold lowcap at h₁
  rw [hz] at h₁
  simp only [entry, if_true] at h₁
  let A := min (min 21 (z+10)) (5*z/2)
  have he : 2*l+3-3*h-A ≤ (l+3-z)*t/(t+1) := by unfold A; omega
  have ha : (2*l+3-3*h-A)*(t+1) ≤ (l+3-z)*t :=
    (Int.mul_le_mul_of_nonneg_right he (by omega)).trans
      (Int.ediv_mul_le _ (by omega))
  have hb : 0 ≤ (z+10-A)*t := Int.mul_nonneg (by unfold A; omega) ht
  have hc : A ≤ 21 := by unfold A; omega
  have id : (3*h+10-l)*(t+2) - (3*h+2) =
      ((l+3-z)*t - (2*l+3-3*h-A)*(t+1)) + (z+10-A)*t + (21-A) := by ring
  omega

private theorem forest {M t : ℤ} (hm : 0 ≤ M) (ht : 0 ≤ t) :
    M*t/(t+1) ≤ M := by
  have a := Int.ediv_mul_le (M*t) (b := t+1) (by omega)
  by_contra e
  have b := Int.mul_le_mul_of_nonneg_right (show M+1 ≤ M*t/(t+1) by omega)
    (show 0 ≤ t+1 by omega)
  rw [show (M+1)*(t+1) = M*t+M+t+1 by ring] at b
  omega

/-- Only the coarse edge bound on the other frame will be needed. -/
theorem second_cap {k r t : ℤ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    lowcap k r t hk ≤ k+17 := by
  obtain ⟨z, hz, he⟩ := exists_mem_eq_sup'
    (s := Icc 3 (k+3)) (nonempty_Icc.mpr (by omega)) (entry k r t)
  have hz' := mem_Icc.mp hz
  have f := forest (M := k+3-z) (by omega) ht
  unfold lowcap
  rw [he]
  unfold entry
  split_ifs <;> omega

/-- Integer obstruction. The two linear inequalities below would follow
from order at least 106, dropping nonnegative terms. -/
theorem obstruction {h t x : ℤ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (loss : 3*h+2 ≤ x*(t+2)) (width : x+t ≤ 6)
    (balance : 42+6*x+2*t ≤ 16*h) : False := by
  have hx : 1 ≤ x := by
    by_contra e
    have := Int.mul_le_mul_of_nonneg_right (show x ≤ 0 by omega)
      (show 0 ≤ t+2 by omega)
    rw [zero_mul] at this
    omega
  have gap := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ 6-x-t by omega)
  have sq := sq_nonneg (x-4)
  have id : 16 - x*(t+2) = x*(6-x-t) + (x-4)^2 := by ring
  have upper : h ≤ 4 := by omega
  have hh4 : h = 4 := by
    by_contra hn
    have hx1 : x = 1 := by omega
    rw [hx1, one_mul] at loss
    omega
  by_cases small : x ≤ 2
  · have aux := Int.mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 6-x by omega)
    have id' : 12 - x*(t+2) = x*(6-x-t) + (2-x)*(6-x) := by ring
    omega
  · have aux := Int.mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ 3*x-4 by omega)
    have gap' := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ 11-3*x-t by omega)
    have id' : 12 - x*(t+2) = x*(11-3*x-t) + (x-3)*(3*x-4) := by ring
    omega

/-- A stronger result than a bound on the loop: neither the cutoff on s
nor the second, opposite crossing penalty is needed. -/
theorem bound105 {n a g s h j l k d : ℤ} (ord : n = 2*a+3+g)
    (hg : 0 ≤ g) (hs : g ≤ s) (hh : 0 ≤ h) (high : h+j ≤ 8)
    (hl : 0 ≤ l) (left : 2*l+3 ≤ 3*h + lowcap l 0 (s-g) hl)
    (right : k+d ≤ 3*j+14)
    (width : a ≤ 10+l+k+d-s) (cross : a ≤ 12+2*l+h-j) : n ≤ 105 := by
  by_contra contra
  exact obstruction hh (show 0 ≤ s-g by omega)
    (first_loss hl (by omega) left) (by omega) (by omega)

/-- Numerical hypotheses of P12 before maximization. No optimization of the
two prefix lengths is required, so the sentinel of maxlow plays no role. -/
structure Crossing (n a s g u h j l k d : ℤ) : Prop where
  ord : n = 2*a+3+g
  p11 : n ≤ 125-2*s+g
  nonneg : 0 ≤ u
  transfers : u ≤ g
  deficit : g ≤ s
  moved : 0 ≤ d ∧ d ≤ u
  heights : 0 ≤ h ∧ 0 ≤ j ∧ h+j ≤ 8
  hl : 0 ≤ l
  hk : 0 ≤ k
  left : 2*l+3 ≤ 3*h + lowcap l 0 (s-g) hl
  right : 2*k+3+d ≤ 3*j + lowcap k (g-u) (s-u) hk
  width : a ≤ 10+l+k+d-s -
    max 0 (max ((k+j+d)-(l+h)-2-s) (g-3-s-((k+j+d)-(l+h))))

theorem crossing105 {n a s g u h j l k d : ℤ} (C : Crossing n a s g u h j l k d) :
    n ≤ 105 := by
  obtain ⟨ord, _, hu, hug, hgs, _, ⟨hh, _, high⟩, hl, hk, left, right, width⟩ := C
  have cap := second_cap (r := g-u) (t := s-u) hk (by omega)
  exact bound105 (k := k) (d := d) ord (by omega) hgs hh high hl left
    (by omega) (by omega) (by omega)

/-- Sharpness only for the numerical hypotheses. This tuple makes no
assertion about the existence of an underlying graph. -/
theorem sharp105 : Crossing 105 50 5 2 0 4 4 19 26 0 := by
  have left : 29 ≤ lowcap 19 0 (5-2) (by decide) := by
    unfold lowcap
    exact le_trans (show 29 ≤ entry 19 0 (5-2) 10 by decide)
      (le_sup' (entry 19 0 (5-2)) (mem_Icc.mpr (by decide)))
  have right : 43 ≤ lowcap 26 (2-0) (5-0) (by decide) := by
    unfold lowcap
    exact le_trans (show 43 ≤ entry 26 (2-0) (5-0) 10 by decide)
      (le_sup' (entry 26 (2-0) (5-0)) (mem_Icc.mpr (by decide)))
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, by decide⟩ <;> omega

#print axioms bound105
#print axioms crossing105
#print axioms sharp105

end BL.Cross

