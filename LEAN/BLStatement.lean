import BLFinal
import Mathlib.Data.Set.Card

namespace BL
universe u

/-- An independent formulation in terms of a finite type and its adjacency relation. -/
theorem internal_of_relation {V : Type u} [Finite V]
    (R : V → V → Prop) (hR : Symmetric R) (hloop : Irreflexive R)
    (hdeg : ∀ x, {y | R x y}.ncard = 8) (hn : 16 ≤ Nat.card V) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      (∀ x ∈ A, 4 ≤ {y | y ∈ A ∧ R x y}.ncard) ∧
      (∀ x ∈ B, 4 ≤ {y | y ∈ B ∧ R x y}.ncard) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let G : Graph V := {
    adj := fun x y => if R x y then 1 else 0
    simple := by intro x y; split <;> decide
    sym := by
      intro x y
      have h : R x y ↔ R y x := ⟨fun p => hR p, fun p => hR p⟩
      simp only [h]
    loop := by intro x; simp [hloop x] }
  have count (S : Finset V) (x : V) :
      {y | y ∈ S ∧ R x y}.ncard = G.deg S x := by
    have e : {y | y ∈ S ∧ R x y} = (↑(S.filter (R x)) : Set V) := by
      ext y
      simp
    rw [e,Set.ncard_coe_Finset,Finset.card_filter]
    rfl
  have reg : G.regular8 := by
    intro x
    rw [← count]
    simpa using hdeg x
  obtain ⟨S,⟨a,d⟩,⟨b,e⟩⟩ := banLinial V G reg (by rwa [Nat.card_eq_fintype_card] at hn)
  refine ⟨↑S,↑(Sᶜ),Finset.coe_nonempty.mpr a,Finset.coe_nonempty.mpr b,?_,?_,?_,?_⟩
  · rw [Finset.coe_compl]; exact disjoint_compl_right
  · rw [Finset.coe_compl]; exact Set.union_compl_self _
  · intro x hx
    exact (d x hx).trans_eq (count S x).symm
  · intro x hx
    exact (e x hx).trans_eq (count Sᶜ x).symm

end BL
