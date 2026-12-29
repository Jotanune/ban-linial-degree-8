import Mathlib.Algebra.BigOperators.Ring.Finset
import Layer
import Profiles
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def level (H : Finset V) (b : ℕ) := H.filter fun v => G.deg H v = b

omit [DecidableEq V] [Fintype V] in
theorem levelSum (H : Finset V) (b : ℕ) :
    (∑ x ∈ H, if G.deg H x = b then (1 : ℕ) else 0) = (G.level H b).card := by
  rw [← sum_filter]
  simp [level]

omit [DecidableEq V] in
theorem population (h : G.regular8) {H : Finset V} (minH : ∀ v ∈ H, 5 ≤ G.deg H v) :
    (G.level H 5).card + (G.level H 6).card + (G.level H 7).card + (G.level H 8).card = H.card ∧
    5*(G.level H 5).card + 6*(G.level H 6).card + 7*(G.level H 7).card +
      8*(G.level H 8).card = G.total H := by
  let f := fun (i : ℕ) (x : V) => if G.deg H x = i then 1 else 0
  have a : ∀ x ∈ H, f 5 x + f 6 x + f 7 x + f 8 x = 1 ∧
      5*f 5 x + 6*f 6 x + 7*f 7 x + 8*f 8 x = G.deg H x := by
    intro x hx
    have l := minH x hx
    have b := (G.monoDeg (subset_univ H) x).trans_eq (h x)
    have q : G.deg H x = 5 ∨ G.deg H x = 6 ∨ G.deg H x = 7 ∨ G.deg H x = 8 := by omega
    rcases q with p|p|p|p <;> simp [f,p]
  have k := sum_congr (show H = H from rfl)
    (fun x hx => (a x hx).1)
  have w := sum_congr (show H = H from rfl)
    (fun x hx => (a x hx).2)
  simp only [f,sum_add_distrib,← mul_sum,G.levelSum] at k w
  exact ⟨by simpa using k,w⟩

theorem tightBudget (h : G.regular8) {S : Finset V} (c : G.core S) :
    G.cut S ≤ 3*S.card + (G.tight S).card := by
  have a : (∑ _x ∈ S, 5) ≤ ∑ x ∈ S, (G.deg S x + (if G.deg S x = 4 then 1 else 0)) := by
    apply sum_le_sum
    intro x hx
    have := c.2 x hx
    split <;> omega
  rw [sum_add_distrib,G.levelSum] at a
  have b := G.balance h S
  change _ ≤ G.total S + (G.tight S).card at a
  simp only [sum_const] at a
  simp at a
  omega

variable {H L : Finset V} {y : V}

theorem componentSpace (t : G.Component H y L) :
    (L.card = (G.level H 5).card ∨ 6 ≤ H.card - L.card) ∧
    5 ≤ G.deg L y + (H.card - (G.level H 5).card) := by
  let P := G.level H 5
  have i : L ⊆ P := fun v j => mem_filter.mpr ⟨(t.active v j).1,(t.active v j).2.1⟩
  have d : P ⊆ H := filter_subset _ _
  constructor
  · by_cases eq : L = P
    · exact .inl (congrArg card eq)
    right
    have ne : ¬ P ⊆ L := fun k => eq (Subset.antisymm i k)
    obtain ⟨v,j,o⟩ := not_subset.mp ne
    obtain ⟨vH,f⟩ := mem_filter.mp j
    have sub : G.mask v H ⊆ G.mask v (H \ L) := by
      intro u hu
      obtain ⟨k,b⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,fun m => o (t.closed u m v vH f b)⟩,b⟩
    have a := card_le_card sub
    rw [G.maskCard,G.maskCard] at a
    have q := G.degreeBound (H \ L) v (mem_sdiff.mpr ⟨vH,o⟩)
    rw [card_sdiff (i.trans d)] at q
    omega
  have sub : G.mask y H ⊆ G.mask y L ∪ (H \ P) := by
    intro v hv
    obtain ⟨j,b⟩ := mem_filter.mp hv
    by_cases vP : v ∈ P
    · have a := (mem_filter.mp vP).2
      exact mem_union_left _ (mem_filter.mpr ⟨t.closed y t.start v j a ((G.sym v y).trans b),b⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨j,vP⟩)
  have w := (card_le_card sub).trans (card_union_le _ _)
  rw [G.maskCard,G.maskCard,card_sdiff d,(t.active y t.start).2.1] at w
  exact w

theorem coveredProfile (h : G.regular8) (n : 16 ≤ Fintype.card V)
    (u : Fintype.card V ≤ 26) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    (few : G.Fewest (H.erase y)) {q : ℕ} (cq : G.cut (H.erase y) = 2*q) :
    ((G.level H 5).card,(G.level H 6).card,(G.level H 7).card,
      (G.level H 8).card,L.card,G.deg L y) ∈ profiles H.card (q-H.card-4) := by
  obtain ⟨eq,a⟩ := G.population h minH
  obtain ⟨b,c⟩ := G.componentSpace t
  obtain ⟨k,w,d⟩ := G.layerBounds h n hn t minH
  have i : L ⊆ G.level H 5 := fun v j => mem_filter.mpr
    ⟨(t.active v j).1,(t.active v j).2.1⟩
  have li := card_le_card i
  have yc := t.active y t.start
  have z := card_erase_of_mem yc.1
  have p := G.tightBudget h few.core
  rw [G.layerTight t minH t.start,G.maskCard,cq] at p
  have f := G.balance h (H.erase y)
  have g := G.eraseTotal H y yc.1
  rw [yc.2.1] at g
  have e := card_add_card_compl (H.erase y)
  obtain ⟨j,l,_⟩ := G.frameBounds h n hn few.toLeastCore cq
  have card := card_add_card_compl H
  have sub : Hᶜ ⊆ (H.erase y)ᶜ :=
    fun v hv => mem_compl.mpr (fun vv => mem_compl.mp hv (mem_erase.mp vv).2)
  obtain ⟨x,hx,low⟩ := G.outside hn few.core Hᶜ sub (card_pos.mp (by omega))
  have prod := G.layerProduct h n hn t minH few hx low
  apply profileCover
  exact ⟨eq,by omega,by omega,li,by omega,b,k,w,d,c,by omega,prod⟩

theorem reachesP10 (h : G.regular8) (n : 16 ≤ Fintype.card V)
    (u : Fintype.card V ≤ 26) (hn : ¬G.packing) :
    ∃ (H L : Finset V) (y : V) (s : ℕ),
      G.Fewest (H.erase y) ∧ G.Component H y L ∧ (∀ v ∈ H, 5 ≤ G.deg H v) ∧
      G.cut (H.erase y) = 2*(H.card+4+s) ∧
      ((Fintype.card V,H.card,s) ∈ classes 16 24 ∨
       (Fintype.card V,H.card,s) ∈ classes 25 26) ∧
      ((G.level H 5).card,(G.level H 6).card,(G.level H 7).card,
        (G.level H 8).card,L.card,G.deg L y) ∈ profiles H.card s := by
  obtain ⟨S,o⟩ := G.fewestExists h n hn
  obtain ⟨q,cq⟩ := G.halfCut h S
  obtain ⟨y,hy,dy⟩ := G.lowOutside h n hn o.toLeastCore
  let H := insert y S
  have eq : H.erase y = S := erase_insert (mem_compl.mp hy)
  have size : H.card = S.card+1 := card_insert_of_not_mem (mem_compl.mp hy)
  obtain ⟨v,hv,_,_,_,_,dv,_⟩ := G.tightPair h n hn o.toLeastCore
  have b := (G.lowJoin h hn o.toLeastCore hv dv hy dy).1
  have a := G.splitDeg h S y
  have activeY : G.active H y := by
    refine ⟨mem_insert_self _ _,?_,by rw [eq]; exact o.toLeastCore⟩
    rw [show H = insert y S from rfl,deg,sum_insert (mem_compl.mp hy),G.loop]
    unfold deg at a b
    omega
  obtain ⟨L,t⟩ := G.componentExists h hn activeY
  have minH := G.frameMin h hn o.toLeastCore hy dy
  have f : G.Fewest (H.erase y) := by rwa [eq]
  have c : G.cut (H.erase y) = 2*q := by rwa [eq]
  have k := G.coveredProfile h n u hn t minH f c
  obtain ⟨i,j,_⟩ := G.frameBounds h n hn o.toLeastCore cq
  have z := card_add_card_compl S
  refine ⟨H,L,y,q-H.card-4,f,t,minH,by omega,?_,k⟩
  rw [show q-H.card-4 = q-S.card-5 by omega, size]
  by_cases sm : Fintype.card V ≤ 24
  · exact .inl (G.inClasses h n hn o.toLeastCore cq n sm (by decide))
  exact .inr (G.inClasses h n hn o.toLeastCore cq (by omega) u (by decide))
end BL.Graph
