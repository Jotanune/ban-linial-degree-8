import SmallCheck
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

theorem eightCap (r : G.regular8) (n : Fintype.card V = 16) (bad : ¬G.packing)
    (A : Finset V) (size : A.card = 8) : G.total A ≤ 36 := by
  have a := G.balance r A
  have b := G.balance r Aᶜ
  rw [← G.cutSymm] at b
  have := card_add_card_compl A
  rcases G.degenerateOr bad A with h|h <;> have := G.sparse h (by omega) <;> omega

theorem addFive16 (r : G.regular8) (n : Fintype.card V = 16) (bad : ¬G.packing)
    {A : Finset V} (c : G.core A) (lo : 9 ≤ A.card) (hi : A.card ≤ 10)
    (edges : G.total A + 44 = 10*A.card) :
    ∃ x ∉ A, G.deg A x = 5 := by
  have d := G.outside bad c
  have j := card_add_card_compl A
  obtain ⟨x,hx,u⟩ := d Aᶜ Subset.rfl (card_pos.mp (by omega))
  have z := mem_compl.mp hx
  have e := G.splitDeg r A x
  have core : G.core (insert x A) := by
    refine ⟨⟨x,mem_insert_self _ _⟩,?_⟩
    intro w hw
    apply le_trans _ (G.monoDeg (subset_insert _ _) w)
    rcases mem_insert.mp hw with b|b
    · subst w;omega
    exact c.2 _ b
  have s := card_insert_of_not_mem z
  have upper := G.coreMassEdges r bad core (by omega)
  rw [G.insertTotal A x z] at upper
  exact ⟨x,z,by omega⟩

theorem tenLowIndependent (r : G.regular8) (n : Fintype.card V = 16)
    (bad : ¬G.packing) {D : Finset V} (size : D.card = 10) (edges : G.total D = 56)
    (v : V) (hv : v ∈ G.level D 5) (w : V) (hw : w ∈ G.level D 5) :
    G.adj v w = 0 := by
  by_cases e : v = w
  · rw [e,G.loop]
  obtain ⟨i,d⟩ := mem_filter.mp hv
  obtain ⟨j,f⟩ := mem_filter.mp hw
  have iv : v ∈ D.erase w := mem_erase.mpr ⟨e,i⟩
  have a := G.eraseTotal D w j
  have b := G.eraseTotal _ v iv
  have c := G.eightCap r n bad ((D.erase w).erase v) (by
    rw [card_erase_of_mem iv,card_erase_of_mem j,size])
  have g : G.deg (D.erase w) v + G.adj v w = G.deg D v := sum_erase_add _ _ j
  omega

theorem sixteenShape (r : G.regular8) (n : Fintype.card V = 16) (bad : ¬G.packing) :
    (∀ A : Finset V, A.card = 7 → ¬G.core A) ∧
    (∀ A : Finset V, A.card = 8 → G.total A ≤ 36) ∧
    ∃ (D : Finset V) (y : V), D.card = 10 ∧ G.total D = 56 ∧
      (∀ v ∈ D, 5 ≤ G.deg D v) ∧ y ∉ D ∧ G.deg D y = 5 ∧
      (∀ v ∈ G.level D 5, ∀ w ∈ G.level D 5, G.adj v w = 0) ∧
      (((G.level D 5).card = 4 ∧ (G.level D 6).card = 6) ∨
       ((G.level D 5).card = 5 ∧ (G.level D 6).card = 4 ∧ (G.level D 7).card = 1)) := by
  refine ⟨fun A h c => ?_,G.eightCap r n bad,?_⟩
  · have := G.mass r (by omega) bad c
    omega
  obtain ⟨H,L,z,s,_,t,low,cut,cl,_⟩ := G.reachesP10 r (by omega) (by omega) bad
  have only : H.card = 9 ∧ s = 1 := by
    rw [n,transcript16,transcript25] at cl
    simp at cl
    exact cl
  have zH := t.active _ t.start
  have e := G.balance r (H.erase z)
  have f := G.eraseTotal H z zH.1
  rw [zH.2.1] at f
  rw [card_erase_of_mem zH.1] at e
  have core : G.core H := ⟨⟨z,zH.1⟩,fun v hv => le_trans (by decide : 4 ≤ 5) (low v hv)⟩
  obtain ⟨x,hx,d⟩ := G.addFive16 r n bad core (by omega) (by omega) (by omega)
  let D := insert x H
  have size : D.card = 10 := by rw [show D = insert x H from rfl,card_insert_of_not_mem hx];omega
  have edges : G.total D = 56 := by unfold D;rw [G.insertTotal _ _ hx];omega
  have high : ∀ v ∈ D, 5 ≤ G.deg D v := by
    intro v hv
    apply le_trans _ (G.monoDeg (subset_insert _ _) v)
    rcases mem_insert.mp hv with u|u
    · subst v;exact d.ge
    exact low _ u
  have dc : G.core D := ⟨⟨x,mem_insert_self _ _⟩,fun v i => le_trans (by decide : 4 ≤ 5) (high v i)⟩
  obtain ⟨y,hy,dy⟩ := G.addFive16 r n bad dc (by omega) (by omega) (by omega)
  have ind := G.tenLowIndependent r n bad size edges
  refine ⟨D,y,size,edges,high,hy,dy,ind,?_⟩
  obtain ⟨m,j⟩ := G.population r high
  have count : (G.level D 5).card ≤ 5 := by
    have pos : 0 < (G.level D 5).card := by omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    have dis : Disjoint (G.level D 5) (G.mask v D) := by
      apply disjoint_left.mpr
      intro w hw h
      have := ind v hv w hw
      have := (mem_filter.mp h).2
      omega
    have sub : G.level D 5 ∪ G.mask v D ⊆ D :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have k := card_le_card sub
    rw [card_union_of_disjoint dis,G.maskCard,(mem_filter.mp hv).2] at k
    omega
  omega
end BL.Graph
