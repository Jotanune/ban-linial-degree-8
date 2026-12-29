import Profile
open Finset
namespace BL.Graph
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : BL.Graph V)

structure Optimal (S : Finset V) : Prop where
  feasible : G.feasible S
  best : ∀ T, G.feasible T → G.score T ≤ G.score S

structure LeastCore (S : Finset V) : Prop extends G.Optimal S where
  core : G.core S
  least : ∀ T, G.Optimal T → G.core T → S.card ≤ T.card

theorem leastExists (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing) :
    ∃ S, G.LeastCore S := by
  classical
  obtain ⟨S,c,f,_,b⟩ := G.optimalOriented h n hn
  obtain ⟨T,ht,l⟩ := exists_min_image (univ.filter fun T => G.Optimal T ∧ G.core T) card
    ⟨S,mem_filter.mpr ⟨mem_univ _,⟨f,b⟩,c⟩⟩
  obtain ⟨o,a⟩ := (mem_filter.mp ht).2
  exact ⟨T,o,a,fun R r q => l _ (mem_filter.mpr ⟨mem_univ _,r,q⟩)⟩

theorem complementOpt {S : Finset V} (o : G.Optimal S) : G.Optimal Sᶜ := by
  exact ⟨⟨o.feasible.2,by simpa using o.feasible.1⟩,by simpa [score,add_comm] using o.best⟩

theorem optDichotomy (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (o : G.Optimal S) : G.core S ∨ G.degenerate 3 S := by
  by_cases d : G.degenerate 3 S
  · exact Or.inr d
  left
  have t : ∃ T ⊆ S, G.core T := by
    by_contra e
    apply d
    intro T i nt
    by_contra l
    apply e
    refine ⟨T,i,nt,fun y hy => ?_⟩
    have : ¬G.deg T y ≤ 3 := fun m => l ⟨y,hy,m⟩
    omega
  obtain ⟨T,i,c⟩ := t
  apply G.optimalCore h o.feasible o.best _ (c.1.mono i)
  exact fun W k => G.outside hn c W fun y hy =>
    mem_compl.mpr fun yt => mem_compl.mp (k hy) (i yt)

theorem shiftFour (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (o : G.LeastCore S) {x : V} (hx : x ∈ S) (dx : G.deg S x = 4) :
    G.Optimal (S.erase x) ∧ G.degenerate 3 (S.erase x) ∧
    G.core (insert x Sᶜ) ∧ S.card ≤ Sᶜ.card + 1 := by
  have f : G.feasible (S.erase x) := by
    refine ⟨fun T i => o.feasible.1 T (i.trans (erase_subset _ _)), ?_⟩
    rw [compl_erase]
    exact G.insertSparse (G.outside hn o.core) x
  have eq : G.score (S.erase x) = G.score S := by
    unfold score
    rw [compl_erase, G.insertTotal _ x (by simpa using hx), G.eraseTotal S x hx]
    have := G.splitDeg h S x
    omega
  have g : G.Optimal (S.erase x) := ⟨f, fun T u => (o.best T u).trans_eq eq.symm⟩
  have d : G.degenerate 3 (S.erase x) :=
    (G.optDichotomy h hn g).resolve_left fun a =>
      not_le_of_gt (card_lt_card (erase_ssubset hx)) (o.least _ g a)
  have v := G.complementOpt g
  rw [compl_erase] at v
  have c := G.optimalCore h v.feasible v.best
    (by rw [compl_insert,compl_compl]; exact d) (insert_nonempty _ _)
  have e := o.least _ v c
  rw [card_insert_of_not_mem (by simpa using hx)] at e
  exact ⟨g,d,c,e⟩

theorem lowJoin (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (o : G.LeastCore S) {x y : V} (hx : x ∈ S) (dx : G.deg S x = 4)
    (hy : y ∈ Sᶜ) (dy : G.deg Sᶜ y ≤ 3) : G.deg Sᶜ y = 3 ∧ G.adj y x = 1 := by
  have a := (G.shiftFour h hn o hx dx).2.2.1.2 y (mem_insert_of_mem hy)
  have := G.simple y x
  unfold deg at a dy ⊢
  rw [sum_insert (by simpa using hx)] at a
  omega
end BL.Graph
