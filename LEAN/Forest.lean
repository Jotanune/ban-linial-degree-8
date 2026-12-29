import Adjust
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] (G : BL.Graph V)
variable {S H T J : Finset V}

theorem forestBound (d : G.degenerate 1 S) (ne : S.Nonempty) :
    G.total S + 2 ≤ 2*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,p⟩ := d S Subset.rfl ne
    have := G.eraseTotal S x hx
    have := card_erase_add_one hx
    by_cases b : (S.erase x).Nonempty
    · have h := ih _ (erase_ssubset hx)
        (fun T i => d T (i.trans (erase_subset _ _))) b
      omega
    have e := not_nonempty_iff_eq_empty.mp b
    have z := insert_erase hx
    rw [e] at z
    rw [← z]
    simp [total,deg,G.loop]

structure Ring (T : Finset V) : Prop where
  ne : T.Nonempty
  two : ∀ w ∈ T, G.deg T w = 2
  rest : ∀ w ∈ T, G.degenerate 1 (T.erase w)

theorem ringExists (fail : ¬ G.degenerate 1 S) : ∃ T ⊆ S, G.Ring T := by
  classical
  let W := S.powerset.filter fun T => T.Nonempty ∧ ∀ x ∈ T, 2 ≤ G.deg T x
  have n : W.Nonempty := by
    unfold degenerate at fail
    push_neg at fail
    obtain ⟨T,i,t,k⟩ := fail
    exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr i,t,k⟩⟩
  obtain ⟨T,t,l⟩ := exists_min_image W card n
  obtain ⟨i,ne,a⟩ := mem_filter.mp t
  have j := mem_powerset.mp i
  have rest (w : V) (hw : w ∈ T) : G.degenerate 1 (T.erase w) := by
    intro R r nr
    by_contra f
    push_neg at f
    have b := l R (mem_filter.mpr ⟨mem_powerset.mpr
      (r.trans ((erase_subset _ _).trans j)),nr,f⟩)
    have := card_le_card r
    have := card_erase_add_one hw
    omega
  have many (w : V) (hw : w ∈ T) : (T.erase w).Nonempty := by
    have m := a _ hw
    have d := sum_erase_add T (G.adj w) hw
    by_contra b
    rw [not_nonempty_iff_eq_empty.mp b,sum_empty,G.loop] at d
    unfold deg at m;omega
  obtain ⟨w,hw⟩ := ne
  obtain ⟨x,hx,b⟩ := rest w hw _ Subset.rfl (many w hw)
  have ex := (mem_erase.mp hx).2
  have z : G.deg (T.erase w) x + G.adj x w = G.deg T x :=
    sum_erase_add T (G.adj x) hw
  have := G.simple x w
  have := G.eraseTotal T x ex
  have := G.forestBound (rest x ex) (many x ex)
  have := card_erase_add_one ex
  have cost : G.total T ≤ 2*T.card := by omega
  refine ⟨T,j,⟨w,hw⟩,?_,rest⟩
  intro y hy
  have lt := a _ hy
  have c : 2*(T.erase y).card ≤ ∑ v ∈ T.erase y, G.deg T v := by
    simpa [mul_comm] using sum_le_sum (s:=T.erase y)
      (fun v hv => a v (mem_of_mem_erase hv))
  have p := sum_erase_add T (G.deg T) hy
  have := card_erase_add_one hy
  unfold total at cost;omega

variable [Fintype V]

theorem forestAttach (reg : G.regular8) (d : G.degenerate 4 Hᶜ) (i : J ⊆ H)
    (low : ∀ v ∈ J, G.deg H v = 5) (f : G.degenerate 1 J) :
    G.degenerate 4 (Hᶜ ∪ J) := by
  intro U sub ne
  by_cases a : (U ∩ J).Nonempty
  · obtain ⟨v,hv,p⟩ := f _ inter_subset_right a
    obtain ⟨u,j⟩ := mem_inter.mp hv
    have r : U ⊆ Hᶜ ∪ U ∩ J := by
      intro x hx
      exact mem_union.mpr ((mem_union.mp (sub hx)).imp_right fun z => mem_inter.mpr ⟨hx,z⟩)
    have dis : Disjoint Hᶜ (U ∩ J) := disjoint_left.mpr
      fun _ h b => mem_compl.mp h (i (mem_inter.mp b).2)
    have b := G.monoDeg r v
    rw [G.degUnion dis] at b
    have := G.splitDeg reg H v
    have := low v j
    exact ⟨v,u,by omega⟩
  apply d _ _ ne
  intro v hv
  exact (mem_union.mp (sub hv)).resolve_right fun b => a ⟨v,mem_inter.mpr ⟨hv,b⟩⟩

theorem ringCore (reg : G.regular8) (bad : ¬G.packing) (z : G.Ring T)
    (fixed : ∀ v ∈ T, G.Terminal H v) {w : V} (hw : w ∈ T) :
    G.core (Hᶜ ∪ T.erase w) := by
  let J := T.erase w
  have t := fixed w hw
  have i : J ⊆ H := fun v h => (fixed v (mem_of_mem_erase h)).mem
  have d : Disjoint Hᶜ J := disjoint_left.mpr fun _ l r => mem_compl.mp l (i r)
  have low : ∀ v ∈ J, G.deg H v = 5 := fun v h => (fixed v (mem_of_mem_erase h)).degree
  have out : G.degenerate 3 Hᶜ := G.sparseMono (G.outside bad t.core)
    (fun x hx => mem_compl.mpr (fun k => mem_compl.mp hx (mem_erase.mp k).2))
  have p := G.forestAttach reg (G.weakenDeg out) i low (z.rest _ hw)
  have two := z.two w hw
  have b : G.deg J w = 2 := by
    have := sum_erase_add T (G.adj w) hw
    rw [G.loop] at this
    unfold J deg;unfold deg at two;omega
  have ne : J.Nonempty := by
    by_contra e
    simp [deg,not_nonempty_iff_eq_empty.mp e] at b
  obtain ⟨v,hv⟩ := ne
  have q : (Hᶜ ∪ J)ᶜ ⊆ H.erase v := by
    intro x hx
    simp only [mem_compl,mem_union,not_or,not_not] at hx
    exact mem_erase.mpr ⟨fun h => hx.2 (h.symm ▸ hv),hx.1⟩
  have f : G.feasible (Hᶜ ∪ J) :=
    ⟨p,fun R j => (fixed v (mem_of_mem_erase hv)).opt.feasible.1 R (j.trans q)⟩
  have e : G.total T = 2*T.card := by
    unfold total
    rw [sum_congr rfl z.two]
    simp [mul_comm]
  have a : G.arcs J Hᶜ = 3*J.card := by
    have r : ∀ x ∈ J, G.deg Hᶜ x = 3 := by
      intro x hx; have := low x hx;have := G.splitDeg reg H x;omega
    unfold arcs
    rw [sum_congr rfl r];simp [mul_comm]
  have s := t.degree
  have u := t.mem
  have opt : G.Optimal (Hᶜ ∪ J) := by
    apply G.optByCut reg t.opt f
    have := G.cutAdd reg d
    have := G.balance reg J
    have := G.balance reg H
    have := G.balance reg (H.erase w)
    have := card_erase_add_one u
    have := card_erase_add_one hw
    have := G.eraseTotal H w u
    have := G.eraseTotal T w hw
    have := G.cutSymm H
    unfold J at *
    omega
  have no : ¬G.core (Hᶜ ∪ J)ᶜ := by
    intro c
    have h : w ∈ (Hᶜ ∪ J)ᶜ := by simp [J,u]
    have := c.2 _ h
    have m := G.splitDeg reg (Hᶜ ∪ J) w
    rw [G.degUnion d] at m
    have := G.splitDeg reg H w
    omega
  exact G.optimalCore reg f opt.best
    ((G.optDichotomy reg bad (G.complementOpt opt)).resolve_left no)
    ⟨v,mem_union_right _ hv⟩

theorem forestContact (reg : G.regular8) (bad : ¬G.packing)
    (fixed : ∀ v ∈ S, G.Terminal H v) {x : V} (hx : x ∈ Hᶜ)
    (low : G.deg Hᶜ x ≤ 3) (few : G.deg Hᶜ x + G.deg S x ≤ 4) :
    G.degenerate 1 S := by
  by_contra fail
  obtain ⟨T,i,z⟩ := G.ringExists fail
  have t : ∀ v ∈ T, G.Terminal H v := fun v h => fixed v (i h)
  have f (w : V) (hw : w ∈ T) : 4 ≤ G.deg Hᶜ x + G.deg (T.erase w) x := by
    have d : Disjoint Hᶜ (T.erase w) := disjoint_left.mpr fun _ l r =>
      mem_compl.mp l (t _ (mem_of_mem_erase r)).mem
    rw [← G.degUnion d]
    exact (G.ringCore reg bad z t hw).2 x (mem_union_left _ hx)
  obtain ⟨w,hw⟩ := z.ne
  have := f w hw
  have := G.monoDeg (erase_subset w T) x
  have := G.monoDeg i x
  have pos : 0 < (G.mask x T).card := by rw [G.maskCard];omega
  obtain ⟨u,hu⟩ := card_pos.mp pos
  obtain ⟨a,b⟩ := mem_filter.mp hu
  have := f u a
  have eq : G.deg (T.erase u) x + G.adj x u = G.deg T x := sum_erase_add _ _ a
  omega

end BL.Graph
