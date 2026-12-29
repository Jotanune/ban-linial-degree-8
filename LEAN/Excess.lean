import Split
import Forest
import Cycles
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {S H K R A T : Finset V} {v : V}

theorem terminalOr (reg : G.regular8) (bad : ¬G.packing) (t : G.Terminal H v)
    (high : ∀ w ∈ H, 5 ≤ G.deg H w) {w : V} (i : w ∈ H) (low : G.deg H w = 5)
    (no : ¬ G.Terminal H w) :
    ∃ T ⊆ H.erase w, T.Nonempty ∧ ∀ x ∈ T, 5 ≤ G.deg T x := by
  apply G.failsFour
  intro d
  apply no
  have ne : v ≠ w := fun e => no (e ▸ t)
  have c : G.core (H.erase w) := by
    refine ⟨⟨v,mem_erase.mpr ⟨ne,t.mem⟩⟩,?_⟩
    intro x hx
    have := high x (mem_of_mem_erase hx)
    have := G.simple x w
    have a : G.deg (H.erase w) x + G.adj x w = G.deg H x := sum_erase_add _ _ i
    omega
  have f : G.feasible (H.erase w) := ⟨d,G.weakenDeg (G.outside bad c)⟩
  refine ⟨i,low,G.optByCut reg t.opt f ?_,c⟩
  have := G.eraseTotal H w i
  have := G.eraseTotal H v t.mem
  have := t.degree
  have := G.balance reg (H.erase v)
  have := G.balance reg (H.erase w)
  have := card_erase_add_one i
  have := card_erase_add_one t.mem
  omega

theorem inactiveBound (reg : G.regular8) (bad : ¬G.packing) (t : G.Terminal H v)
    (j : R ⊆ H) (low : ∀ w ∈ R, G.deg H w = 5)
    (sub : T ⊆ H) (c : G.core T) (sep : Disjoint T R)
    (nv : v ∉ R) (zero : G.deg R v = 0) : G.total R ≤ 2*R.card := by
  have d : Disjoint Hᶜ R := disjoint_left.mpr fun _ l r => mem_compl.mp l (j r)
  have out := G.outside bad c
  have u : Hᶜ ∪ R ⊆ Tᶜ := by
    intro w hw
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp hw with b|b
    · exact mem_compl.mp b (sub h)
    exact disjoint_left.mp sep h b
  have p := G.sparseMono out u
  have m := t.mem
  have e : v ∉ Hᶜ ∪ R := by simp [m,nv]
  have z : G.deg (Hᶜ ∪ R) v = 3 := by
    rw [G.degUnion d,zero]
    have := G.splitDeg reg H v
    have := t.degree
    omega
  let W := insert v (Hᶜ ∪ R)
  have q : Wᶜ ⊆ H.erase v := by
    intro x hx
    simp only [W,mem_compl,mem_insert,mem_union,not_or,not_not] at hx
    exact mem_erase.mpr ⟨hx.1,hx.2.1⟩
  have f : G.feasible W := ⟨G.insertSparse p _,fun U i => t.opt.feasible.1 U (i.trans q)⟩
  have a : G.arcs R Hᶜ = 3*R.card := by
    have r : ∀ x ∈ R, G.deg Hᶜ x = 3 := by
      intro x hx; have := low x hx;have := G.splitDeg reg H x;omega
    unfold arcs
    rw [sum_congr rfl r];simp [mul_comm]
  have price : G.cut (H.erase v) ≤ G.cut W := by
    have := t.opt.best W f
    have := G.scoreCut reg W
    have := G.scoreCut reg (H.erase v)
    omega
  have b : G.total W = G.total (Hᶜ ∪ R) + 2 * G.deg (Hᶜ ∪ R) v := G.insertTotal _ _ e
  have l : W.card = (Hᶜ ∪ R).card+1 := card_insert_of_not_mem e
  have := G.balance reg W
  have := G.balance reg (Hᶜ ∪ R)
  have := G.cutAdd reg d
  have := G.balance reg R
  have := G.cutSymm H
  have := G.balance reg H
  have := G.balance reg (H.erase v)
  have := G.eraseTotal H v m
  have := card_erase_add_one m
  have := t.degree
  omega

theorem trimLayer (reg : G.regular8) (bad : ¬G.packing)
    (high : ∀ w ∈ H, 5 ≤ G.deg H w) (nk : K.Nonempty)
    (fix : ∀ w ∈ K, G.Terminal H w) {c : ℕ}
    (b : ∀ U, K ⊆ U → (∀ w ∈ U, G.Terminal H w) → G.total U ≤ 2*U.card+c)
    (sub : K ⊆ S) (i : S ⊆ H) (low : ∀ w ∈ S, G.deg H w = 5) :
    G.total S ≤ 2*S.card+c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases test : ∀ w ∈ S, G.Terminal H w
    · exact b S sub test
    push_neg at test
    obtain ⟨w,hw,no⟩ := test
    obtain ⟨v,hv⟩ := nk
    obtain ⟨T,t,ne,p⟩ := G.terminalOr reg bad (fix v hv) high (i hw) (low w hw) no
    have th := t.trans (erase_subset _ _)
    let U := S ∩ T
    let R := S \ U
    have j : U ⊆ S := inter_subset_left
    have q : K ⊆ U := by
      intro x hx
      refine mem_inter.mpr ⟨sub hx,?_⟩
      by_contra e
      have l : T ⊆ H.erase x := fun z hz =>
        mem_erase.mpr ⟨fun h => e (h ▸ hz),th hz⟩
      obtain ⟨z,hz,m⟩ := (fix x hx).opt.feasible.1 T l ne
      have := p z hz
      omega
    have less : U ⊂ S := ⟨j,fun a => (mem_erase.mp (t (mem_inter.mp (a hw)).2)).1 rfl⟩
    have h := ih _ less q (j.trans i) (fun x hx => low x (j hx))
    have r : R ⊆ S := sdiff_subset
    have sep : Disjoint T R := disjoint_left.mpr fun _ l k =>
      (mem_sdiff.mp k).2 (mem_inter.mpr ⟨r k,l⟩)
    have zero : ∀ x ∈ U, G.deg R x = 0 := by
      intro x hx
      apply sum_eq_zero
      intro y hy
      have e := G.simple x y
      by_contra a
      have xy : G.adj x y = 1 := by omega
      exact disjoint_left.mp sep (G.allNeighbors th (low _ (j hx)) (p _ (mem_inter.mp hx).2)
        (i (r hy)) ((G.sym y x).trans xy)) hy
    have ub := G.inactiveBound reg bad (fix v hv) (r.trans i) (fun x hx => low _ (r hx))
      th ⟨ne,fun x hx => le_trans (by decide : 4 ≤ 5) (p x hx)⟩ sep
      (fun a => (mem_sdiff.mp a).2 (q hv)) (zero _ (q hv))
    have eq : G.arcs U R = 0 := sum_eq_zero zero
    have a := G.arcsSplit j
    have l : R.card = S.card-U.card := card_sdiff j
    have := card_le_card j
    change G.total S = G.total U + G.total R + 2*G.arcs U R at a
    omega

omit [Fintype V] [DecidableEq V] in
theorem sumCap {m : ℕ} (a : ∀ x ∈ S, G.deg T x ≤ m) : G.arcs S T ≤ m*S.card := by
  simpa [mul_comm] using sum_le_sum a

omit [Fintype V] in
theorem terminalCost (i : T ⊆ S) (d : ∀ v ∈ T, G.deg S v ≤ 5) :
    G.total S + G.total T ≤ 10*T.card+G.total (S \ T) := by
  have a := G.arcsSplit i
  have b := G.arcsAdd T (show Disjoint T (S \ T) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset i] at b
  change G.arcs T S = G.total T + G.arcs T (S \ T) at b
  have := G.sumCap d
  omega

theorem terminal14 (reg : G.regular8) (bad : ¬G.packing)
    (ks : K.card = 3) (kd : ∀ v ∈ K, G.deg K v = 2)
    (sub : K ⊆ S) (fix : ∀ v ∈ S, G.Terminal H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3) : G.total S ≤ 2*S.card+28 := by
  have i : S ⊆ H := fun v h => (fix v h).mem
  have maxD (v : V) (h : v ∈ S) : G.deg S v ≤ 5 :=
    (G.monoDeg i v).trans_eq (fix v h).degree
  let M := G.mask x S
  have j : M ⊆ S := filter_subset _ _
  have small : G.deg Hᶜ x + M.card ≤ 8 := by
    unfold M;rw [G.maskCard]
    have := G.splitDeg reg H x
    have := G.monoDeg i x
    omega
  have aux (D : Finset V) (a : D ⊆ M) (b : M.card ≤ D.card ∨ D.card = 4)
      (c : D.card ≤ 3 ∨ D.card = 4 ∧ 2 ≤ G.total D) : G.total S ≤ 2*S.card+28 := by
    have u := a.trans j
    have f : G.degenerate 1 (S \ D) := by
      apply G.forestContact reg bad (fun v h => fix v (mem_sdiff.mp h).1) hx l
      rw [← G.maskCard (S \ D) x]
      have eq : G.mask x (S \ D) = M \ D := by ext v;simp [M,mask];tauto
      rw [eq,card_sdiff a]
      omega
    have y := G.terminalCost u (fun v h => maxD v (u h))
    have z := card_sdiff u
    have := card_le_card u
    by_cases ne : (S \ D).Nonempty
    · have := G.forestBound f ne
      omega
    have e := not_nonempty_iff_eq_empty.mp ne
    rw [e,card_empty] at z
    have p := G.sumCap maxD
    change G.total S ≤ _ at p
    omega
  by_cases sm : M.card ≤ 3
  · exact aux M Subset.rfl (Or.inl le_rfl) (Or.inl sm)
  have size : 2 ≤ (G.mask x K).card := by
    rw [G.maskCard]
    by_cases too : 2 ≤ G.deg K x
    · exact too
    have f := G.forestContact reg bad (fun v h => fix v (sub h)) hx l
      (show G.deg Hᶜ x + G.deg K x ≤ 4 by omega)
    obtain ⟨v,hv,a⟩ := f K Subset.rfl (card_pos.mp (by omega))
    have := kd _ hv
    omega
  obtain ⟨P,p,c⟩ := exists_subset_card_eq size
  have pk : P ⊆ K := p.trans (filter_subset _ _)
  have pm : P ⊆ M := fun _ h => mem_filter.mpr ⟨sub (pk h),(mem_filter.mp (p h)).2⟩
  have pe : 2 ≤ G.total P := by
    have cap (v : V) (h : v ∈ P) : 1 ≤ G.deg P v := by
      have u := G.degUnion (show Disjoint P (K \ P) from disjoint_sdiff_self_right) v
      rw [union_sdiff_of_subset pk,kd v (pk h)] at u
      have m := card_le_card (show G.mask v (K \ P) ⊆ K \ P from filter_subset _ _)
      rw [G.maskCard,card_sdiff pk] at m
      omega
    simpa [c] using sum_le_sum cap
  obtain ⟨Q,q,k⟩ := exists_subset_card_eq (show 2 ≤ (M \ P).card by rw [card_sdiff pm];omega)
  have d : Disjoint P Q := disjoint_sdiff_self_right.mono_right q
  have cnt : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint d,c,k]
  exact aux (P ∪ Q) (union_subset pm (q.trans sdiff_subset)) (Or.inr cnt)
    (Or.inr ⟨cnt,pe.trans (G.totalsMono subset_union_left)⟩)

theorem terminal13 (reg : G.regular8) (n : 16 ≤ Fintype.card V) (bad : ¬G.packing)
    (high : ∀ w ∈ H, 5 ≤ G.deg H w) (a : ∀ v ∈ S, G.active H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3) : G.total S ≤ 2*S.card+26 := by
  let M := G.mask x S
  let R := S \ M
  have j : M ⊆ S := filter_subset _ _
  have i : S ⊆ H := fun v h => (a v h).1
  have cap (v : V) (h : v ∈ S) : G.deg S v ≤ 5 :=
    (G.monoDeg i v).trans_eq (a v h).2.1
  have cm := G.sumCap (S:=M) (fun v h => cap v (j h))
  have small : G.total S ≤ 5*S.card := G.sumCap cap
  have cost : G.total S = G.arcs M S + G.arcs M R + G.total R := by
    have z := G.arcsAdd M (show Disjoint M R from disjoint_sdiff_self_right)
    have u : M ∪ R = S := union_sdiff_of_subset j
    rw [u] at z
    change G.arcs M S = G.total M + G.arcs M R at z
    have r : G.total S = G.total M + G.total R + 2*G.arcs M R := G.arcsSplit j
    omega
  by_cases ne : R.Nonempty
  · have hit (v : V) (h : v ∈ R) : G.deg H x = 5 ∧ G.deg R v = 0 := by
      obtain ⟨hv,m⟩ := mem_sdiff.mp h
      obtain ⟨L,t⟩ := G.componentExists reg bad (a v hv)
      have z := G.lowHits reg n bad t high hx l t.start (fun e => m (mem_filter.mpr ⟨hv,e⟩))
      refine ⟨z.1,sum_eq_zero ?_⟩
      intro w hw
      obtain ⟨k,b⟩ := mem_sdiff.mp hw
      have := G.simple v w
      by_cases e : G.adj v w = 1
      · have d := (G.sym w v).trans e
        have g := t.closed _ t.start w (i k) (a w k).2.1 d
        exact False.elim (b (mem_filter.mpr ⟨k,z.2 _ g d⟩))
      omega
    obtain ⟨v,hv⟩ := ne
    have mc : M.card ≤ 5 := by
      unfold M;rw [G.maskCard]
      exact (G.monoDeg i x).trans_eq (hit v hv).1
    have zero : G.total R = 0 := sum_eq_zero fun w h => (hit w h).2
    have bound : G.arcs M R ≤ 4*M.card := by
      apply G.sumCap
      intro y hy
      obtain ⟨L,t⟩ := G.componentExists reg bad (a y (j hy))
      have u := (G.hitIncidence reg n bad t high hx l
        (mem_filter.mpr ⟨t.start,(mem_filter.mp hy).2⟩)).1
      have s : G.mask y R ⊆ G.mask y (L \ G.mask x L) := by
        intro w hw
        obtain ⟨r,e⟩ := mem_filter.mp hw
        obtain ⟨k,b⟩ := mem_sdiff.mp r
        have g := t.closed _ t.start w (i k) (a w k).2.1 ((G.sym w y).trans e)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨g,fun h => b
          (mem_filter.mpr ⟨k,(mem_filter.mp h).2⟩)⟩,e⟩
      have := card_le_card s
      rw [G.maskCard,G.maskCard] at this
      omega
    obtain ⟨k,even⟩ := G.twiceEdges S
    omega
  have e := not_nonempty_iff_eq_empty.mp ne
  have eq : R.card = S.card - M.card := card_sdiff j
  have u : M.card ≤ 8 := by
    unfold M;rw [G.maskCard]
    have := G.monoDeg i x
    have := G.splitDeg reg H x
    omega
  rw [e,card_empty] at eq
  omega

theorem frameExcess (reg : G.regular8) (n : 16 ≤ Fintype.card V) (bad : ¬G.packing)
    (o : G.LeastCore S) (f : G.Frame S K A) :
    G.excessLimit K A (if A.card+2 = S.card then 13 else 14) := by
  let H := K ∪ A
  have high : ∀ w ∈ H, 5 ≤ G.deg H w := by
    intro w h
    rcases mem_union.mp h with k|k
    · exact (f.fixed w k).degree.ge
    exact f.high w k
  have sz := f.size
  have nk : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := nk
  have t := f.fixed v hv
  have out : G.degenerate 3 Hᶜ := G.sparseMono (G.outside bad t.core)
    (fun x hx => mem_compl.mpr (fun k => mem_compl.mp hx (mem_erase.mp k).2))
  have ne : Hᶜ.Nonempty := by
    have := G.splitDeg reg H v
    have e : G.deg H v = 5 := t.degree
    have m := card_le_card (show G.mask v Hᶜ ⊆ Hᶜ from filter_subset _ _)
    rw [G.maskCard] at m
    exact card_pos.mp (by omega)
  obtain ⟨x,hx,l⟩ := out _ Subset.rfl ne
  have kd : ∀ v ∈ K, G.deg K v = 2 := by
    intro y hy
    have e := (f.fixed y hy).degree
    rw [G.degUnion f.dis,f.contacts y hy] at e
    omega
  have tk : G.total K = 6 := by
    unfold total
    rw [sum_congr rfl kd]
    simp [sz]
  let c : ℕ := if A.card+2 = S.card then 13 else 14
  have b (U : Finset V) (k : K ⊆ U) (a : ∀ w ∈ U, G.Terminal H w) :
      G.total U ≤ 2*U.card+2*c := by
    unfold c
    split
    next size =>
      apply G.terminal13 reg n bad high _ hx l
      intro w hw
      have u := a w hw
      refine ⟨u.mem,u.degree,u.opt,u.core,?_⟩
      intro R q r
      have d := card_erase_add_one u.mem
      unfold H at d
      rw [card_union_of_disjoint f.dis] at d
      have := o.least R q r
      unfold H
      omega
    next => exact G.terminal14 reg bad sz kd k a hx l
  intro L j low
  have z : ∀ w ∈ K ∪ L, G.deg H w = 5 := by
    intro w hw
    rcases mem_union.mp hw with a|a
    · exact (f.fixed w a).degree
    exact low w a
  have ub := G.trimLayer reg bad high ⟨v,hv⟩ f.fixed b subset_union_left
    (union_subset_union (Subset.refl K) j) z
  have d := f.dis.mono_right j
  have eq : G.total (K ∪ L) = G.total K + G.total L + 2*G.arcs L K := G.unionTotal d
  rw [eq,card_union_of_disjoint d] at ub
  change G.total L + 2*G.arcs L K ≤ 2*L.card+2*c
  omega

theorem orderBound (reg : G.regular8) (n : 16 ≤ Fintype.card V) (bad : ¬G.packing) :
    Fintype.card V ≤ 125 := by
  by_cases large : 27 ≤ Fintype.card V
  · obtain ⟨C,o⟩ := G.leastExists reg n bad
    exact G.reduceWidth reg large bad o (fun _ _ => G.frameExcess reg n bad o)
  omega

theorem packing126 (reg : G.regular8) (n : 126 ≤ Fintype.card V) : G.packing := by
  by_contra bad
  have := G.orderBound reg (by omega) bad
  omega

end BL.Graph

namespace BL
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)

theorem internal126 (reg : G.regular8) (n : 126 ≤ Fintype.card V) : G.internal := by
  let p := (Fintype.equivFin V).symm
  have r := numberedReg G reg p
  have v := (numbered G p).packing126 r (by simpa using n)
  exact (G.equivalence reg).mpr (numberedBack G p v)

theorem finiteResidual (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    17 ≤ n ∧ n ≤ 125 ∧ H.regular8 ∧ ¬H.packing ∧
      ((n ≤ 26 ∧ ∀ plan : OrderRows.Plans, OrderRows.checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ Uniform.twoCases (n%2)))) := by
  have a : Fintype.card V ≠ 16 := fun e => bad (internal16 G reg e)
  have b : ¬126 ≤ Fintype.card V := fun e => bad (internal126 G reg e)
  obtain ⟨r,p,k⟩ := Uniform.residual G reg lb bad
  refine ⟨by omega,by omega,r,p,?_⟩
  exact k.imp_left And.right
end BL

