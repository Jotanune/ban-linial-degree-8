import Adjacent
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

theorem smallerSide (h : G.regular8) (hn : ¬G.packing)
    {C R : Finset V} (o : G.LeastCore C) (f : G.feasible R) (ne : Rᶜ.Nonempty)
    (lt : Rᶜ.card < C.card) (bad : ¬G.core R) : G.cut C < G.cut R := by
  by_contra v
  have a := G.scoreCut h C
  have b := G.scoreCut h R
  have u : G.Optimal R := ⟨f,fun T t => (o.best T t).trans (by omega)⟩
  have d := (G.optDichotomy h hn u).resolve_left bad
  have r := G.complementOpt u
  have c := G.optimalCore h r.feasible r.best (by simpa using d) ne
  exact not_le_of_gt lt (o.least _ r c)

theorem separatedCut (h : G.regular8) (hn : ¬G.packing)
    {H S : Finset V} {v : V} (a : G.active H v)
    (i : S ⊆ H) (ne : S.Nonempty) (nv : v ∉ S) (sep : G.deg S v = 0)
    (d : G.degenerate 4 (Hᶜ ∪ S)) : G.cut Hᶜ < G.cut (Hᶜ ∪ S) := by
  let R := insert v (Hᶜ ∪ S)
  have ex : v ∉ Hᶜ := by simpa using a.1
  have e : v ∉ Hᶜ ∪ S := by simp [ex,nv]
  have dis : Disjoint Hᶜ S := disjoint_left.mpr fun _ l j => mem_compl.mp l (i j)
  have k := G.splitDeg h H v
  have c := a.2.1
  have z : G.deg (Hᶜ ∪ S) v = 3 := by rw [G.degUnion dis];omega
  have b : G.deg R v = 3 := by
    unfold R deg
    rw [sum_insert e,G.loop,zero_add]
    exact z
  have q : Rᶜ ⊆ H.erase v := by
    intro x hx
    simp only [R,mem_compl,mem_insert,mem_union,not_or,not_not] at hx
    exact mem_erase.mpr ⟨hx.1,hx.2.1⟩
  have f : G.feasible R := ⟨G.peelOne d (by omega),
    fun T j => a.2.2.feasible.1 T (j.trans q)⟩
  have j := G.splitDeg h R v
  have y := card_le_card (show G.mask v Rᶜ ⊆ Rᶜ from filter_subset _ _)
  rw [G.maskCard] at y
  have less : Rᶜ.card < (H.erase v).card := by
    obtain ⟨w,hw⟩ := ne
    apply card_lt_card
    refine ⟨q,fun p => ?_⟩
    have l := p (mem_erase.mpr ⟨show w ≠ v from fun eq => nv (eq ▸ hw),i hw⟩)
    exact mem_compl.mp l (mem_insert_of_mem (mem_union_right _ hw))
  have small := G.smallerSide h hn a.2.2 f (card_pos.mp (by omega)) less
    (fun m => by have := m.2 v (mem_insert_self _ _);omega)
  have t := G.balance h H
  have u := G.balance h (H.erase v)
  have l := G.balance h (Hᶜ ∪ S)
  have p := G.balance h R
  have w := G.eraseTotal H v a.1
  have x := card_erase_of_mem a.1
  have r : G.total R = G.total (Hᶜ ∪ S) + 2 * G.deg (Hᶜ ∪ S) v :=
    G.insertTotal _ _ e
  have s : R.card = (Hᶜ ∪ S).card+1 := card_insert_of_not_mem e
  rw [← G.cutSymm]
  omega

theorem cycleActivation (h : G.regular8) (hn : ¬G.packing)
    {H S : Finset V} {v : V} (a : G.active H v)
    (i : S ⊆ H) (ne : S.Nonempty) (nv : v ∉ S) (sep : G.deg S v = 0)
    (low : ∀ w ∈ S, G.deg H w = 5) (cycle : 2*S.card ≤ G.total S) :
    ¬G.degenerate 4 (Hᶜ ∪ S) := by
  intro d
  have b := G.separatedCut h hn a i ne nv sep d
  have dis : Disjoint Hᶜ S := disjoint_left.mpr fun _ l j => mem_compl.mp l (i j)
  have f := G.balance h Hᶜ
  have g := G.balance h (Hᶜ ∪ S)
  have l : ∀ w ∈ S, G.deg Hᶜ w = 3 := by
    intro w hw
    have := G.splitDeg h H w
    have := low w hw
    omega
  rw [G.unionTotal dis,card_union_of_disjoint dis,sum_congr rfl l] at g
  simp at g
  omega

omit [DecidableEq V] [Fintype V] in
theorem failsFour {S : Finset V} (d : ¬G.degenerate 4 S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, 5 ≤ G.deg T x := by
  by_contra v
  apply d
  intro T i nt
  by_contra e
  apply v
  refine ⟨T,i,nt,fun x hx => ?_⟩
  have : ¬G.deg T x ≤ 4 := fun k => e ⟨x,hx,k⟩
  omega

variable {H T : Finset V}

omit [Fintype V] in
theorem allNeighbors {x y : V} (i : T ⊆ H) (dx : G.deg H x = 5)
    (k : 5 ≤ G.deg T x) (j : y ∈ H) (e : G.adj y x = 1) : y ∈ T := by
  have sub : G.mask x T ⊆ G.mask x H := by
    intro w hw
    obtain ⟨t,a⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨i t,a⟩
  have eq := eq_of_subset_of_card_le sub (by rw [G.maskCard,G.maskCard];omega)
  have f : y ∈ G.mask x T := by
    rw [eq]
    exact mem_filter.mpr ⟨j,(G.sym x y).trans e⟩
  exact (mem_filter.mp f).1

theorem componentForced (hn : ¬G.packing)
    {S : Finset V} {u : V} (i : S ⊆ H)
    (low : ∀ w ∈ S, G.deg H w = 5) (start : u ∈ S)
    (least : ∀ W, u ∈ W → G.layerClosed H W → S ⊆ W)
    (d : ¬G.degenerate 4 (Hᶜ ∪ S)) (j : T ⊆ H)
    (nt : T.Nonempty) (core : ∀ x ∈ T, 5 ≤ G.deg T x) : S ⊆ T := by
  have hit : ¬Disjoint S T := by
    intro dis
    obtain ⟨U,sub,nu,p⟩ := G.failsFour d
    apply hn
    refine ⟨U,T,⟨nu,fun x hx => le_trans (by decide : 4 ≤ 5) (p x hx)⟩,
      ⟨nt,fun x hx => le_trans (by decide : 4 ≤ 5) (core x hx)⟩,disjoint_left.mpr ?_⟩
    intro x hx ex
    rcases mem_union.mp (sub hx) with w|w
    · exact mem_compl.mp w (j ex)
    exact disjoint_left.mp dis w ex
  have head : u ∈ T := by
    by_contra out
    have cl : G.layerClosed H (H \ T) := by
      intro y hy x hx dx xy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hx,fun e => b (G.allNeighbors j dx (core x e) a
        ((G.sym y x).trans xy))⟩
    have f := least _ (mem_sdiff.mpr ⟨i start,out⟩) cl
    exact hit (disjoint_left.mpr fun _ l r => (mem_sdiff.mp (f l)).2 r)
  have cl : G.layerClosed H (G.level H 5 ∩ T) := by
    intro y hy x hx dx xy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hx,dx⟩,
      G.allNeighbors j (mem_filter.mp a).2 (core y b) hx xy⟩
  exact (least _ (mem_inter.mpr ⟨mem_filter.mpr ⟨i start,low _ start⟩,head⟩) cl).trans
    inter_subset_right

theorem activeCycle (h : G.regular8) (hn : ¬G.packing)
    {S : Finset V} {u v : V} (a : G.active H v) (minH : ∀ w ∈ H, 5 ≤ G.deg H w)
    (i : S ⊆ H) (nv : v ∉ S) (sep : G.deg S v = 0)
    (low : ∀ w ∈ S, G.deg H w = 5) (start : u ∈ S)
    (least : ∀ W, u ∈ W → G.layerClosed H W → S ⊆ W)
    (cycle : 2*S.card ≤ G.total S) : ∀ w ∈ S, G.active H w := by
  intro w hw
  have b := G.cycleActivation h hn a i ⟨u,start⟩ nv sep low cycle
  have d : G.degenerate 4 (H.erase w) := by
    by_contra e
    obtain ⟨T,sub,nt,core⟩ := G.failsFour e
    have q := G.componentForced hn i low start least b (sub.trans (erase_subset _ _)) nt core
    exact (mem_erase.mp (sub (q hw))).1 rfl
  have wH := i hw
  have c : G.core (H.erase w) := by
    refine ⟨⟨v,mem_erase.mpr ⟨fun eq => nv (eq.symm ▸ hw),a.1⟩⟩,?_⟩
    intro x hx
    have p := minH x (mem_erase.mp hx).2
    have z := sum_erase_add H (G.adj x) wH
    have l := G.simple x w
    unfold deg at p ⊢
    omega
  have eq : (H.erase w).card = (H.erase v).card := by
    rw [card_erase_of_mem wH,card_erase_of_mem a.1]
  have cost : G.cut (H.erase w) = G.cut (H.erase v) := by
    have p := G.balance h (H.erase w)
    have q := G.balance h (H.erase v)
    have f := G.eraseTotal H w wH
    have l := G.eraseTotal H v a.1
    have k := low w hw
    have z := a.2.1
    omega
  exact ⟨wH,low w hw,(G.minCoreVisible h hn a.2.2 c d cost.le).2.2 eq⟩
end BL.Graph
