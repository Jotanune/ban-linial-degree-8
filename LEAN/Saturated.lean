import NextRows
import Weighted
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] (G : BL.Graph V)
variable {C R S B N : Finset V}

structure CoverFive (C R : Finset V) : Prop where
  size : C.card = 5
  dis : Disjoint C R
  cap : ∀ u ∈ C, G.deg C u + G.deg R u ≤ 5
  tri : ∀ u ∈ C, ∀ y ∈ R, G.adj u y = 1 →
    ∃ v ∈ C, G.adj u v = 1 ∧ G.adj v y = 1

theorem coverCap (f : G.CoverFive C R) {u : V} (hu : u ∈ C) :
    G.deg R u ≤ 4 ∧ (0 < G.deg R u → 1 ≤ G.deg C u) := by
  have p : 0 < G.deg R u → 1 ≤ G.deg C u := by
    intro k
    rw [← G.maskCard] at k
    obtain ⟨y,hy⟩ := card_pos.mp k
    obtain ⟨j,e⟩ := mem_filter.mp hy
    obtain ⟨v,hv,b,_⟩ := f.tri _ hu _ j e
    exact G.degreePos hv b
  have := f.cap u hu
  exact ⟨by omega,p⟩

theorem satPair (f : G.CoverFive C R) {u : V} (hu : u ∈ C) (k : G.deg R u = 4) :
    ∃ v ∈ C, G.adj u v = 1 ∧ G.deg R v = 4 ∧ G.mask u R = G.mask v R ∧
      ∀ w ∈ C, G.adj u w = 1 → w = v := by
  have := f.cap u hu
  have := (G.coverCap f hu).2 (by omega)
  have size := G.maskCard C u
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.mask u C).card by omega)
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
    (show (G.mask u C).card ≤ ({v} : Finset V).card by rw [card_singleton];omega)
  have un (w : V) (hw : w ∈ C) (a : G.adj u w = 1) : w = v := by
    apply mem_singleton.mp
    rw [eq]
    exact mem_filter.mpr ⟨hw,a⟩
  obtain ⟨j,b⟩ := mem_filter.mp hv
  have m : G.mask u R ⊆ G.mask v R := by
    intro y hy
    obtain ⟨i,e⟩ := mem_filter.mp hy
    obtain ⟨w,hw,a,d⟩ := f.tri _ hu _ i e
    rw [un w hw a] at d
    exact mem_filter.mpr ⟨i,d⟩
  have := (G.coverCap f j).1
  have l := card_le_card m
  rw [G.maskCard,G.maskCard] at l
  exact ⟨v,j,b,by omega,eq_of_subset_of_card_le m (by rw [G.maskCard,G.maskCard];omega),un⟩

def sat (C R : Finset V) := C.filter fun v => G.deg R v = 4

theorem satSeparate (f : G.CoverFive C R) (eq : B = G.sat C R) :
    (∀ v ∈ B, G.deg B v = 1 ∧ G.deg C v = 1) ∧
    (∀ v ∈ C \ B, G.deg C v = G.deg (C \ B) v) := by
  have i : B ⊆ C := by rw [eq];exact filter_subset _ _
  have s (v : V) (h : v ∈ B) : G.deg B v = 1 ∧ G.deg C v = 1 := by
    have d := i h
    have k := (mem_filter.mp (show v ∈ G.sat C R by rwa [← eq])).2
    obtain ⟨w,hw,b,l,_⟩ := G.satPair f d k
    have m : w ∈ B := by rw [eq];exact mem_filter.mpr ⟨hw,l⟩
    have := G.degreePos m b
    have := G.monoDeg i v
    have := f.cap v d
    constructor <;> omega
  refine ⟨s,?_⟩
  intro v hv
  have zero : G.deg B v = 0 := by
    apply sum_eq_zero
    intro y hy
    have p := G.degUnion (show Disjoint B (C \ B) from disjoint_sdiff_self_right) y
    rw [union_sdiff_of_subset i] at p
    have := s y hy
    have := G.simple v y
    by_cases b : G.adj v y = 1
    · have := G.degreePos hv ((G.sym y v).trans b)
      omega
    omega
  have p := G.degUnion (show Disjoint B (C \ B) from disjoint_sdiff_self_right) v
  rwa [union_sdiff_of_subset i,zero,zero_add] at p

def points (C R : Finset V) (x : V) := G.deg C x + 2*G.deg R x

theorem satCount (f : G.CoverFive C R) (dense : 42 ≤ G.total C + 2*G.arcs C R) :
    G.total C + 2*G.arcs C R = 42 ∧ (G.sat C R).card = 2 ∧
    ∀ v ∈ C \ G.sat C R, G.deg C v = 2 ∧ G.deg R v = 3 := by
  let B := G.sat C R
  let N := C \ B
  have i : B ⊆ C := filter_subset _ _
  have cs := f.size
  have ns : N.card = C.card - B.card := card_sdiff i
  have c := card_le_card i
  have d : Disjoint B N := disjoint_sdiff_self_right
  have e : B ∪ N = C := union_sdiff_of_subset i
  obtain ⟨s,m⟩ := G.satSeparate f (show B = G.sat C R from rfl)
  have parity : G.total B = B.card := by
    unfold total
    rw [sum_congr rfl (show ∀ v ∈ B, G.deg B v = 1 from fun v h => (s v h).1)]
    simp
  obtain ⟨k,bk⟩ := G.twiceEdges B
  have bs (v : V) (h : v ∈ B) : G.points C R v = 9 := by
    have r : G.deg R v = 4 := (mem_filter.mp h).2
    rw [points,(s v h).2,r]
  have deg (v : V) (h : v ∈ N) : G.deg R v ≤ 3 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have := (G.coverCap f a).1
    have u : G.deg R v ≠ 4 := fun p => b (mem_filter.mpr ⟨a,p⟩)
    omega
  have cap (v : V) (h : v ∈ N) : G.points C R v ≤ 8 := by
    have := deg v h
    have := f.cap v (mem_sdiff.mp h).1
    unfold points;omega
  have cost : G.total C + 2*G.arcs C R = 9*B.card + ∑ v ∈ N, G.points C R v := by
    have u := sum_union (f:=G.points C R) d
    rw [e,sum_congr (Subset.antisymm (Subset.refl B) Subset.rfl) bs] at u
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at u
    rw [mul_comm B.card] at u
    rw [← u]
    unfold points total arcs
    rw [sum_add_distrib,← mul_sum]
  have h : (∑ v ∈ N, G.points C R v) ≤ 8*N.card := by
    simpa [mul_comm] using sum_le_sum cap
  have last : B.card ≠ 4 := by
    intro w
    have z (v : V) (hv : v ∈ N) : G.points C R v = 0 := by
      have j := (G.coverCap f (mem_sdiff.mp hv).1).2
      have a : G.deg C v = G.deg N v := m _ hv
      have := G.degreeBound N v hv
      unfold points;omega
    have := sum_eq_zero z
    omega
  have two : B.card = 2 := by omega
  refine ⟨by omega,two,?_⟩
  intro v hv
  change v ∈ N at hv
  have lb : (∑ y ∈ N.erase v, G.points C R y) ≤ 8*(N.erase v).card := by
    simpa [mul_comm] using sum_le_sum (s:=N.erase v) (fun u hu => cap u (mem_of_mem_erase hu))
  have a := sum_erase_add N (G.points C R) hv
  have := card_erase_add_one hv
  have p := cap v hv
  have q : G.points C R v = 8 := by omega
  have := f.cap v (mem_sdiff.mp hv).1
  have := deg v hv
  unfold points at q
  constructor <;> omega

theorem satCore (f : G.CoverFive C R) (dense : 42 ≤ G.total C + 2*G.arcs C R)
    (rs : R.card = 5) {x : V} (out : x ∉ C ∪ R) (seen : ∀ v ∈ C, G.adj x v = 1) :
    ∃ T : Finset V, T.card ≤ 10 ∧ G.core T := by
  classical
  let B := G.sat C R
  let N := C \ B
  have i : B ⊆ C := filter_subset _ _
  have cs := f.size
  obtain ⟨_,two,t⟩ := G.satCount f dense
  change B.card = 2 at two
  have ns : N.card = C.card - B.card := card_sdiff i
  have j : N ⊆ C := sdiff_subset
  have sep : Disjoint B N := disjoint_sdiff_self_right
  have un : B ∪ N = C := union_sdiff_of_subset i
  obtain ⟨s,m⟩ := G.satSeparate f (show B = G.sat C R from rfl)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨v,hv,a,p,eq,_⟩ := G.satPair f (i hu) (mem_filter.mp hu).2
  have vb : v ∈ B := mem_filter.mpr ⟨hv,p⟩
  have uv : u ≠ v := by rintro rfl;rw [G.loop] at a;contradiction
  have be : ({u,v} : Finset V) = B := eq_of_subset_of_card_le
    (insert_subset hu (singleton_subset_iff.mpr vb)) (by rw [two,card_pair uv])
  let D := G.mask u R
  have di : D ⊆ R := filter_subset _ _
  have ds : D.card = 4 := (G.maskCard R u).trans (mem_filter.mp hu).2
  have allD (w : V) (hw : w ∈ B) : G.mask w R = D := by
    rw [← be,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · rfl
    exact eq.symm
  let E := D.filter (fun y => ∃ w ∈ N, G.adj w y = 1)
  have ed : E ⊆ D := filter_subset _ _
  have er := ed.trans di
  have base (w : V) (hw : w ∈ N) : 2 ≤ G.deg E w := by
    have d := G.degUnion (show Disjoint D (R \ D) from disjoint_sdiff_self_right) w
    rw [union_sdiff_of_subset di,(t _ hw).2] at d
    have c := card_le_card (show G.mask w (R \ D) ⊆ R \ D from filter_subset _ _)
    rw [G.maskCard,card_sdiff di] at c
    have sub : G.mask w D ⊆ G.mask w E := by
      intro y hy
      obtain ⟨r,z⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,w,hw,z⟩,z⟩
    have l := card_le_card sub
    rw [G.maskCard,G.maskCard] at l
    omega
  have es : 2 ≤ E.card := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < N.card by omega)
    have c := card_le_card (show G.mask w E ⊆ E from filter_subset _ _)
    rw [G.maskCard] at c
    exact (base w hw).trans c
  have degC (w : V) (hw : w ∈ C) : 1 ≤ G.deg C w ∧ 2 ≤ G.deg E w := by
    by_cases b : w ∈ B
    · have h := G.countMask w er
      rw [allD w b,inter_eq_left.mpr ed] at h
      exact ⟨(s _ b).2.ge,h.symm ▸ es⟩
    have n : w ∈ N := mem_sdiff.mpr ⟨hw,b⟩
    exact ⟨by rw [(t _ n).1];decide,base w n⟩
  have degE (y : V) (hy : y ∈ E) : 4 ≤ G.deg C y := by
    obtain ⟨yd,w,hw,wy⟩ := mem_filter.mp hy
    obtain ⟨z,hz,wz,zy⟩ := f.tri _ (j hw) _ (di yd) wy
    have zn : z ∈ N := by
      refine mem_sdiff.mpr ⟨hz,?_⟩
      intro zb
      have := G.degreePos zb wz
      have b := G.degUnion sep w
      rw [un,m w hw] at b
      change G.deg N w = _ at b
      omega
    have wz' : w ≠ z := by rintro rfl;rw [G.loop] at wz;contradiction
    have nb : B ⊆ G.mask y B := by
      intro b hb
      have yb : y ∈ G.mask b R := by rwa [allD _ hb]
      exact mem_filter.mpr ⟨hb,(G.sym y b).trans (mem_filter.mp yb).2⟩
    have nn : ({w,z} : Finset V) ⊆ G.mask y N :=
      insert_subset (mem_filter.mpr ⟨hw,(G.sym y w).trans wy⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨zn,(G.sym y z).trans zy⟩))
    have l := card_le_card nb
    have r := card_le_card nn
    rw [G.maskCard] at l
    rw [card_pair wz',G.maskCard] at r
    have b := G.degUnion sep y
    rw [un] at b
    omega
  have d := f.dis.mono_right er
  have xo : x ∉ C ∪ E := fun h => out (union_subset_union (Subset.refl C) er h)
  refine ⟨insert x (C ∪ E),?_,insert_nonempty _ _,?_⟩
  · rw [card_insert_of_not_mem xo,card_union_of_disjoint d]
    have := card_le_card ed
    omega
  intro w hw
  rcases mem_insert.mp hw with rfl|h
  · apply le_trans _ (G.monoDeg (subset_union_left.trans (subset_insert _ _)) _)
    unfold deg
    rw [sum_congr rfl seen]
    simp [cs]
  rcases mem_union.mp h with k|k
  · have a := (G.sym w x).trans (seen w k)
    have b : G.deg (insert x (C ∪ E)) w = 1 + G.deg (C ∪ E) w := by
      rw [deg,sum_insert xo,a];rfl
    rw [b,G.degUnion d]
    have := degC _ k
    omega
  exact (degE w k).trans (G.monoDeg (subset_union_left.trans (subset_insert _ _)) w)

variable [Fintype V] {H : Finset V}

theorem terminal10 (reg : G.regular8) (big : 106 ≤ Fintype.card V) (bad : ¬G.packing)
    (high : ∀ w ∈ H, 5 ≤ G.deg H w) (a : ∀ v ∈ S, G.active H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3) : G.total S ≤ 42 ∧ G.total S ≤ 2*S.card+20 := by
  have n : 16 ≤ Fintype.card V := by omega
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
    by_cases few : M.card ≤ 4
    · constructor <;> omega
    have five : M.card = 5 := by omega
    have dis : Disjoint M R := disjoint_sdiff_self_right
    have un : M ∪ R = S := union_sdiff_of_subset j
    have outside : x ∉ S := fun h => mem_compl.mp hx (i h)
    have ord := card_le_card j
    by_cases tiny : S.card ≤ 9
    · have cnt := card_insert_of_not_mem outside
      have dg : G.degenerate 3 (insert x S) := by
        by_contra fail
        obtain ⟨T,sub,core⟩ := G.coreWithin fail
        have := card_le_card sub
        have := G.mass reg n bad core
        omega
      have p := G.sparse dg (by omega)
      have deg : G.deg S x = 5 := (G.maskCard S x).symm.trans five
      rw [G.insertTotal S x outside,deg] at p
      constructor <;> omega
    have covers : M = G.mask x H := by
      apply eq_of_subset_of_card_le
      · intro w hw
        exact mem_filter.mpr ⟨i (j hw),(mem_filter.mp hw).2⟩
      rw [G.maskCard,(hit v hv).1,five]
    have tri : G.CoverFive M R := by
      refine ⟨five,dis,?_,?_⟩
      · intro y hy
        rw [← G.degUnion dis,un]
        exact cap _ (j hy)
      intro u hu y hy uy
      obtain ⟨ys,yo⟩ := mem_sdiff.mp hy
      obtain ⟨w,aw,wu,wy⟩ := G.activeTriangle reg n bad high (a y ys)
        (i (j hu)) (a u (j hu)).2.1 uy
      obtain ⟨L,q⟩ := G.componentExists reg bad (a y ys)
      have e := G.lowHits reg n bad q high hx l q.start (fun h => yo (mem_filter.mpr ⟨ys,h⟩))
      have c := e.2 w (q.closed _ q.start w aw.1 aw.2.1 wy) wy
      exact ⟨w,by rw [covers];exact mem_filter.mpr ⟨aw.1,c⟩,(G.sym u w).trans wu,wy⟩
    have tot : G.total S = G.total M + 2*G.arcs M R := by
      have g : G.total S = G.total M + G.total R + 2*G.arcs M R := G.arcsSplit j
      omega
    by_cases dense : 42 ≤ G.total M + 2*G.arcs M R
    · have hit42 := (G.satCount tri dense).1
      by_cases last : S.card = 10
      · have rs : R.card = S.card - M.card := card_sdiff j
        obtain ⟨T,ts,c⟩ := G.satCore tri dense (by omega) (x:=x) (by rwa [un])
          (fun _ h => (mem_filter.mp h).2)
        have := G.mass reg n bad c
        omega
      constructor <;> omega
    constructor <;> omega
  have e := not_nonempty_iff_eq_empty.mp ne
  have eq : R.card = S.card - M.card := card_sdiff j
  by_cases nz : S.Nonempty
  · obtain ⟨y,hy⟩ := nz
    have act := a _ hy
    have b : x ∈ (H.erase y)ᶜ := by rw [compl_erase];exact mem_insert_of_mem hx
    have up : G.deg (H.erase y)ᶜ x ≤ G.deg Hᶜ x + 1 := by
      rw [compl_erase,deg,sum_insert (by simpa using act.1)]
      have := G.simple x y
      unfold deg
      omega
    obtain ⟨w,hw,_,_,_,_,d,_⟩ := G.tightPair reg n bad act.2.2
    have lower : 2 ≤ G.deg Hᶜ x := by
      by_cases ge : 4 ≤ G.deg (H.erase y)ᶜ x
      · omega
      have := (G.lowJoin reg bad act.2.2 hw d b (by omega)).1
      omega
    have u : M.card ≤ 6 := by
      unfold M;rw [G.maskCard]
      have := G.monoDeg i x
      have := G.splitDeg reg H x
      omega
    rw [e,card_empty] at eq
    constructor <;> omega
  simp [not_nonempty_iff_eq_empty.mp nz,total]
theorem frameSharp {K A : Finset V} (reg : G.regular8) (n : 106 ≤ Fintype.card V) (bad : ¬G.packing)
    (o : G.LeastCore S) (f : G.Frame S K A) (size : A.card+2 = S.card) :
    G.sharpLayer (K ∪ A) K := by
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
  intro U _ a
  apply G.terminal10 reg n bad high _ hx l
  intro w hw
  have u := a w hw
  refine ⟨u.mem,u.degree,u.opt,u.core,?_⟩
  intro R q r
  have d := card_erase_add_one u.mem
  rw [card_union_of_disjoint f.dis] at d
  have := o.least R q r
  unfold H
  omega

set_option maxHeartbeats 1200000 in
theorem noLarge105 (reg : G.regular8) (n : 106 ≤ Fintype.card V) (bad : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S)
    : False := by
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot reg (by omega) bad o
  let K : Finset V := {x,u,y}
  let A := (S.erase x).erase u
  let B := Sᶜ.erase y
  have xK : x ∈ K := by simp [K]
  have uK : u ∈ K := by simp [K]
  have yK : y ∈ K := by simp [K]
  have ks : K.card = 3 := by simp [K,t.xu,t.xy,t.uy]
  have yo := mem_compl.mp hy
  have da : Disjoint K A := by
    refine disjoint_left.mpr ?_
    intro z hz i
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e <;> subst z <;> simp [A,yo] at i
  have db : Disjoint K B := by
    refine disjoint_left.mpr ?_
    intro z hz i
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e <;> subst z <;> simp [B,hx,hu] at i
  have left : K ∪ A = insert y S := by
    ext z
    have ax : z = x → z ∈ S := by rintro rfl;assumption
    have au : z = u → z ∈ S := by rintro rfl;assumption
    simp only [K,A,mem_union,mem_insert,mem_singleton,mem_erase]
    tauto
  have right : K ∪ B = insert u (insert x Sᶜ) := by
    ext z
    have ay : z = y → z ∈ Sᶜ := by rintro rfl;assumption
    simp only [K,B,mem_union,mem_insert,mem_singleton,mem_erase]
    tauto
  have kA (z : V) (i : z ∈ K) : G.deg (K ∪ A) z = 5 := by
    rw [G.degUnion da,G.triEdges t z i,(t.contacts z i).2]
  have kB (z : V) (i : z ∈ K) : G.deg (K ∪ B) z = 5 := by
    rw [G.degUnion db,G.triEdges t z i,(t.contacts z i).1]
  have l : G.Terminal (K ∪ A) y := by
    refine ⟨mem_union_left _ yK,kA y yK,?_,?_⟩
    · rw [left,erase_insert yo];exact o.toOptimal
    rw [left,erase_insert yo];exact o.core
  have fh : ∀ z ∈ K, G.Terminal (K ∪ A) z := by
    intro z i
    by_cases h : z = y
    · rwa [h]
    apply G.terminalSpread reg bad l (mem_union_left _ i) (kA z i)
    simp only [K,mem_insert,mem_singleton] at i
    rw [G.sym]
    rcases i with e|e|e <;> subst z
    · exact t.xyEdge
    · exact t.uyEdge
    contradiction
  have dx : G.deg S x = 4 := by
    have d := kA x xK
    rw [left,deg,sum_insert yo,t.xyEdge] at d
    unfold deg;omega
  have v := G.shiftFour reg bad o hx dx
  have r : G.Terminal (K ∪ B) u := by
    have j : u ∉ insert x Sᶜ := by simp [t.xu.symm,hu]
    refine ⟨mem_union_left _ uK,kB u uK,?_,?_⟩
    · rw [right,erase_insert j,← compl_erase]
      exact G.complementOpt v.1
    rw [right,erase_insert j];exact v.2.2.1
  have fix : ∀ z ∈ K, G.Terminal (K ∪ B) z := by
    intro z i
    by_cases h : z = u
    · rwa [h]
    apply G.terminalSpread reg bad r (mem_union_left _ i) (kB z i)
    simp only [K,mem_insert,mem_singleton] at i
    rcases i with e|e|e <;> subst z
    · rw [G.sym];exact t.xuEdge
    · contradiction
    exact t.uyEdge
  obtain ⟨R,j⟩ := G.adjust reg bad ⟨x,xK⟩ db fix
  have ta := G.frameMin reg bad o hy dy.le
  have hg : ∀ z ∈ A, 5 ≤ G.deg (K ∪ A) z := by
    intro z i
    have k : z ∈ K ∪ A := mem_union_right _ i
    rw [left] at k ⊢
    exact ta _ k
  have size : A.card+2 = S.card := by
    have a := card_erase_add_one hx
    have b := card_erase_add_one (mem_erase.mpr ⟨t.xu.symm,hu⟩)
    unfold A;omega
  have aa : G.Frame S K A := ⟨da,ks,fun z i => (t.contacts z i).2,fh,hg,size.ge⟩
  have sharp := G.frameSharp reg n bad o aa size
  have dr := db.mono_right j.sub
  have tr := j.fixed x xK
  have rr := o.least _ tr.opt tr.core
  have q := card_erase_add_one tr.mem
  rw [card_union_of_disjoint dr] at q
  have bb := G.frameExcess reg (by omega) bad o (K:=K) (A:=R) ⟨dr,ks,?_,j.fixed,j.high,by omega⟩
  · obtain ⟨P,p⟩ := G.chainExists A t.db
    obtain ⟨Q,w⟩ := G.chainExists B t.da
    apply G.width105 reg n bad o p w (K:=K) (R:=R) _ da j.sub
      (G.coreObstruct l.core (erase_subset _ _)) (G.coreObstruct r.core (erase_subset _ _))
      _ ks (G.nine ks (fun z i => (t.contacts z i).1))
      _ j.moved j.high aa size sharp
    · intro L i d;have := bb L i d;split at this <;> omega
    · rw [left,compl_insert]
    · intro z i;rw [kB z i,G.triEdges t z i]
    · have a := G.balance reg Sᶜ
      rw [← G.cutSymm] at a
      have b := G.balance reg B
      have h := G.eraseTotal Sᶜ y hy
      have m := card_erase_add_one hy
      unfold B at *;omega
  intro z i
  have b := (j.fixed z i).degree
  rw [G.degUnion dr,G.triEdges t z i] at b
  omega

end BL.Graph

namespace BL
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)

theorem internal106 (reg : G.regular8) (n : 106 ≤ Fintype.card V) : G.internal := by
  let p := (Fintype.equivFin V).symm
  have r := numberedReg G reg p
  apply (G.equivalence reg).mpr
  apply numberedBack G p
  by_contra b
  have sz : 106 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa using n
  obtain ⟨S,o⟩ := (numbered G p).leastExists r (by omega) b
  exact (numbered G p).noLarge105 r sz b o

theorem residual105 (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    17 ≤ n ∧ n ≤ 105 ∧ H.regular8 ∧ ¬H.packing ∧
      ((n ≤ 26 ∧ ∀ plan : OrderRows.Plans, OrderRows.checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ Uniform.remainingRows (n%2)))) := by
  have no : ¬106 ≤ Fintype.card V := fun e => bad (internal106 G reg e)
  obtain ⟨l,_,s⟩ := Uniform.finiteRows G reg lb bad
  exact ⟨l,by omega,s⟩

end BL
