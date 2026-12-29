import Active
import Bridge
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def layerClosed (H L : Finset V) :=
  ∀ y ∈ L, ∀ x ∈ H, G.deg H x = 5 → G.adj x y = 1 → x ∈ L

structure Component (H : Finset V) (y : V) (L : Finset V) : Prop where
  start : y ∈ L
  active : ∀ v ∈ L, G.active H v
  closed : G.layerClosed H L
  smallest : ∀ W, y ∈ W → G.layerClosed H W → L ⊆ W

theorem componentExists (h : G.regular8) (hn : ¬G.packing)
    {H : Finset V} {y : V} (a : G.active H y) : ∃ L, G.Component H y L := by
  classical
  let L := H.filter fun v => ∀ W, y ∈ W → G.layerClosed H W → v ∈ W
  have least : ∀ W, y ∈ W → G.layerClosed H W → L ⊆ W :=
    fun W i c _ h => (mem_filter.mp h).2 W i c
  have ac : G.layerClosed H (H.filter (G.active H)) := by
    intro w hw x hx d adj
    exact mem_filter.mpr ⟨hx,G.propagateActive h hn (mem_filter.mp hw).2 hx d adj⟩
  refine ⟨L,mem_filter.mpr ⟨a.1,fun W i _ => i⟩,?_,?_,least⟩
  · intro v hv
    exact (mem_filter.mp (least _ (mem_filter.mpr ⟨a.1,a⟩) ac hv)).2
  intro w hw x hx d adj
  exact mem_filter.mpr ⟨hx,fun W i c => c w (least W i c hw) x hx d adj⟩

variable {H L : Finset V} {y : V}

theorem layerTight (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    {v : V} (i : v ∈ L) :
    G.tight (H.erase v) = G.mask v L := by
  have a := t.active v i
  ext x
  have e := sum_erase_add H (G.adj x) a.1
  have s := G.simple x v
  have sym := G.sym v x
  simp only [tight,mask,mem_filter]
  constructor
  · rintro ⟨hx,d⟩
    have j := (mem_erase.mp hx).2
    have m := minH _ j
    unfold deg at m d
    exact ⟨t.closed v i x j (by unfold deg;omega) (by omega),by omega⟩
  rintro ⟨j,l⟩
  have b := t.active x j
  have c := b.2.1
  have ne : x ≠ v := by rintro rfl; rw [G.loop] at l; contradiction
  unfold deg at c
  exact ⟨mem_erase.mpr ⟨ne,b.1⟩,by unfold deg;omega⟩

theorem layerTriangle (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    {u v : V} (i : u ∈ L) (j : v ∈ L) (e : G.adj u v = 1) :
    ∃ w ∈ L, G.adj w u = 1 ∧ G.adj w v = 1 := by
  have a := t.active u i
  obtain ⟨w,b,p,q⟩ := G.activeTriangle h n hn minH (t.active v j) a.1 a.2.1 e
  exact ⟨w,t.closed v j w b.1 b.2.1 q,p,q⟩

omit [Fintype V] in
theorem maskCard (S : Finset V) (x : V) : (G.mask x S).card = G.deg S x := by
  have a := G.countMask x (Subset.refl S)
  rwa [inter_eq_right.mpr (show G.mask x S ⊆ S from filter_subset _ _),eq_comm] at a

theorem layerMin (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    (few : G.Fewest (H.erase y)) {v : V} (i : v ∈ L) :
    G.deg L y ≤ G.deg L v := by
  have a := few.fewest _ (t.active v i).2.2
  rwa [G.layerTight t minH t.start,G.layerTight t minH i,G.maskCard,G.maskCard] at a

theorem tightSize (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) : 2 ≤ (G.tight S).card := by
  obtain ⟨x,hx,u,hu,ux,_,dx,du⟩ := G.tightPair h n hn o
  have i : ({x,u} : Finset V) ⊆ G.tight S := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [tight, *]
  have k := card_le_card i
  rwa [card_pair ux.symm] at k

theorem layerBounds (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v) :
    2 ≤ G.deg L y ∧ G.deg L y ≤ 5 ∧ G.deg L y < L.card := by
  have a := t.active y t.start
  have b := G.tightSize h n hn a.2.2
  rw [G.layerTight t minH t.start,G.maskCard] at b
  exact ⟨b,(G.monoDeg (show L ⊆ H from fun v i => (t.active v i).1) y).trans_eq a.2.1,
    G.degreeBound L y t.start⟩

theorem lowHits (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3)
    {v : V} (i : v ∈ L) (miss : G.adj x v ≠ 1) :
    G.deg H x = 5 ∧ ∀ u ∈ L, G.adj u v = 1 → G.adj x u = 1 := by
  have a := t.active v i
  have m := G.simple x v
  have e : G.adj x v = 0 := by omega
  have lx : G.deg (H.erase v)ᶜ x = G.deg Hᶜ x := by
    rw [compl_erase,deg,sum_insert (by simpa using a.1),e,zero_add]
    rfl
  have ex : x ∈ (H.erase v)ᶜ := by rw [compl_erase];exact mem_insert_of_mem hx
  have aux : ∀ u ∈ G.tight (H.erase v),
      G.deg (H.erase v)ᶜ x = 3 ∧ G.adj x u = 1 := by
    intro u hu
    obtain ⟨j,b⟩ := mem_filter.mp hu
    exact G.lowJoin h hn a.2.2 j b ex (lx.trans_le l)
  have size := G.tightSize h n hn a.2.2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.tight (H.erase v)).card by omega)
  have q := (aux w hw).1
  have := G.splitDeg h H x
  refine ⟨by omega,?_⟩
  intro u j b
  refine (aux u ?_).2
  rw [G.layerTight t minH i]
  exact mem_filter.mpr ⟨j,(G.sym v u).trans b⟩

omit [DecidableEq V] [Fintype V] in
theorem degreePos {U : Finset V} {x y : V} (hy : y ∈ U) (l : G.adj x y = 1) :
    1 ≤ G.deg U x := by
  have := G.monoDeg (singleton_subset_iff.mpr hy) x
  simpa [deg,l] using this

theorem hitBound (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3) (big : 6 < L.card) :
    (G.mask x L).card ≤ 5 := by
  by_cases a : ∀ v ∈ L, G.adj x v = 1
  · have eq : G.mask x L = L := by
      ext w
      exact ⟨fun i => (mem_filter.mp i).1,fun i => mem_filter.mpr ⟨i,a _ i⟩⟩
    have b := t.active y t.start
    have k := G.splitDeg h H x
    have j := G.monoDeg (show L ⊆ H from fun v i => (t.active v i).1) x
    rw [← G.maskCard,eq] at j
    have f : G.deg (H.erase y)ᶜ x = G.deg Hᶜ x + 1 := by
      rw [compl_erase,deg,sum_insert (by simpa using b.1),a y t.start,add_comm]
      rfl
    have e : x ∈ (H.erase y)ᶜ := by rw [compl_erase];exact mem_insert_of_mem hx
    obtain ⟨w,hw,_,_,_,_,d,_⟩ := G.tightPair h n hn b.2.2
    have u := (G.lowJoin h hn b.2.2 hw d e (by omega)).1
    omega
  push_neg at a
  obtain ⟨v,i,m⟩ := a
  rw [G.maskCard]
  exact (G.monoDeg (show L ⊆ H from fun v i => (t.active v i).1) x).trans_eq
    (G.lowHits h n hn t minH hx l i m).1

theorem hitIncidence (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3)
    {v : V} (j : v ∈ G.mask x L) :
    G.deg (L \ G.mask x L) v ≤ 4 ∧
      (G.deg (L \ G.mask x L) v = 4 → G.deg (G.mask x L) v = 1) := by
  let R := L \ G.mask x L
  by_cases a : G.deg R v = 0
  · exact ⟨le_of_eq_of_le a (by decide),fun k => by change G.deg R v = 4 at k;omega⟩
  have b := G.maskCard R v
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.mask v R).card by omega)
  obtain ⟨k,vw⟩ := mem_filter.mp hw
  obtain ⟨i,m⟩ := mem_sdiff.mp k
  have u := (mem_filter.mp j).1
  obtain ⟨a,ha,va,wa⟩ := G.layerTriangle h n hn t minH u i vw
  have p := (G.lowHits h n hn t minH hx l i (fun q => m (mem_filter.mpr ⟨i,q⟩))).2 a ha wa
  have pos := G.degreePos (show a ∈ G.mask x L from mem_filter.mpr ⟨ha,p⟩)
    ((G.sym v a).trans va)
  have f := G.monoDeg (show L ⊆ H from fun z hz => (t.active z hz).1) v
  have d := (t.active v u).2.1
  have dec := G.degUnion (show Disjoint (G.mask x L) R from disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) v
  have eq : G.mask x L ∪ R = L := union_sdiff_of_subset (filter_subset _ _)
  rw [eq] at dec
  change G.deg R v ≤ 4 ∧ (G.deg R v = 4 → _)
  omega

theorem layerProduct (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (t : G.Component H y L) (minH : ∀ v ∈ H, 5 ≤ G.deg H v)
    (few : G.Fewest (H.erase y))
    {x : V} (hx : x ∈ Hᶜ) (l : G.deg Hᶜ x ≤ 3) :
    (L.card - 5)*G.deg L y < 20 := by
  by_cases big : 6 < L.card
  · let S := G.mask x L
    let R := L \ S
    have j : S ⊆ L := filter_subset _ _
    have c : S.card ≤ 5 := G.hitBound h n hn t minH hx l big
    have r : R.card = L.card-S.card := card_sdiff j
    have upper : ∀ v ∈ S, G.deg R v ≤ 4 :=
      fun v i => (G.hitIncidence h n hn t minH hx l i).1
    have low : (∑ _v ∈ R, G.deg L y) ≤ ∑ v ∈ R, G.deg S v := by
      apply sum_le_sum
      intro v i
      obtain ⟨k,m⟩ := mem_sdiff.mp i
      have q := (G.lowHits h n hn t minH hx l k (fun p => m (mem_filter.mpr ⟨k,p⟩))).2
      have sub : G.mask v L ⊆ S := by
        intro u hu
        obtain ⟨hu,p⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hu,q u hu ((G.sym u v).trans p)⟩
      have eq : G.mask v L ⊆ G.mask v S := by
        intro u hu
        exact mem_filter.mpr ⟨sub hu,(mem_filter.mp hu).2⟩
      have e := card_le_card eq
      rw [G.maskCard,G.maskCard] at e
      exact (G.layerMin t minH few k).trans e
    have sym : (∑ v ∈ R, G.deg S v) = ∑ v ∈ S, G.deg R v := by
      unfold deg
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => G.sym u v
    rw [sym] at low
    simp at low
    have small : (∑ v ∈ S, G.deg R v) ≤ ∑ _v ∈ S, 4 := sum_le_sum upper
    simp at small
    have k : (L.card-5)*G.deg L y ≤ R.card*G.deg L y :=
      Nat.mul_le_mul_right _ (by omega)
    apply Nat.lt_of_not_ge
    intro g
    have eq : ∀ v ∈ S, G.deg R v = 4 := by
      intro v i
      have a := sum_erase_add S (G.deg R) i
      have b : (∑ w ∈ S.erase v, G.deg R w) ≤ ∑ _w ∈ S.erase v, 4 :=
        sum_le_sum fun w hw => upper w (mem_erase.mp hw).2
      simp [card_erase_of_mem i] at b
      have := upper v i
      omega
    have z : G.total S = S.card := by
      have a : ∀ v ∈ S, G.deg S v = 1 :=
        fun v i => (G.hitIncidence h n hn t minH hx l i).2 (eq v i)
      unfold total
      rw [sum_congr rfl a]
      simp
    obtain ⟨w,hw⟩ := G.twiceEdges S
    omega
  have b := (G.layerBounds h n hn t minH).2.1
  have a := Nat.mul_le_mul (show L.card-5 ≤ 1 by omega) b
  omega
end BL.Graph
