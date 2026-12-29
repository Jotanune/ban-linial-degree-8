import Small
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def tight (S : Finset V) := S.filter fun x => G.deg S x = 4

structure Fewest (S : Finset V) : Prop extends G.LeastCore S where
  fewest : ∀ T, G.LeastCore T → (G.tight S).card ≤ (G.tight T).card

theorem fewestExists (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing) :
    ∃ S, G.Fewest S := by
  classical
  obtain ⟨S,o⟩ := G.leastExists h n hn
  obtain ⟨T,ht,l⟩ := exists_min_image (univ.filter G.LeastCore) (fun W => (G.tight W).card)
    ⟨S,mem_filter.mpr ⟨mem_univ _,o⟩⟩
  exact ⟨T,(mem_filter.mp ht).2,fun R r => l R (mem_filter.mpr ⟨mem_univ _,r⟩)⟩

theorem exchange (h : G.regular8) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S)
    {x y : V} (hx : x ∈ S) (dx : G.deg S x = 4)
    (hy : y ∈ Sᶜ) (dy : G.deg Sᶜ y ≤ 3) : G.LeastCore (insert y (S.erase x)) := by
  obtain ⟨ey,yx⟩ := G.lowJoin h hn o hx dx hy dy
  have xy := (G.sym x y).trans yx
  have nx := mem_compl.mp hy
  have nxy : x ≠ y := by rintro rfl; contradiction
  have ny : y ∉ S.erase x := fun k => nx (mem_erase.mp k).2
  have sx : x ∉ Sᶜ.erase y := by simp [hx]
  have low := (G.shiftFour h hn o hx dx).2.1
  have dr : G.degenerate 3 (Sᶜ.erase y) :=
    fun U i => G.outside hn o.core U (i.trans (erase_subset _ _))
  have eq : (insert y (S.erase x))ᶜ = insert x (Sᶜ.erase y) := by
    ext z
    by_cases zx : z = x
    · subst z; simp [nxy]
    simp [zx]
  have scoreEq : G.score (insert y (S.erase x)) = G.score S := by
    unfold score
    rw [eq,G.insertTotal _ _ ny,G.insertTotal _ _ sx,G.eraseTotal S x hx,
        G.eraseTotal Sᶜ y hy]
    have a := G.splitDeg h S x
    have b := G.splitDeg h S y
    have c := sum_erase_add S (G.adj y) hx
    have d := sum_erase_add Sᶜ (G.adj x) hy
    unfold deg at a b dx ey ⊢
    omega
  have f : G.feasible (insert y (S.erase x)) :=
    ⟨G.insertSparse low y,by rw [eq]; exact G.insertSparse dr x⟩
  have same : (insert y (S.erase x)).card = S.card := by
    rw [card_insert_of_not_mem ny,card_erase_of_mem hx]
    have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    omega
  refine ⟨⟨f,fun T a => (o.best T a).trans_eq scoreEq.symm⟩,⟨insert_nonempty _ _,?_⟩,
    fun T a b => same.trans_le (o.least T a b)⟩
  intro z hz
  have a := sum_insert (f := G.adj z) ny
  rcases mem_insert.mp hz with zy | hz
  · subst z
    have c := G.splitDeg h S y
    have d := sum_erase_add S (G.adj y) hx
    unfold deg at c ey ⊢
    omega
  have i := (mem_erase.mp hz).2
  have c := o.core.2 z i
  have d := sum_erase_add S (G.adj z) hx
  have b := G.simple z x
  have v : G.deg S z = 4 → G.adj z y = 1 :=
    fun l => (G.sym z y).trans (G.lowJoin h hn o i l hy dy).2
  unfold deg at c v ⊢
  omega

def active (H : Finset V) (x : V) :=
  x ∈ H ∧ G.deg H x = 5 ∧ G.LeastCore (H.erase x)

theorem propagateActive (h : G.regular8) (hn : ¬G.packing)
    {H : Finset V} {x y : V} (a : G.active H y)
    (hx : x ∈ H) (dx : G.deg H x = 5) (xy : G.adj x y = 1) : G.active H x := by
  obtain ⟨hy,dy,o⟩ := a
  have ne : x ≠ y := by rintro rfl; rw [G.loop] at xy; contradiction
  have u := sum_erase_add H (G.adj x) hy
  have v := sum_erase_add H (G.adj y) hy
  rw [G.loop,add_zero] at v
  have c := G.splitDeg h (H.erase y) y
  unfold deg at dx dy c
  have e := G.exchange h hn o (mem_erase.mpr ⟨ne,hx⟩) (by unfold deg;omega)
    (show y ∈ (H.erase y)ᶜ by simp) (by unfold deg;omega)
  have f : insert y ((H.erase y).erase x) = H.erase x := by
    ext z
    by_cases q : z = y
    · subst z; simp [hy,ne.symm]
    simp [q]
  rw [f] at e
  exact ⟨hx,dx,e⟩

theorem tightNeighbor (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) {x : V} (hx : x ∈ S) (dx : G.deg S x = 4) :
    ∃ u ∈ S, u ≠ x ∧ G.adj u x = 1 ∧ G.deg S u = 4 := by
  have d := (G.shiftFour h hn o hx dx).2.1
  have a := G.mass h n hn o.core
  have c := card_erase_of_mem hx
  obtain ⟨u,hu,e⟩ := d _ Subset.rfl (card_pos.mp (by omega))
  obtain ⟨ux,us⟩ := mem_erase.mp hu
  have f := o.core.2 u us
  have b := sum_erase_add S (G.adj u) hx
  have := G.simple u x
  unfold deg at e f
  refine ⟨u,us,ux,by omega,?_⟩
  unfold deg
  omega


theorem activeTriangle (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {H : Finset V} (minH : ∀ v ∈ H, 5 ≤ G.deg H v) {x y : V}
    (a : G.active H y) (hx : x ∈ H) (dx : G.deg H x = 5) (xy : G.adj x y = 1) :
    ∃ u, G.active H u ∧ G.adj u x = 1 ∧ G.adj u y = 1 := by
  have ne : x ≠ y := by rintro rfl; rw [G.loop] at xy; contradiction
  have d := sum_erase_add H (G.adj x) a.1
  unfold deg at dx
  obtain ⟨u,hu,_,ux,du⟩ := G.tightNeighbor h n hn a.2.2 (mem_erase.mpr ⟨ne,hx⟩)
    (by unfold deg;omega)
  have i := (mem_erase.mp hu).2
  have c := sum_erase_add H (G.adj u) a.1
  have j := minH u i
  have s := G.simple u y
  unfold deg at j du
  have uy : G.adj u y = 1 := by omega
  exact ⟨u,G.propagateActive h hn a i (by unfold deg;omega) uy,ux,uy⟩
end BL.Graph
