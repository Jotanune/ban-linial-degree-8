import Extremal
open Finset
namespace BL.Graph
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : BL.Graph V)

theorem tightPair (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) :
    ∃ x ∈ S, ∃ u ∈ S, u ≠ x ∧ G.adj u x = 1 ∧ G.deg S x = 4 ∧ G.deg S u = 4 := by
  obtain ⟨x,hx,l⟩ := o.feasible.1 S Subset.rfl o.core.1
  have dx := le_antisymm l (o.core.2 x hx)
  have d := (G.shiftFour h hn o hx dx).2.1
  have a := G.mass h n hn o.core
  have c := card_erase_of_mem hx
  obtain ⟨u,hu,e⟩ := d _ Subset.rfl (card_pos.mp (by omega))
  obtain ⟨ux,us⟩ := mem_erase.mp hu
  have f := o.core.2 u us
  have b := sum_erase_add S (G.adj u) hx
  have := G.simple u x
  unfold deg at e f
  refine ⟨x,hx,u,us,ux,by omega,dx,?_⟩
  unfold deg
  omega

theorem lowOutside (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) : ∃ y ∈ Sᶜ, G.deg Sᶜ y ≤ 3 := by
  obtain ⟨x,hx,_,_,_,_,dx,_⟩ := G.tightPair h n hn o
  have c := (G.shiftFour h hn o hx dx).2.2.2
  have := card_add_card_compl S
  exact G.outside hn o.core _ Subset.rfl (card_pos.mp (by omega))

theorem frameMin (h : G.regular8) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) {y : V} (hy : y ∈ Sᶜ) (dy : G.deg Sᶜ y ≤ 3) :
    ∀ x ∈ insert y S, 5 ≤ G.deg (insert y S) x := by
  intro x hx
  have out := mem_compl.mp hy
  rw [deg, sum_insert out]
  rcases mem_insert.mp hx with e | hx
  · subst x
    have := G.splitDeg h S y
    unfold deg at this dy
    omega
  have l := o.core.2 x hx
  by_cases a : G.deg S x = 4
  · have t := (G.lowJoin h hn o hx a hy dy).2
    rw [G.sym x y, t]
    unfold deg at a
    omega
  unfold deg at a l
  omega

structure Triangle (x u y : V) (A B : Finset V) : Prop where
  xu : x ≠ u
  xy : x ≠ y
  uy : u ≠ y
  xuEdge : G.adj x u = 1
  xyEdge : G.adj x y = 1
  uyEdge : G.adj u y = 1
  parts : ∀ v, v ∈ A ↔ v ∉ B ∧ v ≠ x ∧ v ≠ u ∧ v ≠ y
  outside : x ∉ B ∧ u ∉ B ∧ y ∉ B
  da : G.degenerate 3 A
  db : G.degenerate 3 B
  contacts : ∀ v ∈ ({x,u,y} : Finset V), G.deg A v = 3 ∧ G.deg B v = 3

theorem triangleRoot (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) :
    ∃ x ∈ S, ∃ u ∈ S, ∃ y ∈ Sᶜ, G.deg Sᶜ y = 3 ∧
      G.Triangle x u y (Sᶜ.erase y) ((S.erase x).erase u) := by
  obtain ⟨x,hx,u,hu,ux,ex,dx,du⟩ := G.tightPair h n hn o
  obtain ⟨y,hy,dy⟩ := G.lowOutside h n hn o
  obtain ⟨d,ey⟩ := G.lowJoin h hn o hx dx hy dy
  have ez := (G.lowJoin h hn o hu du hy dy).2
  have yout := mem_compl.mp hy
  have xy : x ≠ y := by rintro rfl; contradiction
  have uy : u ≠ y := by rintro rfl; contradiction
  have i := G.sym x u
  have j := G.sym x y
  have k := G.sym u y
  have b := (G.shiftFour h hn o hx dx).2.1
  refine ⟨x,hx,u,hu,y,hy,d,ux.symm,xy,uy,i.trans ex,j.trans ey,k.trans ez,?_,?_,?_,?_,?_⟩
  · intro v
    simp only [mem_erase,mem_compl]
    by_cases vx : v = x
    · subst v; simp [hx]
    by_cases vu : v = u
    · subst v; simp [hu]
    simp [vx,vu,and_comm]
  · simp [ux.symm,yout]
  · exact fun T l => G.outside hn o.core T (l.trans (erase_subset _ _))
  · exact fun T l => b T (l.trans (erase_subset _ _))
  intro v hv
  have a₁ := G.splitDeg h S v
  have a₂ := sum_erase_add Sᶜ (G.adj v) hy
  have a₃ := sum_erase_add S (G.adj v) hx
  have a₄ := sum_erase_add (S.erase x) (G.adj v) (mem_erase.mpr ⟨ux,hu⟩)
  have a₅ := G.loop v
  unfold deg at dx du d a₁ ⊢
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> omega
end BL.Graph
