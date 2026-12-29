import Propagation
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {M X : Finset V} {D : ℕ}

theorem exactTriangle (h : G.regular8) (hn : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+2) (l : 3 ≤ Xᶜ.card)
    {u v : V} (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ)
    (du : G.deg Xᶜ u = 5) (dv : G.deg Xᶜ v = 5) (uv : G.adj u v = 1) :
    ∃ w ∈ Xᶜ, G.deg Xᶜ w = 5 ∧ G.adj w u = 1 ∧ G.adj w v = 1 := by
  have ne : v ≠ u := by rintro rfl;rw [G.loop] at uv;contradiction
  have a := G.splitDeg h X u
  have b := G.splitDeg h X v
  have iu := mem_compl.mp hu
  have iv := mem_compl.mp hv
  have nv : v ∉ insert u X := by simp [ne,iv]
  have uu : G.deg (insert u X) v = 4 := by
    rw [deg,sum_insert iu,G.sym v u,uv]
    unfold deg at b dv
    omega
  let T := insert v (insert u X)
  have size : T.card = X.card + 2 := by
    unfold T
    rw [card_insert_of_not_mem nv,card_insert_of_not_mem iu]
  have total : G.total T = G.total X + 14 := by
    unfold T
    rw [G.insertTotal _ _ nv,G.insertTotal _ _ iu]
    omega
  have eq := ex.eq
  have out := (G.degenerateOr hn T).resolve_left (by
    intro low
    have := G.propagate mx low (by omega)
    omega)
  have nk := card_add_card_compl T
  have nj := card_add_card_compl X
  obtain ⟨w,hw,q⟩ := out Tᶜ Subset.rfl (card_pos.mp (by omega))
  have comp : Tᶜ = (Xᶜ.erase u).erase v := by simp [T]
  rw [comp] at hw q
  have i := (mem_erase.mp (mem_erase.mp hw).2).2
  have e := sum_erase_add Xᶜ (G.adj w) hu
  have f := sum_erase_add (Xᶜ.erase u) (G.adj w) (mem_erase.mpr ⟨ne,hv⟩)
  have one := G.simple w u
  have two := G.simple w v
  have j := ex.high w i
  unfold deg at q j
  refine ⟨w,i,?_,by omega,by omega⟩
  unfold deg
  omega

def isolatedFive (X : Finset V) :=
  ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, G.deg Xᶜ x = 5 → G.deg Xᶜ y = 5 → G.adj x y = 0

theorem deleteFive (h : G.regular8) (ex : G.ExactSide D X) (iso : G.isolatedFive X)
    {x : V} (hx : x ∈ Xᶜ) (dx : G.deg Xᶜ x = 5) : G.ExactSide D (insert x X) := by
  have a := G.splitDeg h X x
  have eq := ex.eq
  refine ⟨G.peelOne ex.sparse (by omega),?_,?_⟩
  · rw [card_insert_of_not_mem (mem_compl.mp hx),G.insertTotal _ _ (mem_compl.mp hx)]
    omega
  rw [compl_insert]
  intro y hy
  have i := (mem_erase.mp hy).2
  have j := ex.high y i
  have q := sum_erase_add Xᶜ (G.adj y) hx
  have l := G.simple y x
  have e := iso y i x hx
  unfold deg at j e dx ⊢
  omega

theorem uniqueParent (iso : G.isolatedFive X)
    (after : ∀ x ∈ Xᶜ, G.deg Xᶜ x = 5 → G.isolatedFive (insert x X))
    {w u v : V} (hw : w ∈ Xᶜ) (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ)
    (dw : G.deg Xᶜ w = 6) (du : G.deg Xᶜ u = 5) (dv : G.deg Xᶜ v = 5)
    (wu : G.adj w u = 1) (wv : G.adj w v = 1) : u = v := by
  by_contra ne
  have we : w ≠ u := by rintro rfl;rw [G.loop] at wu;contradiction
  have b := iso v hv u hu dv du
  have l := sum_erase_add Xᶜ (G.adj w) hu
  have q := sum_erase_add Xᶜ (G.adj v) hu
  have a := after u hu du
  unfold isolatedFive at a
  rw [compl_insert] at a
  unfold deg at dw dv a
  have := a w (mem_erase.mpr ⟨we,hw⟩) v (mem_erase.mpr ⟨Ne.symm ne,hv⟩)
    (by omega) (by omega)
  omega
end BL.Graph
