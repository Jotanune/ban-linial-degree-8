import Adjacent
import Width
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

/- A 6-regular induced graph with independent links and no quadrangles
    has at least 37 vertices. The neighbourhood count avoids division. -/
omit [Fintype V] in
theorem sixMoore {H : Finset V} (ne : H.Nonempty)
    (six : ∀ v ∈ H, G.deg H v = 6)
    (tri : ∀ u ∈ H, ∀ v ∈ H, ∀ w ∈ H, G.adj u v = 1 → G.adj u w = 1 → G.adj v w = 0)
    (square : ∀ u ∈ H, ∀ v ∈ H, ∀ w ∈ H, ∀ y ∈ H, u ≠ v → w ≠ y →
      G.adj u w = 1 → G.adj u y = 1 → G.adj v w = 1 → G.adj v y = 1 → False) :
    37 ≤ H.card := by
  obtain ⟨u,i⟩ := ne
  let L := G.mask u H
  have lu : u ∉ L := by simp [L,mask,G.loop]
  have sub : L ⊆ H := filter_subset _ _
  have cnt : L.card = 6 := (G.maskCard H u).trans (six _ i)
  have ex (v : V) (hv : v ∈ L) : G.adj u v = 1 := (mem_filter.mp hv).2
  have tot : G.arcs H L = 36 := by
    rw [G.arcsSwap]
    unfold arcs
    rw [sum_congr rfl (show ∀ v ∈ L, G.deg H v = 6 from fun w h => six w (sub h))]
    simp [cnt]
  have zero : G.arcs L L = 0 := by
    apply sum_eq_zero
    intro v hv
    apply sum_eq_zero
    exact fun w hw => tri _ i _ (sub hv) _ (sub hw) (ex _ hv) (ex _ hw)
  let R := H \ insert u L
  have lim (v : V) (hv : v ∈ R) : G.deg L v ≤ 1 := by
    obtain ⟨j,a⟩ := mem_sdiff.mp hv
    have q : u ≠ v := by
      intro b
      exact a (mem_insert.mpr (Or.inl b.symm))
    rw [← G.maskCard]
    apply card_le_one.mpr
    intro w hw y hy
    obtain ⟨r,d⟩ := mem_filter.mp hw
    obtain ⟨s,e⟩ := mem_filter.mp hy
    by_contra f
    exact square _ i _ j _ (sub r) _ (sub s) q f (ex _ r) (ex _ s) d e
  have cap : G.arcs R L ≤ R.card := by simpa using sum_le_sum lim
  have j := insert_subset i sub
  have d : Disjoint (insert u L) R := disjoint_sdiff_self_right
  have c := G.arcsLeft L d
  rw [union_sdiff_of_subset j,tot] at c
  have z : G.arcs (insert u L) L = G.deg L u + G.arcs L L := sum_insert lu
  have b := G.monoDeg sub u
  rw [six _ i] at b
  have l : R.card = H.card - (insert u L).card := card_sdiff j
  rw [card_insert_of_not_mem lu,cnt] at l
  omega

omit [Fintype V] [DecidableEq V] in
theorem sixNe {x y : V} (a : G.adj x y = 1) : x ≠ y := by
  intro e;rw [e,G.loop] at a;contradiction

theorem sixJump (reg : G.regular8) (bad : ¬G.packing) {M X : Finset V} {D : ℕ}
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (size : X.card + 3 = M.card) (ex : G.total X + 12 + 2*D = 6*X.card+2)
    (six : ∀ v ∈ Xᶜ, G.deg Xᶜ v = 6) (lb : 7 ≤ Xᶜ.card) : 37 ≤ Xᶜ.card := by
  have few (u : V) (i : u ∈ Xᶜ) : G.deg X u = 2 := by
    have := G.splitDeg reg X u
    have := six _ i
    omega
  have tri (u : V) (i : u ∈ Xᶜ) (v : V) (j : v ∈ Xᶜ) (w : V) (k : w ∈ Xᶜ)
      (a : G.adj u v = 1) (b : G.adj u w = 1) : G.adj v w = 0 := by
    have iu := mem_compl.mp i
    have vu := (G.sixNe a).symm
    have wu := (G.sixNe b).symm
    have iv : v ∉ insert u X := by simp [vu,mem_compl.mp j]
    have := G.simple v w
    by_cases c : G.adj v w = 1
    · have wv := (G.sixNe c).symm
      have iw : w ∉ insert v (insert u X) := by simp [wv,wu,mem_compl.mp k]
      have s : (insert w (insert v (insert u X))).card = M.card := by
        rw [card_insert_of_not_mem iw,card_insert_of_not_mem iv,card_insert_of_not_mem iu]
        omega
      have f := mx _ s
      rw [G.insertTotal _ _ iw,G.insertTotal _ _ iv,G.insertTotal _ _ iu,few _ i] at f
      have vd := few _ j
      have wd := few _ k
      unfold deg at f vd wd
      rw [sum_insert iv,sum_insert iu,sum_insert iu,G.sym w v,c,G.sym w u,b,G.sym v u,a] at f
      omega
    omega
  apply G.sixMoore (card_pos.mp (by omega)) six tri
  intro u i v j w k y l uv wy a b c d
  have iu := mem_compl.mp i
  have wu := (G.sixNe a).symm
  have iw : w ∉ insert u X := by simp [wu,mem_compl.mp k]
  have c1 : G.core Xᶜ := ⟨card_pos.mp (by omega),fun z h => by rw [six _ h];decide⟩
  have o := G.outside bad c1
  rw [compl_compl] at o
  have dw : G.deg (insert u X) w = 3 := by
    have f := few _ k
    unfold deg at f ⊢
    rw [sum_insert iu,G.sym w u,a,f]
  let T := insert w (insert u X)
  have comp : Tᶜ = (Xᶜ.erase u).erase w := by simp [T]
  have sz : T.card = X.card+2 := by
    unfold T
    rw [card_insert_of_not_mem iw,card_insert_of_not_mem iu]
  have dz (z : V) (h : z ∈ Tᶜ) :
      G.deg Tᶜ z + G.adj z u + G.adj z w = 6 ∧ 5 ≤ G.deg Tᶜ z := by
    rw [comp] at h ⊢
    have t := (mem_erase.mp (mem_erase.mp h).2).2
    have s := six _ t
    have f := sum_erase_add Xᶜ (G.adj z) i
    have g := sum_erase_add (Xᶜ.erase u) (G.adj z) (mem_erase.mpr ⟨wu,k⟩)
    have := G.simple z u
    have := G.simple z w
    have u1 : G.adj z u = 1 → G.adj z w = 0 := by
      intro e
      exact tri _ i _ t _ k ((G.sym u z).trans e) a
    unfold deg at s ⊢
    omega
  have exactT : G.ExactSide D T := by
    refine ⟨G.peelOne (G.peelOne o (by rw [few _ i]; decide)) dw.le,?_,fun z h => (dz z h).2⟩
    rw [sz]
    unfold T
    rw [G.insertTotal _ _ iw,G.insertTotal _ _ iu,dw,few _ i]
    omega
  have hm : v ∈ Tᶜ := by
    rw [comp]
    exact mem_erase.mpr ⟨G.sixNe c,mem_erase.mpr ⟨uv.symm,j⟩⟩
  have hn : y ∈ Tᶜ := by
    rw [comp]
    exact mem_erase.mpr ⟨wy.symm,mem_erase.mpr ⟨(G.sixNe b).symm,l⟩⟩
  have := card_add_card_compl T
  have := card_add_card_compl X
  have dv := dz v hm
  have dy := dz y hn
  have yu := (G.sym y u).trans b
  obtain ⟨z,hz,_,zv,zy⟩ := G.exactTriangle reg bad mx df exactT
    (by omega) (by omega) hm hn (by omega) (by omega) d
  rw [comp] at hz
  have z0 := (mem_erase.mp (mem_erase.mp hz).2).2
  have := tri _ z0 _ j _ l zv zy
  omega
end BL.Graph
