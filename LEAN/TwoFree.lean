import Saturated
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {M X H S T C F L : Finset V} {D : ℕ} {u v w x y : V}

structure TwoFree (X : Finset V) : Prop where
  iso : G.isolatedFive X
  after : ∀ x ∈ Xᶜ, G.deg Xᶜ x = 5 → G.isolatedFive (insert x X)

def nearFive (H : Finset V) := (G.level H 6).filter (fun v => 0 < G.deg (G.level H 5) v)

omit [Fintype V] [DecidableEq V] in
theorem edgeDistinct (a : G.adj u v = 1) : u ≠ v := by
  rintro rfl;rw [G.loop] at a;contradiction

omit [Fintype V] in
theorem hasNeighbor (h : 0 < G.deg H v) : ∃ w ∈ H, G.adj v w = 1 := by
  rw [← G.maskCard] at h
  obtain ⟨w,a⟩ := card_pos.mp h
  exact ⟨w,mem_filter.mp a⟩

omit [Fintype V] in
theorem eraseDegree (i : v ∈ H) (u : V) :
    G.deg (H.erase v) u + G.adj u v = G.deg H u := sum_erase_add _ _ i

theorem twoTriangle (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+4) (l : 5 ≤ Xᶜ.card)
    (f : G.TwoFree X) (hx : x ∈ G.level Xᶜ 5) (hy : y ∈ G.level Xᶜ 5) (ne : y ≠ x)
    (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y)
    (du : G.deg Xᶜ u = 5 + G.adj u x + G.adj u y)
    (dv : G.deg Xᶜ v = 5 + G.adj v x + G.adj v y) (a : G.adj u v = 1) :
    ∃ w ∈ Xᶜ, G.deg Xᶜ w = 5 + G.adj w x + G.adj w y ∧
      G.adj w u = 1 ∧ G.adj w v = 1 := by
  obtain ⟨ix,dx⟩ := mem_filter.mp hx
  obtain ⟨iy,dy⟩ := mem_filter.mp hy
  have iy' : y ∈ (insert x X)ᶜ := by rw [compl_insert];exact mem_erase.mpr ⟨ne,iy⟩
  have dy' : G.deg (insert x X)ᶜ y = 5 := by
    rw [compl_insert]
    have := G.eraseDegree ix y
    have := f.iso y iy x ix dy dx
    omega
  have next := G.deleteFive reg (G.deleteFive reg ex f.iso ix dx) (f.after x ix dx) iy' dy'
  have one := card_insert_of_not_mem (mem_compl.mp ix)
  have two := card_insert_of_not_mem (mem_compl.mp iy')
  have b := card_add_card_compl X
  have c := card_add_card_compl (insert y (insert x X))
  have p := G.exactTriangle reg bad mx df next (by omega) (by omega) (u:=u) (v:=v)
  rw [compl_insert,compl_insert] at p
  have d (z : V) : G.deg ((Xᶜ.erase x).erase y) z + G.adj z x + G.adj z y =
      G.deg Xᶜ z := by
    have := G.eraseDegree ix z
    have := G.eraseDegree (mem_erase.mpr ⟨ne,iy⟩) z
    omega
  obtain ⟨w,hw,q,r,s⟩ := p (mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,hu⟩⟩)
    (mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,hv⟩⟩) (by have := d u;omega) (by have := d v;omega) a
  exact ⟨w,mem_of_mem_erase (mem_of_mem_erase hw),by have := d w;omega,r,s⟩

omit [Fintype V] in
theorem tripleInside (p : 3 ≤ H.card) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, y ≠ x ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.erase x).card by omega)
  have := card_erase_add_one hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((H.erase x).erase y).card by omega)
  obtain ⟨a,b⟩ := mem_erase.mp hy
  obtain ⟨c,d⟩ := mem_erase.mp hz
  obtain ⟨e,g⟩ := mem_erase.mp d
  exact ⟨x,hx,y,b,z,g,a,e,c⟩

theorem sevenBound (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+4) (l : 5 ≤ Xᶜ.card)
    (f : G.TwoFree X) (hu : u ∈ Xᶜ) (du : G.deg Xᶜ u = 7) :
    G.deg (G.level Xᶜ 5) u ≤ 6 := by
  let F := G.level Xᶜ 5
  have i : F ⊆ Xᶜ := filter_subset _ _
  have sub : G.mask u F ⊆ G.mask u Xᶜ :=
    fun _ h => mem_filter.mpr ⟨i (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  by_contra ng
  change ¬G.deg F u ≤ _ at ng
  have c := G.maskCard F u
  have eq := eq_of_subset_of_card_le sub (by rw [G.maskCard Xᶜ];omega)
  obtain ⟨x,hx,y,hy,z,hz,b,d,e⟩ := tripleInside
    (show 3 ≤ (G.mask u F).card by omega)
  obtain ⟨ix,a⟩ := mem_filter.mp hx
  obtain ⟨iy,g⟩ := mem_filter.mp hy
  obtain ⟨iz,r⟩ := mem_filter.mp hz
  have low (v : V) (p : v ∈ F) : G.deg Xᶜ v = 5 := (mem_filter.mp p).2
  have zx := f.iso z (i iz) x (i ix) (low z iz) (low x ix)
  have zy := f.iso z (i iz) y (i iy) (low z iz) (low y iy)
  obtain ⟨w,hw,_,wu,wz⟩ := G.twoTriangle reg bad mx df ex k l f ix iy b hu (i iz)
    (G.edgeDistinct a) (G.edgeDistinct g) d e (by omega) (by have := low z iz;omega) r
  have mem : w ∈ G.mask u F := by
    rw [eq];exact mem_filter.mpr ⟨hw,(G.sym u w).trans wu⟩
  have := f.iso w hw z (i iz) (low w (mem_filter.mp mem).1) (low z iz)
  omega

theorem parentData (f : G.TwoFree X) (h : u ∈ G.nearFive Xᶜ) :
    u ∈ Xᶜ ∧ G.deg Xᶜ u = 6 ∧ G.deg (G.level Xᶜ 5) u = 1 ∧
      ∃ x ∈ G.level Xᶜ 5, G.adj u x = 1 := by
  obtain ⟨i,p⟩ := mem_filter.mp h
  obtain ⟨j,d⟩ := mem_filter.mp i
  obtain ⟨x,hx,a⟩ := G.hasNeighbor p
  refine ⟨j,d,?_,x,hx,a⟩
  have sub : G.mask u (G.level Xᶜ 5) ⊆ {x} := by
    intro w hw
    obtain ⟨yw,b⟩ := mem_filter.mp hw
    obtain ⟨h1,h2⟩ := mem_filter.mp yw
    obtain ⟨x1,x2⟩ := mem_filter.mp hx
    exact mem_singleton.mpr (G.uniqueParent f.iso f.after j h1 x1 d h2 x2 b a)
  have := card_le_card sub
  rw [card_singleton,G.maskCard] at this
  omega

theorem forbidSingle (f : G.TwoFree X) (hx : x ∈ G.level Xᶜ 5)
    (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ) (ux : u ≠ x) (vx : v ≠ x)
    (u5 : G.deg Xᶜ u = 5 + G.adj u x) (v5 : G.deg Xᶜ v = 5 + G.adj v x) :
    G.adj u v = 0 := by
  obtain ⟨i,d⟩ := mem_filter.mp hx
  have a := f.after x i d
  unfold isolatedFive at a
  rw [compl_insert] at a
  have := G.eraseDegree i u
  have := G.eraseDegree i v
  exact a _ (mem_erase.mpr ⟨ux,hu⟩) _ (mem_erase.mpr ⟨vx,hv⟩) (by omega) (by omega)

theorem nearWitness (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+4) (l : 5 ≤ Xᶜ.card)
    (f : G.TwoFree X) (hu : u ∈ G.nearFive Xᶜ) (hv : v ∈ G.nearFive Xᶜ)
    (adj : G.adj u v = 1) :
    ∃ w ∈ Xᶜ, G.deg Xᶜ w = 7 ∧ G.adj w u = 1 ∧ G.adj w v = 1 := by
  obtain ⟨iu,du,_,x,hx,ux⟩ := G.parentData f hu
  obtain ⟨iv,dv,_,y,hy,vy⟩ := G.parentData f hv
  have ix := (mem_filter.mp hx).1
  have dx := (mem_filter.mp hx).2
  have iy := (mem_filter.mp hy).1
  have dy := (mem_filter.mp hy).2
  have ne : y ≠ x := by
    rintro rfl
    have := G.forbidSingle f hy iu iv (G.edgeDistinct ux) (G.edgeDistinct vy)
      (by omega) (by omega)
    omega
  have uy : G.adj u y = 0 := by
    have : G.adj u y ≠ 1 := fun e => ne (G.uniqueParent f.iso f.after iu iy ix du dy dx e ux)
    have := G.simple u y;omega
  have vx : G.adj v x = 0 := by
    have : G.adj v x ≠ 1 := fun e => ne (G.uniqueParent f.iso f.after iv iy ix dv dy dx vy e)
    have := G.simple v x;omega
  have nv : v ≠ x := by rintro rfl;omega
  have nu : u ≠ y := by rintro rfl;omega
  obtain ⟨w,hw,q,wu,wv⟩ := G.twoTriangle reg bad mx df ex k l f hx hy ne iu iv
    (G.edgeDistinct ux) nu nv (G.edgeDistinct vy) (by omega) (by omega) adj
  have nw : w ≠ x := by rintro rfl;rw [G.sym] at wv;omega
  have mw : w ≠ y := by rintro rfl;rw [G.sym] at wu;omega
  have bx : G.adj w x ≠ 0 := by
    intro e
    have := G.forbidSingle f hy hw iv mw (G.edgeDistinct vy) (by omega) (by omega)
    omega
  have by' : G.adj w y ≠ 0 := by
    intro e
    have := G.forbidSingle f hx hw iu nw (G.edgeDistinct ux) (by omega) (by omega)
    omega
  have := G.simple w x
  have := G.simple w y
  exact ⟨w,hw,by omega,wu,wv⟩

end BL.Graph
