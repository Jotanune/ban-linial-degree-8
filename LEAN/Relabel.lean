import Checker
import Mathlib.Logic.Equiv.Basic
open Finset BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def relabel (p : Equiv.Perm V) : BL.Graph V where
  adj x y := G.adj (p x) (p y)
  simple _ _ := G.simple _ _
  sym _ _ := G.sym _ _
  loop _ := G.loop _

def renamed (p : Equiv.Perm V) (S : Finset V) := S.map p.symm.toEmbedding

variable (p : Equiv.Perm V)
omit [DecidableEq V] [Fintype V] in
@[simp] theorem memRen {x : V} {S : Finset V} :
    x ∈ renamed p S ↔ p x ∈ S := by
  simp [renamed,Equiv.symm_apply_eq]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem cardRen (S : Finset V) : (renamed p S).card = S.card := card_map _

omit [DecidableEq V] [Fintype V] in
@[simp] theorem degRen (S : Finset V) (x : V) :
    (G.relabel p).deg (renamed p S) x = G.deg S (p x) := by
  simp [deg,renamed,sum_map,relabel]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem totalRen (S : Finset V) :
    (G.relabel p).total (renamed p S) = G.total S := by
  unfold total
  simp_rw [G.degRen]
  simp [renamed,sum_map]

omit [DecidableEq V] [Fintype V] in
theorem maxRen {S : Finset V} (mx : G.Maximal S) :
    (G.relabel p).Maximal (renamed p S) := by
  intro T k
  have t : renamed p (renamed p.symm T) = T := by ext; simp
  rw [cardRen] at k
  have := mx (renamed p.symm T) (by simpa using k)
  rw [G.totalRen]
  rwa [← G.totalRen p (renamed p.symm T),t] at this

omit [DecidableEq V] [Fintype V] in
theorem degenerateRen {S : Finset V} (d : G.degenerate 3 S) :
    (G.relabel p).degenerate 3 (renamed p S) := by
  intro T i nt
  have t : renamed p (renamed p.symm T) = T := by ext; simp
  have a : renamed p.symm T ⊆ S := by
    intro x h
    simpa using (memRen p).mp (i ((memRen p.symm).mp h))
  obtain ⟨x,hx,l⟩ := d _ a (card_pos.mp (by simpa using card_pos.mpr nt))
  refine ⟨p.symm x, (memRen p.symm).mp hx, ?_⟩
  rw [← t,G.degRen,Equiv.apply_symm_apply]
  exact l

omit [DecidableEq V] in
theorem regRen (h : G.regular8) : (G.relabel p).regular8 := by
  intro x
  have t : renamed p univ = univ := by ext; simp
  rw [← t,G.degRen,h]

omit [DecidableEq V] [Fintype V] in
theorem coreBack {S : Finset V} (c : (G.relabel p).core S) :
    G.core (renamed p.symm S) := by
  refine ⟨card_pos.mp (by simpa using card_pos.mpr c.1),fun x hx => ?_⟩
  have t : renamed p (renamed p.symm S) = S := by ext; simp
  have a := c.2 (p.symm x) ((memRen p.symm).mp hx)
  rwa [← t,G.degRen,Equiv.apply_symm_apply] at a

omit [DecidableEq V] [Fintype V] in
theorem badRen (bad : ¬G.packing) : ¬(G.relabel p).packing := by
  rintro ⟨S,T,a,b,d⟩
  exact bad ⟨_,_,G.coreBack p a,G.coreBack p b,disjoint_left.mpr fun _ i j =>
    disjoint_left.mp d ((memRen p.symm).mp i) ((memRen p.symm).mp j)⟩

variable {m D e : ℕ} {g : Tables V} {L : Bool → Finset V}

omit [DecidableEq V] in
theorem rangeRen (r : G.RangeData m D e) : (G.relabel p).RangeData m D e := by
  obtain ⟨J,mx,j,f⟩ := r.flat
  exact ⟨G.regRen p r.reg,G.badRen p r.bad,r.ord,r.parity,r.lb,r.de,
    _,G.maxRen p mx,by simpa using j,by simpa using f⟩

omit [DecidableEq V] [Fintype V] in
theorem fixedRen {C : Finset V} (fix : ∀ x ∈ C, p x = x) {S : Finset V}
    (i : S ⊆ C) : renamed p S = S := by
  ext x
  rw [memRen]
  constructor
  · intro h
    have := p.injective (fix _ (i h))
    rwa [this] at h
  · intro h
    rwa [fix x (i h)]

theorem encodesRen (t : G.Encodes g L m D e) (fix : ∀ x ∈ g.xs.toFinset, p x = x) :
    (G.relabel p).Encodes g (fun z => renamed p (L z)) m D e := by
  have a := fixedRen p fix (Subset.refl _)
  refine ⟨?_,?_,t.eps,?_,?_,?_,?_⟩
  · intro z
    ext x
    have b : x ∈ g.xs.toFinset ↔ p x ∈ g.xs.toFinset := by
      nth_rw 1 [← a]
      rw [memRen]
    rw [mem_compl,mem_union,memRen,memRen,← t.parts,mem_compl,mem_union,b]
  · intro z
    exact disjoint_left.mpr fun x hx ix =>
      disjoint_left.mp (t.sep z) ((memRen p).mp hx) (by rwa [fix x ix])
  · intro z; simp [t.sizes]
  · intro z i h; simp [t.contact z i h,fix i h]
  · intro S i
    have b := G.totalRen p S
    rw [fixedRen p fix i] at b
    rw [b,t.edges S i]
  intro z S i
  have b : renamed p (L z ∪ S) = renamed p (L z) ∪ S := by
    have h : renamed p (L z ∪ S) = renamed p (L z) ∪ renamed p S := by ext; simp
    rwa [fixedRen p fix i] at h
  rw [t.ex z S i,← b]
  simp [excess]

/-- A single fresh label suffices, without any symmetry of the original graph. -/
def Possible (g : Tables V) : Prop :=
  ∃ (H : BL.Graph V) (m D e : ℕ) (M : Finset V), H.RangeData m D e ∧
    H.Maximal M ∧ M.card = m ∧ H.total M + 12 + 2*D = 6*M.card ∧ H.Live m D e g

def indexedStep (fresh : Tables V → V) (supply : Tables V → Hint V) (g : Tables V) :=
  if fresh g ∈ g.xs.toFinset then none else successors [fresh g] supply g

theorem relabelChild (r : G.RangeData m D e)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (deficit : G.total M + 12 + 2*D = 6*M.card)
    (t : G.Encodes g L m D e) (large : ∀ z, 4 ≤ (L z).card)
    (d : ∀ z, G.degenerate 3 (L z)) (hg : Normalized g)
    {req : Demand V} (h : G.Answer g L req)
    {v : V} (ne : v ∉ g.xs.toFinset) :
    ∃ row ∈ options g req, Possible (takeAt v g row) := by
  obtain ⟨z,hz,i,x,hx,l⟩ := h
  let σ := Equiv.swap v x
  have a : σ v = x := Equiv.swap_apply_left _ _
  have f : ∀ y ∈ g.xs.toFinset, σ y = y := by
    intro y hy
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; exact disjoint_left.mp (t.sep z) hx hy)
  have t' := G.encodesRen σ t f
  have r' := G.rangeRen σ r
  have large' : ∀ z, 4 ≤ (renamed σ (L z)).card := fun w => by simpa using large w
  have hv : v ∈ renamed σ (L z) := (memRen σ).mpr (by rwa [a])
  have low : (G.relabel σ).deg (renamed σ (L z) ∪ req.blocked z) v ≤ 3 := by
    have eq : renamed σ (L z ∪ req.blocked z) = renamed σ (L z) ∪ req.blocked z := by
      have u : renamed σ (L z ∪ req.blocked z) =
          renamed σ (L z) ∪ renamed σ (req.blocked z) := by ext; simp
      rwa [fixedRen σ f i] at u
    rwa [← eq,G.degRen,a]
  have hw := (G.relabel σ).realWitness r' t' large' hv req hz i low
  refine ⟨_,options_complete hg hw,G.relabel σ,m,D,e,renamed σ M,r',G.maxRen σ mx,
    by simpa using mc,by simpa using deficit,moveNormalized v hg hw,_,
    (G.relabel σ).transfer r' t' hv,?_⟩
  intro w T j
  apply G.degenerateRen σ (d w) T
  apply j.trans
  unfold moved
  split
  next eq => subst w; exact erase_subset _ _
  exact Subset.rfl

theorem indexedSound (fresh : Tables V → V) (supply : Tables V → Hint V)
    (fuel : ℕ) (pass : closed (indexedStep fresh supply) fuel g = true) :
    ¬ Possible g := by
  refine closed_sound (indexedStep fresh supply) Possible ?_ fuel g pass
  rintro s cs hs ⟨H,m',D',e',M,r,mx,mc,df,hg,L,t,d⟩
  unfold indexedStep at hs
  split at hs
  · contradiction
  next v =>
    unfold successors at hs
    split at hs
    next ok =>
      have large : ∀ z, 4 ≤ (L z).card := by
        apply H.sizeGuard r t
        simp only [safeSize,decide_eq_true_eq] at ok
        intro z
        cases z
        · exact ok.1
        exact ok.2
      have h := H.inspectSound r t large mx mc df d (supply s)
      cases a : inspectHint s (supply s) with
      | unknown => simp [a] at hs
      | reject =>
        rw [a] at h
        exact False.elim h
      | branch req =>
        rw [a] at h
        obtain ⟨row,b,u⟩ := H.relabelChild r mx mc df t large d hg h v
        simp only [a,Option.some.injEq] at hs
        rw [← hs]
        exact ⟨_,List.mem_flatMap.mpr ⟨fresh s,by simp,List.mem_map.mpr ⟨row,b,rfl⟩⟩,u⟩
    contradiction
end BL.Graph
