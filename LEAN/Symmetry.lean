import Relabel
open Finset BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g b : Tables V} {L : Bool → Finset V} {m D e : ℕ}

/-- Only selected representatives need pass the size and normalization checks. -/
def matchesRow (p : Equiv.Perm V) (g b : Tables V) (z : Bool) : Prop :=
  b.a z = g.a z ∧ b.f z = g.f z ∧
  (∀ i ∈ b.xs.toFinset, b.contact z i = g.contact z (p i)) ∧
  ∀ S ∈ g.xs.toFinset.powerset,
    b.edges (renamed p S) = g.edges S ∧ b.ex z (renamed p S) = g.ex z S

def matchesTable (p : Equiv.Perm V) (g b : Tables V) : Prop :=
  b.ε = g.ε ∧ b.xs.toFinset = renamed p g.xs.toFinset ∧
    matchesRow p g b false ∧ matchesRow p g b true

instance (p : Equiv.Perm V) (g b : Tables V) : Decidable (matchesTable p g b) := by
  unfold matchesTable matchesRow
  infer_instance

omit [Fintype V] in
theorem matchesAll {p : Equiv.Perm V} (iso : matchesTable p g b) (z : Bool) :
    matchesRow p g b z := by
  cases z
  · exact iso.2.2.1
  exact iso.2.2.2

omit [Fintype V] in
theorem normalIso {p : Equiv.Perm V} (iso : matchesTable p g b)
    (n : Normalized g) : Normalized b := by
  refine ⟨by rw [iso.1];exact n.parity,?_,?_,?_⟩
  · intro z; rw [(matchesAll iso z).1]; exact n.side z
  · intro z; rw [(matchesAll iso z).2.1]; exact n.deficit z
  intro z
  obtain ⟨_,f,_,q⟩ := matchesAll iso z
  have v := (q ∅ (mem_powerset.mpr (empty_subset _))).2
  rw [n.empty] at v
  rw [f]
  simpa [renamed] using v

omit [Fintype V] in
theorem pullSet {p : Equiv.Perm V} (iso : matchesTable p g b)
    {T : Finset V} (i : T ⊆ b.xs.toFinset) :
    ∃ S ⊆ g.xs.toFinset, T = renamed p S := by
  rw [iso.2.1] at i
  refine ⟨renamed p.symm T,?_,by ext; simp⟩
  intro x hx
  simpa using (memRen p).mp (i ((memRen p.symm).mp hx))

theorem encodesIso {p : Equiv.Perm V} (iso : matchesTable p g b)
    (t : G.Encodes g L m D e) :
    (G.relabel p).Encodes b (fun z => renamed p (L z)) m D e := by
  refine ⟨?_,?_,iso.1.trans t.eps,?_,?_,?_,?_⟩
  · intro z
    ext x
    rw [mem_compl,mem_union,iso.2.1,memRen,memRen,memRen,← t.parts,mem_compl,mem_union]
  · intro z
    rw [iso.2.1]
    exact disjoint_left.mpr fun x hx ix =>
      disjoint_left.mp (t.sep z) ((memRen p).mp hx) ((memRen p).mp ix)
  · intro z; rw [(matchesAll iso z).1,t.sizes,cardRen]
  · intro z i h
    rw [(matchesAll iso z).2.2.1 i h,G.degRen]
    rw [iso.2.1] at h
    exact t.contact z _ ((memRen p).mp h)
  · intro T i
    obtain ⟨S,j,rfl⟩ := pullSet iso i
    rw [((matchesAll iso false).2.2.2 S (mem_powerset.mpr j)).1,G.totalRen,t.edges S j]
  intro z T i
  obtain ⟨S,j,rfl⟩ := pullSet iso i
  have eq : renamed p (L z ∪ S) = renamed p (L z) ∪ renamed p S := by ext; simp
  rw [((matchesAll iso z).2.2.2 S (mem_powerset.mpr j)).2,t.ex z S j,← eq]
  simp [excess]

theorem possibleIso {p : Equiv.Perm V} (iso : matchesTable p g b) (h : Possible g) :
    Possible b := by
  obtain ⟨H,m',D',e',M,r,mx,mc,df,hg,L',t,d⟩ := h
  exact ⟨H.relabel p,m',D',e',renamed p M,H.rangeRen p r,H.maxRen p mx,by simpa using mc,
    by simpa using df,normalIso iso hg,_,H.encodesIso iso t,fun z => H.degenerateRen p (d z)⟩
theorem indexedCover (fresh : Tables V → V) (supply : Tables V → Hint V)
    (s : Tables V) (cs : List (Tables V))
    (hs : indexedStep fresh supply s = some cs) (live : Possible s) :
    ∃ c ∈ cs, Possible c := by
  obtain ⟨H,m',D',e',M,r,mx,mc,df,hg,L,t,d⟩ := live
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

def trim (keep : Tables V → Bool) (perms : Tables V → List (Equiv.Perm V))
    (cs : List (Tables V)) : Option (List (Tables V)) :=
  let out := cs.filter keep
  if cs.all (fun c => keep c || out.any (fun b =>
      (perms c).any (fun p => decide (matchesTable p c b))))
  then some out else none

theorem trimSound (keep : Tables V → Bool) (perms : Tables V → List (Equiv.Perm V))
    (cs ds : List (Tables V)) (ok : trim keep perms cs = some ds)
    (live : ∃ c ∈ cs, Possible c) : ∃ b ∈ ds, Possible b := by
  obtain ⟨c,i,h⟩ := live
  simp only [trim] at ok
  split at ok
  next v =>
    simp only [Option.some.injEq] at ok
    rw [← ok]
    have a := List.all_eq_true.mp v c i
    simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at a
    rcases a with k|⟨b,j,p,_,e⟩
    · exact ⟨c,List.mem_filter.mpr ⟨i,k⟩,h⟩
    exact ⟨b,j,possibleIso e h⟩
  contradiction

def reduced (fresh : Tables V → V) (supply : Tables V → Hint V)
    (keep : Tables V → Bool) (perms : Tables V → List (Equiv.Perm V)) (s : Tables V) :=
  (indexedStep fresh supply s).bind (trim keep perms)

theorem reducedSound (fresh : Tables V → V) (supply : Tables V → Hint V)
    (keep : Tables V → Bool) (perms : Tables V → List (Equiv.Perm V))
    (fuel : ℕ) (pass : closed (reduced fresh supply keep perms) fuel g = true) :
    ¬ Possible g := by
  refine closed_sound (reduced fresh supply keep perms) Possible ?_ fuel g pass
  intro s ds ok h
  unfold reduced at ok
  cases hs : indexedStep fresh supply s with
  | none => simp [hs] at ok
  | some cs =>
    rw [hs] at ok
    exact trimSound keep perms cs ds ok (indexedCover fresh supply s cs hs h)
end BL.Graph
