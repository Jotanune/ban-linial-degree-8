import Mirror
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform

def child (e : ℕ) (Q : Finset Label) :=
  takeAt 3 (seed e) ⟨false,3,Q⟩

def rowList : List (Row Label) :=
  [⟨false,3,{1,2}⟩,⟨false,3,{0,2}⟩,⟨false,3,{0,1}⟩,⟨false,3,{0,1,2}⟩]

def data (r : Row Label) := (r.z,r.d,r.mask)
def decode (v : Bool × ℤ × Finset Label) : Row Label := ⟨v.1,v.2.1,v.2.2⟩
theorem decodeRows (xs : List (Row Label)) : (xs.map data).map decode = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.map_cons,ih];rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rootRows : (options (seed 0) (single false ∅)).map data = rowList.map data ∧
    (options (seed 1) (single false ∅)).map data = rowList.map data := by decide +kernel


theorem compose {U V W : Type} [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {p : U ↪ V} {q : V ↪ W} {s : Tables U} {t : Tables V} {u : Tables W}
    (m : Mirror p s t) (b : Mirror q t u) : Mirror (p.trans q) s u := by
  refine ⟨by rw [b.names,m.names,map_map],b.parity.trans m.parity,
    b.side.trans m.side,b.deficit.trans m.deficit,?_,?_,?_⟩
  · intro z i j
    exact (b.contact z (p i) (by rw [m.names];exact mem_map_of_mem p j)).trans (m.contact z i j)
  · intro S i
    rw [← map_map,b.edges _ (by rw [m.names];exact map_subset_map.mpr i),m.edges _ i]
  intro z S i
  rw [← map_map,b.ex _ _ (by rw [m.names];exact map_subset_map.mpr i),m.ex _ _ i]

theorem seedSymm (e : ℕ) {p : Label ↪ Label}
    (sy : ({0,1,2} : Finset Label).map p = {0,1,2}) : Mirror p (seed e) (seed e) := by
  refine ⟨?_,rfl,rfl,rfl,fun _ _ _ => rfl,?_,?_⟩
  · change ({0,1,2} : Finset Label) = ({0,1,2} : Finset Label).map p
    exact sy.symm
  · intro S _;simp [rootTable,seed]
  intro z S _;simp [rootTable,seed]

theorem swapChild (e : ℕ) (Q : Finset Label) (p : Label ↪ Label)
    (sy : ({0,1,2} : Finset Label).map p = {0,1,2}) (j : p 3 = 3)
    (h : ({1,2} : Finset Label).map p = Q) (w : Projects (child e Q)) :
    Projects (child e {1,2}) := by
  obtain ⟨n,f,t,m,b⟩ := w
  have z := (seedSymm e sy).next 3 ⟨false,3,{1,2}⟩
  simp only [mapped,j,h] at z
  exact ⟨n,p.trans f,t,compose z m,b⟩

theorem firstSplit (e : ℕ) (parity : e ≤ 1) (live : Projects (seed e)) :
    Projects (child e {1,2}) ∨ Projects (child e {0,1,2}) := by
  have rows : options (seed e) (single false ∅) = rowList := by
    have d : (options (seed e) (single false ∅)).map data = rowList.map data := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
      · exact rootRows.1
      exact rootRows.2
    simpa only [decodeRows] using congrArg (List.map decode) d
  have ok : indexedStep (fun _ : State => 3) (fun _ => .rest false) (seed e) =
      some (rowList.map (takeAt 3 (seed e))) := by
    have fresh : (3:Label) ∉ (seed e).xs.toFinset := by
      change (3:Label) ∉ ([0,1,2] : List Label).toFinset
      decide
    have safe : safeSize (seed e) = true := by
      simp only [safeSize,seed,rootTable,decide_eq_true_eq]
      omega
    unfold indexedStep
    rw [if_neg fresh]
    simp [successors,safe,inspectHint,rows]
  obtain ⟨b,hb,w⟩ := cover _ _ _ _ ok live
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  simp only [rowList,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inl w
  · exact .inl (swapChild e {0,2} (Equiv.swap 0 1).toEmbedding
      (by decide) (by decide) (by decide) w)
  · exact .inl (swapChild e {0,1} (Equiv.swap 0 2).toEmbedding
      (by decide) (by decide) (by decide) w)
  exact .inr w

structure Instruction where
  next : Label
  reason : Hint Label
  keep : State → Bool
  perms : State → List (Equiv.Perm Label)

def run (a : Instruction) (s : State) :=
  reduced (fun _ => a.next) (fun _ => a.reason) a.keep a.perms s

inductive Script where
  | halt
  | step (a : Instruction) (subtrees : List Script)

def pass : ℕ → State → Script → Bool
  | 0, _, _ => false
  | _+1, _, .halt => false
  | k+1, s, .step a trees =>
    match run a s with
    | none => false
    | some cs => decide (cs.length = trees.length) &&
        (cs.zip trees).all (fun p => pass k p.1 p.2)

theorem zipCover {α β : Type} (xs : List α) (ys : List β)
    (len : xs.length = ys.length) {x : α} (h : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rcases List.mem_cons.mp h with rfl|u
      · exact ⟨b,by simp⟩
      obtain ⟨y,v⟩ := ih ys len u
      exact ⟨y,by simp [v]⟩

theorem join {s : State} {cs : List State} (a : Instruction)
    (step : run a s = some cs) (done : ∀ c ∈ cs, ¬ Projects c) :
    ¬Projects s := by
  intro live
  obtain ⟨c,i,h⟩ := uniformCover _ _ _ _ _ _ step live
  exact done c i h

theorem passSound (fuel : ℕ) (s : State) (tree : Script) (h : pass fuel s tree = true) :
    ¬ Projects s := by
  induction fuel generalizing s tree with
  | zero => contradiction
  | succ k ih =>
    cases tree with
    | halt => contradiction
    | step a ts =>
      cases b : run a s with
      | none => simp [pass,b] at h
      | some cs =>
        simp only [pass,b,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
        apply join a b
        intro c i
        obtain ⟨t,j⟩ := zipCover cs ts h.1 i
        exact ih c t (h.2 _ j)

def twoCases (e : ℕ) := Projects (child e {1,2}) ∨ Projects (child e {0,1,2})

universe u
theorem residual {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)
    (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    H.regular8 ∧ ¬H.packing ∧
      ((17 ≤ n ∧ n ≤ 26 ∧ ∀ plan : OrderRows.Plans, OrderRows.checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ twoCases (n%2)))) := by
  obtain ⟨r,b,k|⟨size,k|t⟩⟩ := remaining G reg lb bad
  · exact ⟨r,b,.inl k⟩
  · exact ⟨r,b,.inr ⟨size,.inl k⟩⟩
  exact ⟨r,b,.inr ⟨size,.inr (firstSplit _ (by omega) (projectRoot (by omega) t))⟩⟩

end BL.Uniform
