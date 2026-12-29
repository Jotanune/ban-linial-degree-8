import BLSeparate
import NextRows

/- A bridge back to the checkpoint. The rows and the small-order
   cases only need the two normal profiles. The final assembly uses the
   separately proved parameter-gap result. No proof imports BLFinal. -/
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Raw5 := Bool × ℤ × Finset Label
def lab (i : ℕ) : Label := ⟨i%15, by omega⟩
def first5 := (range 5).image lab

/-- All data required for a five-mark state. The doubled edge count on a
    pair detects an edge, including the case of equal indices. -/
def Matches5 (s : Tables Label) (c : BL.Mask.State) : Prop :=
  c.n = 5 ∧ s.xs.toFinset = first5 ∧ s.ε = c.eps ∧
  (∀ z, s.a z = c.a z) ∧ (∀ z, s.ex z ∅ = -c.f z) ∧
  (∀ z, ∀ i : Fin 5, s.contact z (lab i) = c.c z i) ∧
  (∀ i j : Fin 5, s.edges {lab i,lab j} = if (c.ad i).testBit j then 1 else 0)

instance (s : Tables Label) (c : BL.Mask.State) : Decidable (Matches5 s c) := by
  unfold Matches5
  infer_instance

def forgetTwo : BL.Mask.Projection := ⟨false,#[0,1,2],[3],[4]⟩

def rowBits (S : Finset Label) :=
  BL.Mask.Projection.bits ((List.range 4).filter fun i => decide (lab i ∈ S))

def fiveTable (e : ℕ) (Q : Finset Label) (r : Raw5) :=
  takeAt 4 (child e Q) (decode r)

def fiveState (e : ℕ) (Q : Finset Label) (r : Raw5) :=
  ((BL.Mask.root e 0).step ⟨false,3,rowBits Q⟩).step ⟨r.1,r.2.1.toNat,rowBits r.2.2⟩

def passRow (e : ℕ) (Q : Finset Label) (r : Raw5) : Bool :=
  let c := fiveState e Q r
  decide (Matches5 (fiveTable e Q r) c) &&
    BL.Mask.projectionOK c (BL.Mask.root e 0) forgetTwo

/-- Each of the four original lists is checked by kernel reduction. -/
theorem rows06_ok : rows06.all (passRow 0 {1,2}) = true := by decide +kernel
theorem rows07_ok : rows07.all (passRow 0 {0,1,2}) = true := by decide +kernel
theorem rows16_ok : rows16.all (passRow 1 {1,2}) = true := by decide +kernel
theorem rows17_ok : rows17.all (passRow 1 {0,1,2}) = true := by decide +kernel

theorem pairCount {n : ℕ} (H : Graph (Fin n)) (x y : Fin n) :
    H.total {x,y} = 2*H.adj x y := by
  by_cases a : x = y
  · subst y; simp [total,deg,H.loop]
  simp [total,deg,a,H.loop,H.sym y x,two_mul]

variable {n m D e : ℕ} {H : Graph (Fin n)} {s : Tables Label}
    {t : Tables (Fin n)} {p : Label ↪ Fin n} {c : BL.Mask.State} {L : Bool → Finset (Fin n)}

theorem toLive5 (u : Matches5 s c) (a : Mirror p s t)
    (b : H.Encodes t L m D e) (sp : ∀ z, H.degenerate 3 (L z)) :
    BL.Mask.Live H m D e c := by
  obtain ⟨len,ns,ep,sz,df,cont,edge⟩ := u
  let v : ℕ → Fin n := fun i => p (lab i)
  have names : BL.Mask.marks v c.n = t.xs.toFinset := by
    rw [BL.Mask.marks,len,a.names,ns,first5]
    ext x
    simp [v]
  have at5 (i : ℕ) (hi : i < c.n) : lab i ∈ s.xs.toFinset := by
    rw [ns]
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  refine ⟨v,L,?_,?_,?_,?_,?_,?_,?_,?_,sp⟩
  · intro i hi j hj eq
    have vi : i < 5 := by simpa [len] using hi
    have vj : j < 5 := by simpa [len] using hj
    have := congrArg Fin.val (p.injective eq)
    simpa [lab,Nat.mod_eq_of_lt (show i < 15 by omega),
      Nat.mod_eq_of_lt (show j < 15 by omega)] using this
  · intro z; rw [names,b.parts]
  · intro z; rw [names]; exact b.sep z
  · rw [← ep,← a.parity,b.eps]
  · intro z; rw [← sz z,← a.side,b.sizes]
  · intro z
    have f := b.ex z ∅ (empty_subset _)
    have g := a.ex z ∅ (empty_subset _)
    rw [map_empty,df] at g
    rw [g,union_empty] at f
    omega
  · intro z i hi
    let j : Fin 5 := ⟨i,by omega⟩
    rw [← b.contact z _ (names ▸ (show v i ∈ BL.Mask.marks v c.n from
      mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))]
    exact ((a.contact z (lab i) (at5 i hi)).trans (cont z j)).symm
  · intro i j hi hj
    have sub : {lab i,lab j} ⊆ s.xs.toFinset :=
      insert_subset (at5 i hi) (singleton_subset_iff.mpr (at5 j hj))
    have f := b.edges _ (map_subset_map.mpr sub |>.trans a.names.ge)
    rw [a.edges _ sub,edge ⟨i,by omega⟩ ⟨j,by omega⟩] at f
    simp only [map_insert,map_singleton,pairCount] at f
    unfold v
    by_cases h : (c.ad i).testBit j = true
    · rw [if_pos h] at f
      exact iff_of_true h (by omega)
    rw [if_neg h] at f
    exact iff_of_false h (by omega)

def plainLimit (e : ℕ) : BL.Mask.Limits := ⟨9-(e:ℤ),0,0⟩

theorem plainRoot (e : ℕ) (he : e ≤ 1) :
    BL.Mask.Refuted (plainLimit e) (BL.Mask.root e 0) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact BL.Mask.excluded0
  exact BL.Mask.excluded1

theorem plainRange (reg : H.regular8) (bad : ¬ H.packing)
    (ord : Fintype.card (Fin n) = 2*m+e) (parity : e ≤ 1)
    (lb : 17 ≤ Fintype.card (Fin n)) (de : D ≤ e)
    {M : Finset (Fin n)} (mx : H.Maximal M) (mc : M.card = m)
    (df : H.total M + 12 + 2*D = 6*M.card) :
    BL.Mask.Range H (plainLimit e) m D e := by
  by_cases high : 106 ≤ Fintype.card (Fin n)
  · exact (bad ((H.equivalence reg).mp (BL.internal106 H reg high))).elim
  obtain ⟨S,o⟩ := H.leastExists reg (by omega) bad
  have a := H.firstLow reg bad ord parity lb (by omega) mx mc df o
  have f := H.flatTwo reg bad ord parity (by omega) mx mc df
  refine ⟨reg,bad,ord,parity,by omega,by simp [plainLimit];omega,
    by simp [plainLimit,de],?_,f,⟨M,mx,mc,df⟩⟩
  intro X feas
  have := H.scoreCut reg S
  have := H.scoreCut reg X
  have := o.best X feas
  simp only [plainLimit]
  omega

/-- Returning label 3 to the first side and label 4 to the second gives
    a checked projection to a previously refuted normal root. -/
theorem noFifth {k : ℕ} (hk : k ≤ 1) {Q : Finset Label} {rs : List Raw5}
    (pass : rs.all (passRow k Q) = true) : ¬ fifth k Q rs := by
  rintro ⟨r,hr,n,p,t,a,H,m,D,e,M,b,mx,mc,df,_,L,enc,sp⟩
  have good := List.all_eq_true.mp pass r hr
  simp only [passRow,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨match5,project⟩ := good
  have live := toLive5 match5 a enc sp
  have ord := b.ord
  have parity := b.parity
  have lb := b.lb
  have eq : k = e := by
    have ep := match5.2.2.1
    have h := enc.eps
    rw [a.parity] at h
    change (fiveTable k Q r).ε = _ at h
    rw [ep] at h
    change (k:ℤ) = e at h
    omega
  subst e
  have rg := plainRange b.reg b.bad b.ord b.parity (by omega) b.de mx mc df
  exact BL.Mask.Refuted.project (plainRoot k hk) project H rg live

/-- Exhaustion of the four lists of 7, 8, 6 and 7 rows. -/
theorem noRemainingRows (e : ℕ) : ¬ remainingRows e := by
  unfold remainingRows
  split
  · exact not_or.mpr ⟨noFifth (by decide) rows06_ok,noFifth (by decide) rows07_ok⟩
  exact not_or.mpr ⟨noFifth (by decide) rows16_ok,noFifth (by decide) rows17_ok⟩

/-- The order range formerly assigned to the ten remaining P10 checks
    only needs the two normal profiles. No order-16 profile is used. -/
theorem smallPacking (H : Graph (Fin n)) (reg : H.regular8)
    (lo : 17 ≤ n) (hi : n ≤ 26) : H.packing := by
  by_contra bad
  let m := n / 2
  let e := n % 2
  have ord : Fintype.card (Fin n) = 2*m+e := by rw [Fintype.card_fin];unfold m e;omega
  have parity : e ≤ 1 := by unfold e;omega
  have lb : 17 ≤ Fintype.card (Fin n) := by simpa using lo
  have ub : Fintype.card (Fin n) ≤ 26 := by simpa using hi
  obtain ⟨M,D,mx,mc,df⟩ := H.middleDeficit reg bad ord (by omega)
  obtain ⟨S,o⟩ := H.leastExists reg (by omega) bad
  obtain ⟨de,q⟩ := H.smallParameters reg bad ord parity lb ub mx mc df o
  have a := H.firstLow reg bad ord parity lb (by omega) mx mc df o
  have live := BL.Mask.least_root (D:=D) (k:=0) reg bad ord parity lb o (by omega) (by omega)
  exact plainRoot e parity H (plainRange reg bad ord parity lb de mx mc df) live

end BL.Uniform

namespace BL
universe u

theorem internal17_26 {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)
    (reg : G.regular8) (lo : 17 ≤ Fintype.card V) (hi : Fintype.card V ≤ 26) :
    G.internal := by
  let v := (Fintype.equivFin V).symm
  exact (G.equivalence reg).mpr (numberedBack G v
    (Uniform.smallPacking _ (numberedReg G reg v) lo hi))

/-- Reassemble the earlier checkpoint, separately from the shorter final proof. -/
theorem viaCheckpoint : BL.Target.{u} := by
  intro V _ _ G reg lb
  by_contra bad
  obtain ⟨lo,hi,r,b,a|⟨_,gap|rows⟩⟩ := residual105 G reg lb bad
  · exact bad (internal17_26 G reg lo a.1)
  · exact Mask.noParamGap _ r b lo hi gap
  exact Uniform.noRemainingRows _ rows
end BL
