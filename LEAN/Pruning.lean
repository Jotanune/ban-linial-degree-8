import Flat
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

/-- The score is twice the total graph edge count minus twice the cut. -/
theorem scoreCut (h : G.regular8) (A : Finset V) :
    G.score A + 2*G.cut A = 8*Fintype.card V := by
  have a := G.balance h A
  have b := G.balance h Aᶜ
  rw [← G.cutSymm] at b
  have c := card_add_card_compl A
  unfold score
  omega

theorem coreMassEdges (h : G.regular8) (hn : ¬G.packing)
    {A : Finset V} (c : G.core A) (out : A.card+3 ≤ Fintype.card V) :
    G.total A + 2*Fintype.card V + 12 ≤ 10*A.card := by
  have k := card_add_card_compl A
  have a := G.balance h A
  have b := G.balance h Aᶜ
  rw [← G.cutSymm] at b
  have d := G.sparse (G.outside hn c) (by omega)
  omega

theorem risk (h : G.regular8) (hn : ¬G.packing)
    {A : Finset V} {x : V} (hx : x ∉ A) (out : A.card + 4 ≤ Fintype.card V)
    (low : ∀ y ∈ A, 3 ≤ G.deg A y)
    (req : ∀ y ∈ A, G.deg A y = 3 → G.adj y x = 1)
    (four : 4 ≤ G.deg A x)
    (bound : 10*A.card ≤ G.total A + 2*G.deg A x + 2*Fintype.card V) : False := by
  have c : G.core (insert x A) := by
    refine ⟨insert_nonempty _ _,fun y hy => ?_⟩
    rw [deg,sum_insert hx]
    rcases mem_insert.mp hy with v|v
    · subst y;unfold deg at four;omega
    have a := low y v
    have b := req y v
    unfold deg at a b
    omega
  have i := card_insert_of_not_mem hx
  have := G.coreMassEdges h hn c (by omega)
  rw [G.insertTotal A x hx] at this
  omega

theorem minCoreVisible (h : G.regular8) (hn : ¬G.packing)
    {S T : Finset V} (o : G.LeastCore S) (c : G.core T)
    (d : G.degenerate 4 T) (small : G.cut T ≤ G.cut S) :
    G.cut T = G.cut S ∧ S.card ≤ T.card ∧ (T.card = S.card → G.LeastCore T) := by
  have f : G.feasible T := by
    refine ⟨d,fun U i ne => ?_⟩
    obtain ⟨x,hx,l⟩ := G.outside hn c U i ne
    exact ⟨x,hx,by omega⟩
  have a := G.scoreCut h T
  have b := G.scoreCut h S
  have v := o.best T f
  have p : G.Optimal T :=
    ⟨f,fun U e => (o.best U e).trans (by omega)⟩
  exact ⟨by omega,o.least T p c,fun eq => ⟨p,c,fun U u i => eq.trans_le (o.least U u i)⟩⟩

theorem lowOutsideBound (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) {y : V} (hy : y ∈ Sᶜ)
    (k : 5 ≤ G.deg S y) :
    G.deg S y = 5 ∧ G.tight S ⊆ G.mask y S := by
  obtain ⟨v,hv,_,_,_,_,dv,_⟩ := G.tightPair h n hn o
  have t := G.splitDeg h S y
  have a := (G.lowJoin h hn o hv dv hy (by omega)).1
  refine ⟨by omega,?_⟩
  intro u hu
  obtain ⟨i,d⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨i,(G.lowJoin h hn o i d hy (by omega)).2⟩

theorem tightBudgetUpper (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) : (G.tight S).card ≤ 5 := by
  obtain ⟨y,hy,l⟩ := G.lowOutside h n hn o
  have t := G.splitDeg h S y
  obtain ⟨k,i⟩ := G.lowOutsideBound h n hn o hy (by omega)
  exact (card_le_card i).trans_eq ((G.maskCard S y).trans k)

omit [Fintype V] in
theorem completeBound (S : Finset V) : G.total S ≤ S.card*(S.card-1) := by
  have a : G.total S ≤ ∑ _v ∈ S, (S.card-1) := by
    apply sum_le_sum
    intro x hx
    have := G.degreeBound S x hx
    omega
  simpa using a

theorem gaps (h : G.regular8) (S : Finset V) :
    (∑ x ∈ S, (8-G.deg S x)) + G.total Sᶜ = 8*Sᶜ.card := by
  have a : (∑ x ∈ S, (8-G.deg S x)) = G.cut S := by
    apply sum_congr rfl
    intro x _
    have := G.splitDeg h S x
    omega
  have b := G.balance h Sᶜ
  rw [← G.cutSymm] at b
  omega

theorem vertexGap (h : G.regular8) {S : Finset V} {x : V} (hx : x ∈ Sᶜ)
    {v : V} :
    8 - G.deg S v ≤ Sᶜ.card ∧
    (G.adj x v = 1 → G.deg S v < 8) ∧ (8 - G.deg S v = Sᶜ.card → G.adj x v = 1) := by
  have a := G.splitDeg h S v
  have b : G.mask v Sᶜ ⊆ Sᶜ := filter_subset _ _
  have c := G.maskCard Sᶜ v
  have l := card_le_card b
  refine ⟨by omega,?_,?_⟩
  · intro j
    have := G.degreePos hx ((G.sym v x).trans j)
    omega
  intro j
  have eq := eq_of_subset_of_card_le b (by omega)
  have ex : x ∈ G.mask v Sᶜ := by rwa [eq]
  exact (G.sym x v).trans (mem_filter.mp ex).2

theorem expansionDegree (h : G.regular8)
    {R : Finset V} (d : G.degenerate 3 R) {x : V} (hx : x ∈ R)
    (low : ∀ v ∈ R, G.deg R x ≤ G.deg R v) :
    5 ≤ G.deg Rᶜ x ∧ 9 ≤ G.deg Rᶜ x + R.card ∧ G.deg Rᶜ x ≤ 8 ∧
    8 ≤ G.deg Rᶜ x + G.total R / R.card ∧
    G.total R + 2*G.deg Rᶜ x ≤ 16+(R.card-1)*(R.card-2) ∧
    (4 ≤ R.card → G.total R + 2*G.deg Rᶜ x + 12 ≤ 16 + 6*(R.card-1)) := by
  obtain ⟨y,hy,l⟩ := d R Subset.rfl ⟨x,hx⟩
  have b := low y hy
  have c := G.splitDeg h R x
  have v := G.degreeBound R x hx
  have p := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
  have a : (∑ _y ∈ R, G.deg R x) ≤ G.total R := sum_le_sum low
  simp at a
  have i : G.deg R x ≤ G.total R / R.card :=
    (Nat.le_div_iff_mul_le p).mpr (by rwa [Nat.mul_comm])
  have k := G.eraseTotal R x hx
  have u := G.completeBound (R.erase x)
  rw [card_erase_of_mem hx, Nat.sub_sub,show (1:ℕ)+1=2 from rfl] at u
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro j
  have er := card_erase_of_mem hx
  have w := G.sparse (S := R.erase x) (fun T sub => d T (sub.trans (erase_subset _ _))) (by omega)
  omega

theorem oddShift (h : G.regular8) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) (k : S.card = Sᶜ.card + 1)
    {u : V} (hu : u ∈ S) (du : G.deg S u = 4) :
    G.LeastCore (insert u Sᶜ) := by
  obtain ⟨a,_,c,_⟩ := G.shiftFour h hn o hu du
  have b := G.complementOpt a
  rw [compl_erase] at b
  refine ⟨b,c,fun T f g => ?_⟩
  rw [card_insert_of_not_mem (by simpa using hu),← k]
  exact o.least T f g

theorem oddExchange (h : G.regular8) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) (k : S.card = Sᶜ.card + 1)
    {u z : V} (hu : u ∈ S) (du : G.deg S u = 4) (hz : z ∈ Sᶜ)
    (dz : G.deg S z = 4) (miss : G.adj z u = 0) :
    G.LeastCore (insert z (S.erase u)) := by
  have a := G.oddShift h hn o k hu du
  have b : (insert u Sᶜ).card = (insert u Sᶜ)ᶜ.card + 1 := by
    have := card_add_card_compl S
    have := card_add_card_compl (insert u Sᶜ)
    have c := card_insert_of_not_mem (show u ∉ Sᶜ by simpa using hu)
    omega
  have d : G.deg (insert u Sᶜ) z = 4 := by
    rw [deg,sum_insert (by simpa using hu),miss]
    have := G.splitDeg h S z
    unfold deg at this dz
    omega
  have q := G.oddShift h hn a b (mem_insert_of_mem hz) d
  rwa [compl_insert,compl_compl] at q

theorem noCliqueFive (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {A : Finset V} (five : A.card = 5)
    (clique : ∀ v ∈ A, ∀ w ∈ A, w ≠ v → G.adj v w = 1) : False := by
  have c : G.core A := by
    refine ⟨card_pos.mp (by omega),fun v i => ?_⟩
    have k : A.erase v ⊆ G.mask v A := by
      intro w hw
      obtain ⟨ne,j⟩ := mem_erase.mp hw
      exact mem_filter.mpr ⟨j,clique v i w j ne⟩
    have t := card_le_card k
    rw [G.maskCard,card_erase_of_mem i,five] at t
    exact t
  have := G.mass h n hn c
  omega
end BL.Graph
