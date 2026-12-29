import Pruning
import Peel
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def free (S : Finset V) := S.filter fun v => G.deg S v < 8
def must (S : Finset V) (r : ℕ) := S.filter fun v => 8-G.deg S v = r

def places (S : Finset V) (n : ℕ) :=
  let slots := ∑ x ∈ S, (8-G.deg S x)
  (8*(n-S.card)-slots)/2

def allowed (r E w : ℕ) : Prop :=
  5 ≤ w ∧ 9 ≤ w+r ∧ w ≤ 8 ∧ 8 ≤ w+(2*E)/r ∧
  2*E+2*w ≤ 16+(r-1)*(r-2) ∧ (4 ≤ r → 2*E+2*w+12 ≤ 16+6*(r-1))

instance (r E w : ℕ) : Decidable (allowed r E w) := by unfold allowed; infer_instance

def choices (S : Finset V) (n : ℕ) (earlier : Finset V → Bool) :=
  let r := n-S.card
  let E := G.places S n
  (G.free S).powerset.filter fun Q =>
    G.must S r ⊆ Q ∧ allowed r E Q.card ∧ earlier Q = true

theorem placesEq (h : G.regular8) (S : Finset V) :
    2*G.places S (Fintype.card V) = G.total Sᶜ := by
  have a := G.gaps h S
  obtain ⟨k,b⟩ := G.twiceEdges Sᶜ
  unfold places
  dsimp only
  rw [← card_compl]
  omega

theorem countOK (h : G.regular8) {S : Finset V} (d : G.degenerate 3 Sᶜ) :
    (∀ v ∈ S, 8-G.deg S v ≤ Sᶜ.card) ∧
    2*G.places S (Fintype.card V) ≤ Sᶜ.card*(Sᶜ.card-1) ∧
    (3 ≤ Sᶜ.card → 2*G.places S (Fintype.card V)+12 ≤ 6*Sᶜ.card) := by
  rw [G.placesEq h]
  refine ⟨?_,G.completeBound _,G.sparse d⟩
  intro v _
  have j := G.splitDeg h S v
  have k := card_le_card (show G.mask v Sᶜ ⊆ Sᶜ from filter_subset _ _)
  rw [G.maskCard] at k
  omega

theorem choiceCovers (h : G.regular8) {S : Finset V} (d : G.degenerate 3 Sᶜ)
    {x : V} (hx : x ∈ Sᶜ) (l : ∀ v ∈ Sᶜ, G.deg Sᶜ x ≤ G.deg Sᶜ v)
    {earlier : Finset V → Bool} (tie : earlier (G.mask x S) = true) :
    G.mask x S ∈ G.choices S (Fintype.card V) earlier := by
  have a := G.expansionDegree h d hx l
  rw [compl_compl] at a
  unfold choices
  dsimp only
  rw [← card_compl]
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_,tie⟩
  · intro y hy
    obtain ⟨j,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨j,(G.vertexGap h hx).2.1 e⟩
  · intro y hy
    obtain ⟨j,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨j,(G.vertexGap h hx).2.2 e⟩
  rw [G.maskCard]
  unfold allowed
  rw [G.placesEq h]
  exact a

def laterOK (S Q : Finset V) (priority : Finset V → ℕ) (T : Finset V) : Bool :=
  let U := T ∩ S
  decide (U.card < Q.card ∨ (U.card = Q.card ∧ priority U ≤ priority Q))

theorem greedy (h : G.regular8) {S : Finset V} (d : G.degenerate 3 Sᶜ)
    (ne : Sᶜ.Nonempty) (priority : Finset V → ℕ) (earlier : Finset V → Bool)
    (prev : ∀ x ∈ Sᶜ, earlier (G.mask x S) = true) :
    ∃ x ∈ Sᶜ, G.mask x S ∈ G.choices S (Fintype.card V) earlier ∧
      G.degenerate 3 (insert x S)ᶜ ∧
      ∀ y ∈ (insert x S)ᶜ,
        (earlier (G.mask y (insert x S) ∩ S) &&
          laterOK S (G.mask x S) priority (G.mask y (insert x S))) = true := by
  obtain ⟨u,i,l⟩ := exists_min_image Sᶜ (G.deg Sᶜ) ne
  let L := Sᶜ.filter fun x => G.deg Sᶜ x = G.deg Sᶜ u
  obtain ⟨x,hx,maximal⟩ := exists_max_image L (fun x => priority (G.mask x S))
    ⟨u,mem_filter.mpr ⟨i,rfl⟩⟩
  obtain ⟨j,e⟩ := mem_filter.mp hx
  have b : ∀ v ∈ Sᶜ, G.deg Sᶜ x ≤ G.deg Sᶜ v := fun v hv => e.trans_le (l v hv)
  refine ⟨x,j,G.choiceCovers h d j b (prev _ j),?_,?_⟩
  · rw [compl_insert]
    exact fun T k => d T (k.trans (erase_subset _ _))
  intro y hy
  rw [compl_insert] at hy
  have k := (mem_erase.mp hy).2
  have a : G.mask y (insert x S) ∩ S = G.mask y S := by
    ext v
    simp only [mask,mem_inter,mem_filter,mem_insert]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨.inr p.1,p.2⟩,p.1⟩⟩
  simp only [laterOK,a,prev y k,Bool.true_and,decide_eq_true_eq,G.maskCard]
  have c := G.splitDeg h S x
  have f := G.splitDeg h S y
  have v := b _ k
  by_cases eq : G.deg S y = G.deg S x
  · exact .inr ⟨eq,maximal y (mem_filter.mpr ⟨k,by omega⟩)⟩
  exact .inl (by omega)
end BL.Graph
