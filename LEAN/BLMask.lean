import Parameters
import P10Bridge
open Finset
namespace BL.Mask
open BL.Graph

def ix (n b : ℕ) := (range n).filter fun i => b.testBit i
def marks {V : Type} [DecidableEq V] (v : ℕ → V) (n : ℕ) := (range n).image v
def pick {V : Type} [DecidableEq V] (v : ℕ → V) (n b : ℕ) := (ix n b).image v

variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

structure Range (p : Limits) (m D e : ℕ) : Prop where
  reg : G.regular8
  bad : ¬G.packing
  ord : Fintype.card V = 2*m+e
  parity : e ≤ 1
  lb : 9 ≤ m+e
  lo : p.floor ≤ m
  de : (D : ℤ) ≤ e+p.extra
  price : ∀ X, G.feasible X → 2*(m+6+D+p.rank) ≤ G.cut X
  flat : ∃ J, G.Maximal J ∧ J.card+2 = m ∧ G.total J+12+2*D = 6*J.card
  mid : ∃ M, G.Maximal M ∧ M.card = m ∧ G.total M+12+2*D = 6*M.card

structure Model (s : State) (v : ℕ → V) (L : Bool → Finset V) (m D e : ℕ) : Prop where
  inj : Set.InjOn v ↑(range s.n)
  parts : ∀ z, (L z ∪ marks v s.n)ᶜ = L (!z)
  sep : ∀ z, Disjoint (L z) (marks v s.n)
  eps : s.eps = e
  sizes : ∀ z, s.a z = (m : ℤ) - (L z).card
  deficit : ∀ z, -2*s.f z = G.excess D e (L z)
  contact : ∀ z i, i < s.n → s.c z i = G.deg (L z) (v i)
  edge : ∀ i j, i < s.n → j < s.n → ((s.ad i).testBit j = true ↔ G.adj (v i) (v j) = 1)
  sparse : ∀ z, G.degenerate 3 (L z)

def Live (m D e : ℕ) (s : State) := ∃ v L, Model G s v L m D e

def Refuted (p : Limits) (s : State) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V) {m D e : ℕ},
    Range G p m D e → ¬Live G m D e s

variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ}
@[simp] theorem mem_ix {n b i : ℕ} : i ∈ ix n b ↔ i < n ∧ b.testBit i = true := by
  simp [ix]

omit [Fintype V] in
theorem pick_sub (v : ℕ → V) (n b : ℕ) : pick v n b ⊆ marks v n :=
  image_subset_image (filter_subset _ _)
theorem Model.mem_pick (h : Model G s v L m D e) {i : ℕ} (a : i < s.n) (b : ℕ) :
    v i ∈ pick v s.n b ↔ b.testBit i = true := by
  rw [pick,mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨c,d⟩ := mem_ix.mp hj
    have := h.inj (mem_range.mpr c) (mem_range.mpr a) e
    rwa [← this]
  exact fun q => ⟨i,mem_ix.mpr ⟨a,q⟩,rfl⟩

end BL.Mask
