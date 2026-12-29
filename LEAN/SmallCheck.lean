import Prefix
import Mathlib.Data.Fintype.Sum
import FrameMatrix
open Finset BanLinial.Reflection
namespace BL.OrderRows
variable {V W : Type} (G : BL.Graph V) (p : W ≃ V)

def pull : BL.Graph W where
  adj i j := G.adj (p i) (p j)
  simple _ _ := G.simple _ _
  sym _ _ := G.sym _ _
  loop _ := G.loop _

theorem pullDeg (S : Finset W) (x : W) :
    G.deg (S.map p.toEmbedding) (p x) = (pull G p).deg S x := by
  simp [Graph.deg,sum_map,pull]

theorem pullBad (bad : ¬G.packing) : ¬(pull G p).packing := by
  have move (S : Finset W) (c : (pull G p).core S) : G.core (S.map p.toEmbedding) := by
    refine ⟨map_nonempty.mpr c.1,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact (pullDeg G p S a).symm ▸ c.2 a ha
  rintro ⟨A,B,a,b,d⟩
  exact bad ⟨_,_,move A a,move B b,(disjoint_map p.toEmbedding).mpr d⟩

theorem pullReg [Fintype W] [Fintype V] (reg : G.regular8) : (pull G p).regular8 := by
  intro x
  have e : univ.map p.toEmbedding = univ := by ext; simp [mem_map_equiv]
  rw [← pullDeg,e,reg]

variable {N t : ℕ}
abbrev Space (N t : ℕ) := Fin N ⊕ Fin t

def seedGraph (t : ℕ) (B : Rows N) : Graph (Space N t) where
  adj
    | .inl i, .inl j => if i ≠ j ∧ j ∈ B i ∧ i ∈ B j then 1 else 0
    | _,_ => 0
  simple := by intro x y; cases x <;> cases y <;> simp; split <;> decide
  sym := by
    intro x y
    cases x <;> cases y <;> simp [ne_comm,and_comm,and_left_comm]
  loop := by intro x;cases x <;> simp

def seed (t : ℕ) (B : Rows N) : Graph.Partial (Space N t) :=
  ⟨seedGraph t B,univ.filter (fun x : Space N t => x.isLeft = true),fun _ => true⟩

variable [DecidableEq V] [Fintype V] {H : Finset V}
theorem sumNames (q : Fin H.card ≃ H) :
    ∃ p : Space H.card (Fintype.card V - H.card) ≃ V,
      (∀ a, p (.inl a) = (q a : V)) ∧ ∀ b, p (.inr b) ∉ H := by
  have c : Fintype.card {v : V // v ∉ H} = Fintype.card V - H.card := by
    rw [Fintype.card_subtype_compl (fun v => v ∈ H), Fintype.card_coe]
  let g := (Fintype.equivFinOfCardEq c).symm
  exact ⟨(Equiv.sumCongr q g).trans (Equiv.sumCompl (fun v => v ∈ H)),fun _ => rfl,
    fun b => (g b).property⟩

theorem seedRealized (reg : G.regular8) (bad : ¬G.packing)
    (out : G.degenerate 3 Hᶜ) (q : Fin H.card ≃ H) :
    ∃ J : Graph (Space H.card (Fintype.card V - H.card)),
      J.realizes (seed (Fintype.card V - H.card) (bits G q)) := by
  obtain ⟨p,l,r⟩ := sumNames q
  refine ⟨pull G p,pullReg G p reg,pullBad G p bad,?_,?_,fun _ _ => rfl⟩
  · intro x hx y hy
    cases x with
    | inr => simp [seed] at hx
    | inl i =>
      cases y with
      | inr => simp [seed] at hy
      | inl j =>
        by_cases ij : i = j
        · subst j; simp [seed,seedGraph,pull,G.loop]
        have := G.simple (q i) (q j)
        simp only [seed,seedGraph,pull,l,bitMem,G.sym (q j) (q i)]
        split <;> omega
  intro T sub nt
  have i : T.map p.toEmbedding ⊆ Hᶜ := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    have := sub hx
    cases x with
    | inl k => simp [seed] at this
    | inr k => exact mem_compl.mpr (r k)
  obtain ⟨a,ha,d⟩ := out _ i (map_nonempty.mpr nt)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  exact ⟨x,hx,by rw [← pullDeg];exact d⟩

def names (N t : ℕ) : List (Space N t) :=
  (List.finRange N).map Sum.inl ++ (List.finRange t).map Sum.inr

structure Plan (N t : ℕ) where
  priority : Finset (Space N t) → ℕ
  advice : Graph.Partial (Space N t) → Graph.Advice (Space N t)
  fuel : ℕ

def checkClass (n N s : ℕ) (plan : Plan N (n-N)) : Bool :=
  (matrices N s).all (fun row =>
    closed (Graph.extendStep (names N (n-N)) plan.priority plan.advice)
      plan.fuel (seed (n-N) row.2))

abbrev Plans := (n N s : ℕ) → Plan N (n-N)

def checkOrder (plan : Plans) (n : ℕ) : Bool :=
  (Graph.classes 16 24 ++ Graph.classes 25 26).all
    (fun c => c.1 != n || checkClass c.1 c.2.1 c.2.2 (plan c.1 c.2.1 c.2.2))

theorem smallSound (reg : G.regular8) (n : 16 ≤ Fintype.card V)
    (u : Fintype.card V ≤ 26) (plan : Plans)
    (verified : checkOrder plan (Fintype.card V) = true) : G.internal := by
  apply (G.equivalence reg).mpr
  by_contra bad
  obtain ⟨H,L,y,s,q,o,_,_,v,_,mat⟩ := reachesMatrix G reg n u bad
  have sub : Hᶜ ⊆ (H.erase y)ᶜ := fun a ha =>
    mem_compl.mpr (fun x => mem_compl.mp ha (mem_erase.mp x).2)
  have out : G.degenerate 3 Hᶜ := fun T i => G.outside bad o.core T (i.trans sub)
  have inst := seedRealized G reg bad out q
  have e := List.all_eq_true.mp verified (Fintype.card V,H.card,s) (List.mem_append.mpr v)
  simp only [bne_self_eq_false,Bool.false_or] at e
  have z := List.all_eq_true.mp e (frameKey G H L y,bits G q) mat
  exact Graph.extensionSound (names H.card (Fintype.card V - H.card)) (by intro a; cases a <;> simp [names]) _ _ _ _ z inst
end BL.OrderRows
