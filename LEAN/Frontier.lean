import Transport16
import Grid
open Finset BL.OrderRows
namespace BL
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : Graph V)

def numbered (p : Fin (Fintype.card V) ≃ V) : Graph (Fin (Fintype.card V)) where
  adj i j := G.adj (p i) (p j)
  simple _ _ := G.simple _ _
  sym _ _ := G.sym _ _
  loop _ := G.loop _

omit [DecidableEq V] in
theorem numberedReg (r : G.regular8) (p : Fin (Fintype.card V) ≃ V) :
    (numbered G p).regular8 := by
  intro i
  have e : univ.map p.toEmbedding = univ := by ext; simp [mem_map_equiv]
  have z := r (p i)
  rw [← e, Graph.deg, sum_map] at z
  exact z

omit [DecidableEq V] in
theorem numberedBack (p : Fin (Fintype.card V) ≃ V) (w : (numbered G p).packing) : G.packing := by
  have f (S : Finset (Fin (Fintype.card V))) (a : (numbered G p).core S) :
      G.core (S.map p.toEmbedding) := by
    refine ⟨map_nonempty.mpr a.1,?_⟩
    intro x h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    rw [Graph.deg,sum_map]
    exact a.2 v hv
  obtain ⟨S,T,a,b,d⟩ := w
  exact ⟨_,_,f S a,f T b,(disjoint_map p.toEmbedding).mpr d⟩

theorem internal16 (reg : G.regular8) (n : Fintype.card V = 16) : G.internal := by
  let p := (Fintype.equivFin V).symm
  have r := numberedReg G reg p
  have v := Eleven.order16 (numbered G p) r (by simpa using n)
  exact (G.equivalence reg).mpr (numberedBack G p (((numbered G p).equivalence r).mp v))

def ParamGap {n : ℕ} (H : Graph (Fin n)) :=
  ∃ (M S : Finset (Fin n)) (D : ℕ), H.Maximal M ∧ M.card = n/2 ∧
    H.total M + 12 + 2*D = 6*M.card ∧ H.Fewest S ∧
    (n%2 < D ∨ 2*(n/2+6+D) < H.cut S)

def TriangleLive (n : ℕ) :=
  ∃ x u y : Fin n, x ≠ u ∧ x ≠ y ∧ u ≠ y ∧
    Graph.Possible (Graph.rootTable x u y (n%2))

theorem remaining (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬ G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    H.regular8 ∧ ¬H.packing ∧
      ((17 ≤ n ∧ n ≤ 26 ∧ ∀ plan : Plans, checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ TriangleLive n))) := by
  let n := Fintype.card V
  let p := (Fintype.equivFin V).symm
  let H := numbered G p
  have r := numberedReg G reg p
  have b : ¬H.packing := fun h => bad ((G.equivalence reg).mpr (numberedBack G p h))
  have card : Fintype.card (Fin n) = n := Fintype.card_fin n
  have k : n ≠ 16 := fun e => bad (internal16 G reg e)
  change 16 ≤ n at lb
  refine ⟨r,b,?_⟩
  by_cases sm : n ≤ 26
  · left
    refine ⟨by omega,sm,?_⟩
    intro plan
    cases a : checkOrder plan n with
    | false => rfl
    | true =>
      exfalso
      apply b
      apply (H.equivalence r).mp
      apply smallSound H r (by rw [card];omega) (by rwa [card]) plan
      rwa [card]
  right
  exact ⟨by omega,H.residualLarge (m:=n/2) (e:=n%2) r b
    (by rw [card];omega) (by omega) (by rw [card];omega)⟩
end BL
