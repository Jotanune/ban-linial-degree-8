import BLResults
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem large_root (e : ℕ) (parity : e ≤ 1) :
    Refuted ⟨18-(e:ℤ),2,0⟩ (root e 0) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact excluded2
  exact excluded3
theorem shift_root (e : ℕ) (parity : e ≤ 1) :
    Refuted ⟨39-(e:ℤ),0,1⟩ (root e 1) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact excluded4
  exact excluded5

/-- Elimination of the old parameter gap for *each* middle maximum and least optimum. -/
theorem normalParameters (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1)
    (lb : 17 ≤ Fintype.card V) (ub : Fintype.card V ≤ 105)
    {M S : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S) :
    D ≤ e ∧ G.cut S = 2*(m+6+D) := by
  obtain ⟨q,a,b⟩ := G.firstLow reg bad ord parity lb ub mx mc df o
  have B := G.nextLow reg bad ord parity lb mx mc df o
  have flat := G.flatTwo reg bad ord parity (by omega) mx mc df
  have useRoot (p : Limits) (k : ℕ) (size : Sᶜ.card = m+k)
      (lo : p.floor ≤ m) (de : (D : ℤ) ≤ e+p.extra)
      (rk : p.rank = k) (r : Refuted p (root e k)) : False := by
    have price (X : Finset V) (f : G.feasible X) :
        2*(m+6+D+p.rank) ≤ G.cut X := by
      have := G.scoreCut reg S
      have := G.scoreCut reg X
      have := o.best X f
      omega
    exact r G ⟨reg,bad,ord,parity,by omega,lo,de,price,flat,⟨M,mx,mc,df⟩⟩
      (least_root reg bad ord parity lb o size (by omega))
  by_cases shift : Sᶜ.card = m+1
  · by_cases high : 39 ≤ m+e
    · exfalso;exact useRoot _ 1 shift (by dsimp;omega) (by dsimp;omega) rfl (shift_root e parity)
    have one : e = 1 := by omega
    subst e
    exfalso;exact useRoot _ 1 shift (by dsimp;omega) (by dsimp;omega) rfl excluded6
  by_cases small : D ≤ e
  · exact ⟨small,by omega⟩
  obtain ⟨X,size,ma⟩ := G.maximaAt (m-3) (by omega)
  have := card_add_card_compl X
  have j := G.jumpThree reg bad ord parity lb mx mc df ma (by omega)
  exfalso;exact useRoot _ 0 (by omega) (by dsimp;omega) (by dsimp;omega) rfl (large_root e parity)

theorem noParamGap {n : ℕ} (H : BL.Graph (Fin n)) (reg : H.regular8)
    (bad : ¬H.packing) (lo : 17 ≤ n) (hi : n ≤ 105) : ¬BL.ParamGap H := by
  rintro ⟨M,S,D,mx,mc,df,o,a⟩
  have t := normalParameters (m:=n/2) (e:=n%2) reg bad
    (by rw [Fintype.card_fin];omega) (by omega)
    (by simpa using lo) (by simpa using hi) mx mc df o.toLeastCore
  omega

universe u

theorem twoRemaining (even : Refuted ⟨9,0,0⟩ (root 0 0))
    (odd : Refuted ⟨8,0,0⟩ (root 1 0)) : BL.Target.{u} := by
  refine toTarget ⟨?_,large_root,shift_root,excluded6⟩
  intro e h
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · exact even
  exact odd

end BL.Mask
