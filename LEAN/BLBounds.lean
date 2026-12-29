import BLBits
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem Range.atThree (r : Range G p m D e) (X : Finset V) (size : X.card+3 = m) :
    G.total X + 12 + 2*D ≤ 6*X.card+2 ∧
    (e+1 < D → G.total X + 12 + 2*D ≤ 6*X.card) := by
  obtain ⟨M,mx,mc,df⟩ := r.mid
  have ord := r.ord
  have par := r.parity
  have lb := r.lb
  obtain ⟨U,sz,ma⟩ := G.maximaAt (m-3) (by omega)
  have := G.jumpThree r.reg r.bad ord par (by omega) mx mc df ma (by omega)
  have := ma X (by omega)
  omega

theorem Range.addTwo (r : Range G p m D e) (X : Finset V)
    (lo : X.card+4 ≤ m) (hi : m ≤ X.card+5) :
    ∃ Y : Finset V, Y.card = X.card+1 ∧ G.total X+4 ≤ G.total Y := by
  have ord := r.ord
  have par := r.parity
  have lb := r.lb
  have c := card_add_card_compl X
  have A := G.basicSmall r.reg r.bad X (by omega) (by omega)
  have a := G.balance r.reg X
  have b := G.balance r.reg Xᶜ
  rw [← G.cutSymm] at b
  have v : ∃ v ∈ Xᶜ, G.deg Xᶜ v ≤ 6 := by
    by_contra ng
    push_neg at ng
    have big : 7*Xᶜ.card ≤ G.total Xᶜ := by
      simpa [mul_comm] using sum_le_sum (show ∀ x ∈ Xᶜ, 7 ≤ G.deg Xᶜ x from ng)
    omega
  obtain ⟨x,hx,u⟩ := v
  have := G.splitDeg r.reg X x
  refine ⟨insert x X,card_insert_of_not_mem (mem_compl.mp hx),?_⟩
  rw [G.insertTotal X x (mem_compl.mp hx)]
  omega

theorem Range.plateau (r : Range G p m D e) {X : Finset V} (lo : X.card ≤ m)
    (hi : m ≤ X.card+2) : G.excess D e X ≤ -2*(e : ℤ) := by
  obtain ⟨J,mx,j,flat⟩ := r.flat
  have := card_add_card_compl X
  have := r.ord
  have := G.intervalBound r.reg r.bad mx (X.card-J.card) (T:=X) (by omega) (by omega)
  unfold excess
  omega

theorem Range.midLoss (r : Range G p m D e) {X : Finset V} (lo : X.card ≤ m)
    (size : 3 ≤ X.card) :
    G.excess D e X ≤ 2 * loss e p.extra ((m : ℤ)-X.card) := by
  have c := card_add_card_compl X
  have ord := r.ord
  have par := r.parity
  have de := r.de
  have a := G.basicSmall r.reg r.bad X size (by omega)
  unfold loss
  split
  · have := r.plateau lo (by omega)
    omega
  unfold excess
  split
  · split
    · have := r.atThree X (by omega)
      omega
    split
    · obtain ⟨Y,y,h⟩ := r.addTwo X (by omega) (by omega)
      have := r.atThree Y (by omega)
      omega
    split
    · obtain ⟨Y,y,h⟩ := r.addTwo X (by omega) (by omega)
      obtain ⟨Z,z,hz⟩ := r.addTwo Y (by omega) (by omega)
      have := r.atThree Z (by omega)
      omega
    omega
  omega

theorem Range.capLeft (r : Range G p m D e) {k : ℤ} (bound : k ≤ m)
    (X : Finset V) (size : X.card ≤ m) :
    G.excess D e X ≤ 2 * cap e p.extra k ((X.card : ℤ)-m) := by
  have a : max (-((X.card : ℤ)-m)) ((X.card:ℤ)-m-e) = (m:ℤ)-X.card := by omega
  unfold cap
  rw [a]
  have u := p10FixNonneg (k+((X.card:ℤ)-m))
  by_cases b : 3 ≤ X.card
  · have := r.midLoss size b
    omega
  have := G.p10Tiny (S:=X) (k:=k+((X.card:ℤ)-m)) (by omega) (by omega)
  have := r.de
  have := r.lb
  have := r.parity
  have far : 5 < (m:ℤ)-X.card := by omega
  have w : loss e p.extra ((m:ℤ)-X.card) = p.extra := by
    unfold loss
    split_ifs <;> omega
  rw [w]
  unfold excess
  omega

theorem capSym (E b k t : ℤ) : cap E b k t = cap E b k (E-t) + 2*t-E := by
  have a : max (-(E-t)) (E-t-E) = max (-t) (t-E) := by omega
  unfold cap
  rw [a,show k+(E-t) = k+E-t by omega,show k+E-(E-t)=k+t by omega]
  omega

theorem Range.capBound (r : Range G p m D e) {k : ℤ} (bound : k ≤ m) (S : Finset V) :
    G.excess D e S ≤ 2 * cap e p.extra k ((S.card : ℤ)-m) := by
  by_cases a : S.card ≤ m
  · exact r.capLeft bound S a
  have c := card_add_card_compl S
  have ord := r.ord
  have := r.parity
  have w := r.capLeft bound Sᶜ (by omega)
  rw [capSym,show (e:ℤ)-(S.card-m) = (Sᶜ.card:ℤ)-m by omega]
  have f := G.balance r.reg S
  have g := G.balance r.reg Sᶜ
  rw [← G.cutSymm] at g
  unfold excess at w ⊢
  omega

theorem Range.smallBound (r : Range G p m D e) {k : ℤ} (bound : k ≤ m)
    {S : Finset V} (size : 3 ≤ S.card) :
    (G.total S : ℤ) - 6*S.card + 12 ≤ 2 * p10Small k e S.card := by
  have c := card_add_card_compl S
  have ord := r.ord
  unfold p10Small
  have h := p10FixNonneg (2*k+e-S.card)
  by_cases a : S.card ≤ Sᶜ.card
  · have := G.basicSmall r.reg r.bad S size a
    omega
  have f := G.balance r.reg S
  have g := G.balance r.reg Sᶜ
  rw [← G.cutSymm] at g
  by_cases b : 3 ≤ Sᶜ.card
  · have := G.basicSmall r.reg r.bad Sᶜ b (by rw [compl_compl];omega)
    omega
  have y := G.p10Tiny (S:=Sᶜ) (k:=2*k+e-S.card) (by omega) (by omega)
  omega

end BL.Mask
