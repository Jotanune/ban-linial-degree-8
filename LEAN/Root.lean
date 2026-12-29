import Transfer
import Mathlib.Data.Nat.Choose.Basic
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def rootTable (x u y : V) (e : ℕ) : Tables V where
  xs := [x,u,y]
  ε := e
  a := fun z => if z then 2-(e : ℤ) else 1
  f := fun z => if z then 1 else e
  contact := fun _ _ => 3
  edges := fun W => (W.card.choose 2 : ℤ)
  ex := fun z W => (W.card.choose 2 : ℤ) - if z then (1 : ℤ) else e

omit [DecidableEq V] [Fintype V] in
theorem rootNormal (x u y : V) {e : ℕ} (p : e ≤ 1) :
    Normalized (rootTable x u y e) := by
  refine ⟨by simp [rootTable],?_,?_,?_⟩
  · intro z
    cases z <;> simp [rootTable]; omega
  · intro z
    cases z <;> simp [rootTable]; omega
  intro z
  simp [rootTable]

omit [Fintype V] in
theorem triCount {x u y : V} {A B : Finset V} (t : G.Triangle x u y A B)
    {W : Finset V} (i : W ⊆ {x,u,y}) :
    2*(W.card.choose 2 : ℤ) = G.total W := by
  have pair : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.adj a b = 1 := by
    intro a ha b hb ab
    have q := i ha
    have r := i hb
    simp only [mem_insert,mem_singleton] at q r
    have h₁ := (G.sym u x).trans t.xuEdge
    have h₂ := (G.sym y x).trans t.xyEdge
    have h₃ := (G.sym y u).trans t.uyEdge
    have h₄ := t.xuEdge
    have h₅ := t.xyEdge
    have h₆ := t.uyEdge
    rcases q with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;> first | contradiction | assumption
  have eq : G.total W = W.card*(W.card-1) := by
    have l : ∀ a ∈ W, G.deg W a = W.card-1 := by
      intro a ha
      have q := sum_erase_add W (G.adj a) ha
      rw [G.loop,add_zero] at q
      unfold deg
      rw [← q]
      calc
        _ = ∑ _v ∈ W.erase a, (1 : ℕ) := by
            exact sum_congr rfl fun v hv =>
              pair a ha v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
        _ = _ := by simp [card_erase_of_mem ha]
    unfold total
    rw [sum_congr rfl l]
    simp
  rw [eq]
  have k := card_le_card i
  have d : ({x,u,y} : Finset V).card ≤ 3 := by
    have := card_insert_le x ({u,y} : Finset V)
    have b := card_insert_le u ({y} : Finset V)
    rw [card_singleton] at b
    omega
  have f : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 ∨ W.card = 3 := by omega
  rcases f with f|f|f|f <;> rw [f] <;> decide

omit [Fintype V] in
theorem triEx {x u y : V} {A B : Finset V} (t : G.Triangle x u y A B)
    {W : Finset V} (i : W ⊆ {x,u,y})
    {L : Finset V} (s : Disjoint L ({x,u,y} : Finset V))
    (c : ∀ v ∈ ({x,u,y} : Finset V), G.deg L v = 3) (D e : ℕ) :
    G.excess D e (L ∪ W) = G.excess D e L + 2*(W.card.choose 2 : ℤ) := by
  have d := Disjoint.mono_right i s
  have k := G.triCount t i
  have h : (∑ v ∈ W, G.deg L v) = W.card*3 := by
    rw [sum_congr rfl (show ∀ v ∈ W, G.deg L v = 3 from fun v hv => c v (i hv))]
    simp
  unfold excess
  rw [card_union_of_disjoint d,G.unionTotal d,h]
  omega

def wings (A B : Finset V) (z : Bool) := if z then B else A

theorem triEncoding {x u y : V} {A B : Finset V} (t : G.Triangle x u y A B)
    {m D e : ℕ} (a : A.card + 1 = m) (b : B.card + 2 = m+e)
    (fa : G.excess D e A = -(2*(e : ℤ))) (fb : G.excess D e B = -2) :
    G.Encodes (rootTable x u y e) (wings A B) m D e := by
  have eq : (rootTable x u y e).xs.toFinset = ({x,u,y} : Finset V) := by simp [rootTable]
  have sep : ∀ z, Disjoint (wings A B z) ({x,u,y} : Finset V) := by
    intro z
    apply disjoint_left.mpr
    intro v hv h
    simp only [mem_insert,mem_singleton] at h
    cases z
    · obtain ⟨_,i,j,k⟩ := (t.parts v).mp hv
      rcases h with l|l|l <;> contradiction
    have d := t.outside
    change v ∈ B at hv
    rcases h with rfl|rfl|rfl <;> simp_all
  refine ⟨?_,fun z => by rw [eq]; exact sep z,rfl,?_,?_,?_,?_⟩
  · intro z
    rw [eq]
    ext v
    have d := t.outside
    cases z <;> simp only [wings, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, mem_compl,mem_union,mem_insert,mem_singleton,t.parts]
    · by_cases s : v = x <;> by_cases q : v = u <;> by_cases p : v = y <;> simp_all
    simp [and_assoc]
  · intro z
    cases z <;> simp [rootTable,wings] <;> omega
  · intro z v h
    rw [eq] at h
    cases z
    · exact congrArg Nat.cast (t.contacts v h).1.symm
    exact congrArg Nat.cast (t.contacts v h).2.symm
  · intro W i
    rw [eq] at i
    exact G.triCount t i
  intro z W i
  rw [eq] at i
  cases z
  · have := G.triEx t i (sep false) (fun v h => (t.contacts v h).1) D e
    simp [rootTable,wings] at this ⊢
    omega
  have := G.triEx t i (sep true) (fun v h => (t.contacts v h).2) D e
  simp [rootTable,wings] at this ⊢
  omega

theorem rootFromCut {m D e : ℕ} (r : G.RangeData m D e)
    {S : Finset V} (o : G.LeastCore S) (k : S.card = m+e) (q : G.cut S = 2*(m+6+D)) :
    ∃ x u y A B, G.Triangle x u y A B ∧ Normalized (rootTable x u y e) ∧
      G.Encodes (rootTable x u y e) (wings A B) m D e := by
  have n : 16 ≤ Fintype.card V := by
    have := r.ord
    have := r.lb
    have := r.parity
    omega
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot r.reg n r.bad o
  have xy := t.xyEdge
  have uy := t.uyEdge
  have ux := t.xu.symm
  have f := t.contacts x (by simp)
  have g := t.contacts u (by simp)
  have ax := G.splitDeg r.reg S x
  have au := G.splitDeg r.reg S u
  have bx := sum_erase_add Sᶜ (G.adj x) hy
  have bu := sum_erase_add Sᶜ (G.adj u) hy
  have c := sum_erase_add S (G.adj u) hx
  rw [G.sym u x,t.xuEdge] at c
  have ex := G.eraseTotal S x hx
  have eu := G.eraseTotal _ u (mem_erase.mpr ⟨ux,hu⟩)
  have ey := G.eraseTotal _ y hy
  have s := card_add_card_compl S
  have b := G.balance r.reg Sᶜ
  rw [← G.cutSymm] at b
  have a := G.balance r.reg S
  have ca := card_erase_of_mem hy
  have cb := card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩)
  have cs := card_erase_of_mem hx
  have ord := r.ord
  have lb := r.lb
  have par := r.parity
  refine ⟨x,u,y,_,_,t,rootNormal x u y r.parity,G.triEncoding t (by omega) (by omega) ?_ ?_⟩
  · unfold excess
    omega
  unfold deg at f g ax au ex eu
  unfold excess
  omega
end BL.Graph
