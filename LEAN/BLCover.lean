import BLRows
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem chain_ok {first : Output} {second : ℕ → Output} {xs : List Row} {j : ℕ}
    (pass : chain first second = some (xs,j)) :
    ∃ ys zs i, first = some (ys,i) ∧ second i = some (zs,j) ∧ xs = ys ++ zs := by
  rcases h : first with _|⟨ys,i⟩
  · simp [chain,h] at pass
  rcases u : second i with _|⟨zs,v⟩
  · simp [chain,h,u] at pass
  simp only [chain,h,u,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨eq,rfl⟩ := pass
  exact ⟨ys,zs,i,rfl,u,eq.symm⟩

variable {data : ByteArray} {k : ℤ} {z : Bool} {w d q fuel lo a i j : ℕ} {xs : List Row}

theorem maskCover_ok {need : ℕ} (u : Valid p s k z w d q)
    (hit : need = 0 ∨ 5 ≤ pop s.n (q &&& need)) (f : Fits s.n q lo a)
    (pass : maskCover data p s k z w d need fuel lo a i = some (xs,j)) :
    Row.mk z d q ∈ xs := by
  induction fuel generalizing lo a i xs j with
  | zero => simp [maskCover] at pass
  | succ fuel ih =>
    have ff := u.clip f
    have needed : need = 0 ∨ 5 ≤ pop s.n (clip s.n w d lo a &&& need) :=
      hit.imp_right (fun k => k.trans (sub_count (sub_slice ff.2 need)))
    rw [maskCover,if_pos (And.intro (u.limits f) needed)] at pass
    dsimp only at pass
    split at pass
    · contradiction
    next op idx h =>
      split at pass
      · split at pass
        next eq =>
          rw [← eq] at ff
          cases pass
          simp [u.only ff]
        contradiction
      split at pass
      · split at pass
        · obtain ⟨ys,zs,t,first,second,rfl⟩ := chain_ok pass
          rcases ff.split ((op-1)/4) with l | r
          · exact List.mem_append_left _ (ih l first)
          exact List.mem_append_right _ (ih r second)
        contradiction
      split at pass
      · split at pass
        next e => exact (e.ne (u.lift ff e.le).1).elim
        split at pass
        next e => exact ih (u.lift ff e.le).2 pass
        contradiction
      split at pass
      · split at pass
        next e => exact (e.ne (u.drop ff e.le).1).elim
        split at pass
        next e => exact ih (u.drop ff e.le).2 pass
        contradiction
      contradiction

theorem cover_ok {req : Request} {ds : List (Bool × ℕ)} (a : req.side z = some w)
    (u : Valid p s k z w d q) (joint : req.need = 0 ∨ 5 ≤ pop s.n (q &&& req.need))
    (hit : (z,d) ∈ ds)
    (pass : cover data p s k req ds i = some (xs,j)) : Row.mk z d q ∈ xs := by
  induction ds generalizing i xs j with
  | nil => contradiction
  | cons hd ds ih =>
    obtain ⟨b,e⟩ := hd
    rw [cover] at pass
    rcases List.mem_cons.mp hit with v|v
    · cases v
      rw [a] at pass
      simp only [if_pos u.range.2] at pass
      obtain ⟨ys,zs,t,first,_,rfl⟩ := chain_ok pass
      exact List.mem_append_left _ (maskCover_ok u joint u.start first)
    split at pass
    · exact ih v pass
    split at pass
    · obtain ⟨ys,zs,t,_,second,rfl⟩ := chain_ok pass
      exact List.mem_append_right _ (ih v second)
    exact ih v pass

theorem Live.child (r : Range G p m D e) (h : Live G m D e s) {hint : Hint}
    (pass : children data p s hint i = some (xs,j)) :
    ∃ row ∈ xs, Live G m D e (s.step row) := by
  simp only [children] at pass
  split at pass
  · contradiction
  next req t =>
    obtain ⟨z,w,d,q,a,u,joint,g⟩ := Live.cover r h t
    have mem : (z,d) ∈ lanes := by
      have := u.range.1
      cases z <;> simp [lanes] <;> omega
    exact ⟨_,cover_ok a u joint mem pass,g⟩

end BL.Mask
