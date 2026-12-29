import BLCover
import P10Projection
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

def Safe (p : Limits) (book : Book) : Prop := ∀ t ∈ book, Refuted p t

def Sound (p : Limits) (s : State) (run : Run) :=
  ∀ {book a : Book} {pos j : ℕ}, Safe p book → run book pos = some (a,j) →
    Refuted p s ∧ Safe p a

variable {data : ByteArray} {book a : Book} {pos j : ℕ}

theorem reuse_sound : Sound p s (reuse data s) := by
  intro book a pos j h pass
  unfold reuse at pass
  split at pass
  · contradiction
  split at pass
  · contradiction
  next t look =>
    split at pass
    · contradiction
    split at pass
    next ok =>
      cases pass
      exact ⟨Refuted.project (h t (Array.mem_of_getElem? look)) ok,h⟩
    contradiction

theorem rows_sound {f : State → Run} (ih : ∀ t, Sound p t (f t))
    {rows : List Row} (h : Safe p book) (pass : visitRows f s rows book pos = some (a,j)) :
    (∀ row ∈ rows, Refuted p (s.step row)) ∧ Safe p a := by
  induction rows generalizing book pos with
  | nil =>
    simp only [visitRows,Option.some.injEq,Prod.mk.injEq] at pass
    exact ⟨by simp,pass.1 ▸ h⟩
  | cons u us rec =>
    rw [visitRows] at pass
    split at pass
    · contradiction
    next t i b =>
      obtain ⟨first,safe⟩ := ih _ h b
      obtain ⟨rest,last⟩ := rec safe pass
      refine ⟨?_,last⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|e
      · exact first
      exact rest _ e

theorem remember_sound {flag : Bool} {out : Result}
    (h : ∀ {b : Book} {k : ℕ}, out = some (b,k) → Refuted p s ∧ Safe p b)
    (pass : remember flag s out = some (a,j)) : Refuted p s ∧ Safe p a := by
  unfold remember at pass
  split at pass
  · contradiction
  next b k v =>
    obtain ⟨closed,safe⟩ := h rfl
    split at pass
    · simp only [Option.some.injEq,Prod.mk.injEq] at pass
      rw [← pass.1]
      refine ⟨closed,?_⟩
      intro t ht
      rcases Array.mem_push.mp ht with i|rfl
      · exact safe t i
      exact closed
    cases pass
    exact ⟨closed,safe⟩

theorem visit_sound (data : ByteArray) (p : Limits) (depth : ℕ) (s : State) :
    Sound p s (visit data p depth s) := by
  induction depth generalizing s with
  | zero =>
    intro book a pos j h pass
    contradiction
  | succ depth ih =>
    intro book a pos j h pass
    rw [visit] at pass
    split at pass
    · contradiction
    split at pass
    · exact reuse_sound h pass
    split at pass
    · contradiction
    split at pass
    · contradiction
    next rows i tok =>
      apply remember_sound _ pass
      intro b k v
      obtain ⟨all,safe⟩ := rows_sound ih h v
      refine ⟨?_,safe⟩
      intro V _ _ G m D e r live
      obtain ⟨u,i,child⟩ := Live.child r live tok
      exact all u i G r child

theorem accept_sound {str : String} (ok : accept p s str = true) : Refuted p s := by
  unfold accept at ok
  dsimp only at ok
  split at ok
  · contradiction
  next a j pass =>
    exact (visit_sound str.toUTF8 p 24 s (by intro t h; simp at h) pass).1

end BL.Mask
