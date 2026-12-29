import Intervals
import Excess
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rows06 : List (Bool × ℤ × Finset Label) := [(true,2,{0,1,2,3}),(true,3,{1,2}),(true,3,{0,1,2}),(true,3,{0,1,3}),(true,3,{0,2,3}),(true,3,{1,2,3}),(true,3,{0,1,2,3})]
def plan06 : MaskPlan := fun z d =>
  if z then (if d = 2 then (.fork 3 (.sample {1,2,3}) (.fork 2 (.sample {0,1,2}) (.fork 1 (.sample {0,1,2}) (.fork 0 (.sample {0,1,2}) .retain)))) else (.fork 3 (.fork 2 (.sample {1,2,3}) (.fork 1 (.sample {1,2,3}) (.fork 0 .retain .retain))) (.fork 2 (.fork 1 (.sample {0,1,2}) (.fork 0 (.sample {0,1,2}) .retain)) (.fork 1 (.fork 0 (.sample {0,1,2}) .retain) (.fork 0 .retain .retain)))))
  else (if d = 2 then .capacity else .capacity)

theorem masks06 : intervals (child 0 {1,2}) (single true ∅)
    plan06 (listed rows06) = true := by decide +kernel

theorem next06 (a : Projects (child 0 {1,2})) :
    ∃ r ∈ rows06, Projects (takeAt 4 (child 0 {1,2}) (decode r)) :=
  listedStep 4 (.rest true) plan06 rows06 (by decide) (by decide) rfl masks06 a

def rows07 : List (Bool × ℤ × Finset Label) := [(true,2,{0,1,2}),(true,3,{0,1}),(true,3,{0,2}),(true,3,{1,2}),(true,3,{0,1,2}),(true,3,{0,1,3}),(true,3,{0,2,3}),(true,3,{1,2,3})]
def plan07 : MaskPlan := fun z d =>
  if z then (if d = 2 then (.fork 3 (.fork 2 .capacity (.fork 1 .capacity (.fork 0 .capacity .retain))) (.fork 2 (.sample {0,1,2}) (.fork 1 (.sample {0,1,2}) (.fork 0 (.sample {0,1,2}) (.sample {0,1,2,3}))))) else (.fork 3 (.fork 2 (.fork 1 .capacity (.fork 0 .capacity .retain)) (.fork 1 (.fork 0 .capacity .retain) (.fork 0 .retain .retain))) (.fork 2 (.fork 1 (.sample {0,1,2}) (.fork 0 (.sample {0,1,2}) .retain)) (.fork 1 (.fork 0 (.sample {0,1,2}) .retain) (.fork 0 .retain (.sample {0,1,2,3}))))))
  else (if d = 2 then .capacity else .capacity)

theorem masks07 : intervals (child 0 {0,1,2}) (single true ∅)
    plan07 (listed rows07) = true := by decide +kernel

theorem next07 (a : Projects (child 0 {0,1,2})) :
    ∃ r ∈ rows07, Projects (takeAt 4 (child 0 {0,1,2}) (decode r)) :=
  listedStep 4 (.rest true) plan07 rows07 (by decide) (by decide) rfl masks07 a

def rows16 : List (Bool × ℤ × Finset Label) := [(true,3,{1,2}),(true,3,{0,1,2}),(true,3,{0,1,3}),(true,3,{0,2,3}),(true,3,{1,2,3}),(true,3,{0,1,2,3})]
def plan16 : MaskPlan := fun z d =>
  if z then (if d = 2 then (.sample ∅) else (.fork 3 (.fork 2 (.sample {2,3}) (.fork 1 (.sample {1,3}) (.fork 0 .retain .retain))) (.fork 2 (.fork 1 (.sample {1,2}) (.fork 0 (.sample {0,2}) .retain)) (.fork 1 (.fork 0 (.sample {0,1}) .retain) (.fork 0 .retain .retain)))))
  else (if d = 2 then .capacity else .capacity)

theorem masks16 : intervals (child 1 {1,2}) (single true ∅)
    plan16 (listed rows16) = true := by decide +kernel

theorem next16 (a : Projects (child 1 {1,2})) :
    ∃ r ∈ rows16, Projects (takeAt 4 (child 1 {1,2}) (decode r)) :=
  listedStep 4 (.rest true) plan16 rows16 (by decide) (by decide) rfl masks16 a

def rows17 : List (Bool × ℤ × Finset Label) := [(true,3,{0,1}),(true,3,{0,2}),(true,3,{1,2}),(true,3,{0,1,2}),(true,3,{0,1,3}),(true,3,{0,2,3}),(true,3,{1,2,3})]
def plan17 : MaskPlan := fun z d =>
  if z then (if d = 2 then (.sample ∅) else (.fork 3 (.fork 2 (.fork 1 (.sample ∅) (.fork 0 (.sample ∅) .retain)) (.fork 1 (.fork 0 (.sample ∅) .retain) (.fork 0 .retain .retain))) (.fork 2 (.fork 1 (.sample {1,2}) (.fork 0 (.sample {0,2}) .retain)) (.fork 1 (.fork 0 (.sample {0,1}) .retain) (.fork 0 .retain (.sample {0,1,2,3}))))))
  else (if d = 2 then .capacity else .capacity)

theorem masks17 : intervals (child 1 {0,1,2}) (single true ∅)
    plan17 (listed rows17) = true := by decide +kernel

theorem next17 (a : Projects (child 1 {0,1,2})) :
    ∃ r ∈ rows17, Projects (takeAt 4 (child 1 {0,1,2}) (decode r)) :=
  listedStep 4 (.rest true) plan17 rows17 (by decide) (by decide) rfl masks17 a

def fifth (e : ℕ) (Q : Finset Label) (rows : List (Bool × ℤ × Finset Label)) :=
  ∃ r ∈ rows, Projects (takeAt 4 (child e Q) (decode r))

def remainingRows (e : ℕ) :=
  if e = 0 then fifth 0 {1,2} rows06 ∨ fifth 0 {0,1,2} rows07
  else fifth 1 {1,2} rows16 ∨ fifth 1 {0,1,2} rows17

theorem rowsCover {e : ℕ} (p : e ≤ 1) (a : twoCases e) : remainingRows e := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact a.imp next06 next07
  exact a.imp next16 next17

universe u
theorem finiteRows {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)
    (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    17 ≤ n ∧ n ≤ 125 ∧ H.regular8 ∧ ¬H.packing ∧
      ((n ≤ 26 ∧ ∀ plan : OrderRows.Plans, OrderRows.checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ remainingRows (n%2)))) := by
  obtain ⟨l,h,r,b,s|⟨k,c|c⟩⟩ := finiteResidual G reg lb bad
  · exact ⟨l,h,r,b,.inl s⟩
  · exact ⟨l,h,r,b,.inr ⟨k,.inl c⟩⟩
  exact ⟨l,h,r,b,.inr ⟨k,.inr (rowsCover (by omega) c)⟩⟩
end BL.Uniform
