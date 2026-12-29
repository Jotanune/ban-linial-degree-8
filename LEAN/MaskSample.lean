import BLStream
import BLRoots
open BL.Mask
def st (rs : List Row) := rs.foldl State.step (root 1 0)
def p : Limits := ⟨17,2,0⟩
def sB := st [⟨false,3,6⟩,⟨true,3,13⟩,⟨false,2,13⟩,⟨true,3,38⟩]
def sC := sB.step ⟨true,2,54⟩
def sD := st [⟨false,3,7⟩,⟨true,3,14⟩,⟨false,3,22⟩,⟨true,3,22⟩,⟨false,3,41⟩,⟨true,3,49⟩]
def aB := include_str "P10prefixB.bl"
def aC := include_str "P10prefixC.bl"
def aD := include_str "P10prefixD.bl"
#eval (accept p sB aB,accept p sC aC,accept p sD aD)
#eval (accept p sB (aB.dropRight 1),accept p sB (aB++"0"),accept p sB "",accept p sC "b")
#print axioms BL.Mask.accept_sound
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem testC : accept p sC aC = true := by decide +kernel
theorem testD : accept p sD aD = true := by decide +kernel
