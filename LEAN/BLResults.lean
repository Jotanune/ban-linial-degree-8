import BLStream
import BLRoots
import BLCert0
import BLCert1
import BLCert2
import BLCert3
import BLCert4
import BLCert5
import BLCert6
namespace BL.Mask
theorem excluded0 : Refuted ⟨9,0,0⟩ (root 0 0) :=
  accept_sound accepted0
theorem excluded1 : Refuted ⟨8,0,0⟩ (root 1 0) :=
  accept_sound accepted1
theorem excluded2 : Refuted ⟨18,2,0⟩ (root 0 0) :=
  accept_sound accepted2
theorem excluded3 : Refuted ⟨17,2,0⟩ (root 1 0) :=
  accept_sound accepted3
theorem excluded4 : Refuted ⟨39,0,1⟩ (root 0 1) :=
  accept_sound accepted4
theorem excluded5 : Refuted ⟨38,0,1⟩ (root 1 1) :=
  accept_sound accepted5
theorem excluded6 : Refuted ⟨18,-1,1⟩ (root 1 1) :=
  accept_sound accepted6
end BL.Mask
