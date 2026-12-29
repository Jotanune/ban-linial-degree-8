import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream1 := include_str "Certificates/p1.bl"
theorem accepted1 : accept ⟨8,0,0⟩ (root 1 0) stream1 = true := by
  native_decide
end BL.Mask
