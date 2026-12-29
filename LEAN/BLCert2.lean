import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream2 := include_str "Certificates/p2.bl"
theorem accepted2 : accept ⟨18,2,0⟩ (root 0 0) stream2 = true := by
  native_decide
end BL.Mask
