import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream6 := include_str "Certificates/p6.bl"
theorem accepted6 : accept ⟨18,-1,1⟩ (root 1 1) stream6 = true := by
  native_decide
end BL.Mask
