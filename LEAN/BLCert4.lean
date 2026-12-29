import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream4 := include_str "Certificates/p4.bl"
theorem accepted4 : accept ⟨39,0,1⟩ (root 0 1) stream4 = true := by
  native_decide
end BL.Mask
