import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream5 := include_str "Certificates/p5.bl"
theorem accepted5 : accept ⟨38,0,1⟩ (root 1 1) stream5 = true := by
  native_decide
end BL.Mask
