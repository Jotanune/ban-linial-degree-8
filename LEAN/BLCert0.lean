import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream0 := include_str "Certificates/p0.bl"
theorem accepted0 : accept ⟨9,0,0⟩ (root 0 0) stream0 = true := by
  native_decide
end BL.Mask
