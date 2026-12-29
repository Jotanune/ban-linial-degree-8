import BLMachine
namespace BL.Mask
set_option maxHeartbeats 6000000
def stream3 := include_str "Certificates/p3.bl"
theorem accepted3 : accept ⟨17,2,0⟩ (root 1 0) stream3 = true := by
  native_decide
end BL.Mask
