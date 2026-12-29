import BLSeparate

namespace BL
universe u

/-- Every finite simple 8-regular graph of order at least 16 has
two nonempty complementary classes of internal minimum degree four. -/
theorem banLinial : BL.Target.{u} :=
  Mask.twoRemaining Mask.excluded0 Mask.excluded1

end BL
