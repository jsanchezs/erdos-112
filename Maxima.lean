import Rotation
import Two7
import Two8
import Two9
import Cyclic

namespace Rings

theorem bicirculant7 : Maximum 2 7 19 := liftMaximum (by decide) maximumTwo7
theorem bicirculant8 : Maximum 2 8 23 := liftMaximum (by decide) maximumTwo8
theorem bicirculant9 : Maximum 2 9 30 := liftMaximum (by decide) maximumTwo9

theorem circulant9 : Maximum 1 9 60 := by
  apply liftMaximum (by decide)
  simpa only [Nat.one_mul] using maximumCyclic

#print axioms bicirculant7
#print axioms bicirculant8
#print axioms bicirculant9
#print axioms circulant9
end Rings
