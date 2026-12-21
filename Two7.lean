import Witness
import Case7_20_2
import Case7_21_2
import Case7_22_2
import Case7_23_2
import Case7_24_2

namespace Rings

theorem maximumTwo7 :
    ExistsGraph 19 38 7 ∧ ∀ m, ExistsGraph m (2*m) 7 → 2*m ≤ 38 := by
  refine ⟨lower7,?_⟩
  intro m ex
  have bound := cutoff (Exists.choose_spec ex)
  by_cases small : m ≤ 19
  · omega
  have cases' : m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl
  · exact (p7_20_2 ex).elim
  · exact (p7_21_2 ex).elim
  · exact (p7_22_2 ex).elim
  · exact (p7_23_2 ex).elim
  · exact (p7_24_2 ex).elim

#print axioms maximumTwo7
end Rings
