import Witness
import Case9_31_2
import Case9_32_2
import Case9_33_2
import Case9_34_2
import Case9_35_2
import Case9_36_2
import Case9_37_2
import Case9_38_2
import Case9_39_2
import Case9_40_2

namespace Rings

theorem maximumTwo9 :
    ExistsGraph 30 60 9 ∧ ∀ m, ExistsGraph m (2*m) 9 → 2*m ≤ 60 := by
  refine ⟨lower9,?_⟩
  intro m ex
  have bound := cutoff (Exists.choose_spec ex)
  by_cases small : m ≤ 30
  · omega
  have cases' : m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (p9_31_2 ex).elim
  · exact (p9_32_2 ex).elim
  · exact (p9_33_2 ex).elim
  · exact (p9_34_2 ex).elim
  · exact (p9_35_2 ex).elim
  · exact (p9_36_2 ex).elim
  · exact (p9_37_2 ex).elim
  · exact (p9_38_2 ex).elim
  · exact (p9_39_2 ex).elim
  · exact (p9_40_2 ex).elim

#print axioms maximumTwo9
end Rings
