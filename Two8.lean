import Witness
import Case8_24_2
import Case8_25_2
import Case8_26_2
import Case8_27_2
import Case8_28_2
import Case8_29_2
import Case8_30_2
import Case8_31_2

namespace Rings

theorem maximumTwo8 :
    ExistsGraph 23 46 8 ∧ ∀ m, ExistsGraph m (2*m) 8 → 2*m ≤ 46 := by
  refine ⟨lower8,?_⟩
  intro m ex
  have bound := cutoff (Exists.choose_spec ex)
  by_cases small : m ≤ 23
  · omega
  have cases' : m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (p8_24_2 ex).elim
  · exact (p8_25_2 ex).elim
  · exact (p8_26_2 ex).elim
  · exact (p8_27_2 ex).elim
  · exact (p8_28_2 ex).elim
  · exact (p8_29_2 ex).elim
  · exact (p8_30_2 ex).elim
  · exact (p8_31_2 ex).elim

#print axioms maximumTwo8
end Rings
