import Witness
import Case9_61_1
import Case9_62_1
import Case9_63_1
import Case9_64_1
import Case9_65_1
import Case9_66_1
import Case9_67_1
import Case9_68_1
import Case9_69_1
import Case9_70_1
import Case9_71_1
import Case9_72_1
import Case9_73_1
import Case9_74_1
import Case9_75_1
import Case9_76_1
import Case9_77_1
import Case9_78_1
import Case9_79_1
import Case9_80_1

namespace Rings

theorem maximumCyclic :
    ExistsGraph 60 60 9 ∧ ∀ m, ExistsGraph m m 9 → m ≤ 60 := by
  refine ⟨lowerCyclic,?_⟩
  intro m ex
  have bound := cutoff (Exists.choose_spec ex)
  by_cases small : m ≤ 60
  · omega
  have cases' : m = 61 ∨ m = 62 ∨ m = 63 ∨ m = 64 ∨ m = 65 ∨ m = 66 ∨ m = 67 ∨ m = 68 ∨ m = 69 ∨ m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 ∨ m = 74 ∨ m = 75 ∨ m = 76 ∨ m = 77 ∨ m = 78 ∨ m = 79 ∨ m = 80 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (p9_61_1 ex).elim
  · exact (p9_62_1 ex).elim
  · exact (p9_63_1 ex).elim
  · exact (p9_64_1 ex).elim
  · exact (p9_65_1 ex).elim
  · exact (p9_66_1 ex).elim
  · exact (p9_67_1 ex).elim
  · exact (p9_68_1 ex).elim
  · exact (p9_69_1 ex).elim
  · exact (p9_70_1 ex).elim
  · exact (p9_71_1 ex).elim
  · exact (p9_72_1 ex).elim
  · exact (p9_73_1 ex).elim
  · exact (p9_74_1 ex).elim
  · exact (p9_75_1 ex).elim
  · exact (p9_76_1 ex).elim
  · exact (p9_77_1 ex).elim
  · exact (p9_78_1 ex).elim
  · exact (p9_79_1 ex).elim
  · exact (p9_80_1 ex).elim

#print axioms maximumCyclic
end Rings
