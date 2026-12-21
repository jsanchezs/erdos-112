import Graph

namespace Rings

def rotate (m i : Nat) := i/m*m + (i+1)%m

def Rotational (m n k : Nat) :=
  ∃ g, Good n k g ∧ ∀ i j, i < n → j < n → g (rotate m i) (rotate m j) = g i j

def reaches (m n x y : Nat) : Nat → Nat → Nat → Bool
  | 0, i, j => i == x && j == y
  | d+1, i, j => (i == x && j == y) ||
    (decide (i < n) && decide (j < n) && reaches m n x y d (rotate m i) (rotate m j))

theorem reaches_eq {m n x y : Nat} {g : Nat → Nat → Bool}
    (inv : ∀ i j, i < n → j < n → g (rotate m i) (rotate m j) = g i j)
    (d i j : Nat) (ok : reaches m n x y d i j = true) : g i j = g x y := by
  induction d generalizing i j with
  | zero =>
    simp [reaches] at ok
    rw [ok.1,ok.2]
  | succ d ih =>
    simp only [reaches,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    rcases ok with ⟨rfl,rfl⟩ | ⟨⟨hi,hj⟩,next⟩
    · rfl
    · exact (inv i j hi hj).symm.trans (ih _ _ next)

def consistent (m n : Nat) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    let v := idx m i j
    idx m (rotate m i) (rotate m j) == v &&
      reaches m n (v/m/2*m) (v/m%2*m+v%m) m i j

theorem rotation_iff {m n k : Nat} (ok : consistent m n = true) :
    Rotational m n k ↔ ExistsGraph m n k := by
  simp only [consistent,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ok
  constructor
  · rintro ⟨g,h,inv⟩
    let f := fun v : Nat => g (v/m/2*m) (v/m%2*m+v%m)
    have eq (i j) (hi : i < n) (hj : j < n) : edge m f i j = g i j :=
      (reaches_eq inv m i j (ok i hi j hj).2).symm
    refine ⟨f,?_,?_,?_⟩
    · intro i j hi hj
      rw [eq i j hi hj,eq j i hj hi]
      exact h.oriented i j hi hj
    · intro i j l hi hj hl
      rw [eq i j hi hj,eq j l hj hl,eq i l hi hl]
      exact h.triangle i j l hi hj hl
    · intro s sub nd ind
      apply h.small s sub nd
      intro i hi j hj
      rw [← eq i j (sub i hi) (sub j hj)]
      exact ind _ hi _ hj
  · rintro ⟨f,h⟩
    exact ⟨_,h,fun i j hi hj => congrArg f (ok i hi j hj).1⟩

theorem oneRing : (List.range 81).all (fun m => consistent m m) = true := by native_decide
theorem twoRings : (List.range 41).all (fun m => consistent m (2*m)) = true := by native_decide

def Maximum (r k a : Nat) :=
  Rotational a (r*a) k ∧ ∀ m, Rotational m (r*m) k → r*m ≤ r*a

theorem liftMaximum {r k a : Nat} (limits : (r = 1 ∨ r = 2) ∧ k ≤ 9)
    (theorem' : ExistsGraph a (r*a) k ∧ ∀ m, ExistsGraph m (r*m) k → r*m ≤ r*a) :
    Maximum r k a := by
  have bridge (m) (bd : r*m < k*k) : Rotational m (r*m) k ↔ ExistsGraph m (r*m) k := by
    have le := Nat.mul_le_mul limits.2 limits.2
    apply rotation_iff
    rcases limits.1 with h|h
    · rw [h,Nat.one_mul] at bd ⊢
      exact List.all_eq_true.mp oneRing m (List.mem_range.mpr (by omega))
    · rw [h] at bd ⊢
      exact List.all_eq_true.mp twoRings m (List.mem_range.mpr (by omega))
  constructor
  · exact (bridge a (cutoff theorem'.1.choose_spec)).mpr theorem'.1
  · intro m ex
    exact theorem'.2 m ((bridge m (cutoff ex.choose_spec.1)).mp ex)
end Rings
