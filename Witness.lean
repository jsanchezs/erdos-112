import Graph

namespace Rings

def search (g : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, pool => pool.any fun i =>
    search g k (pool.filter fun j => decide (i < j) && !g i j && !g j i)

theorem complete {g : Nat → Nat → Bool} {s pool : List Nat} (sub : s ⊆ pool)
    (ord : s.Pairwise (· < ·)) (ind : ∀ i ∈ s, ∀ j ∈ s, g i j = false)
    (k : Nat) (len : k ≤ s.length) : search g k pool = true := by
  induction k generalizing s pool with
  | zero => rfl
  | succ k ih =>
    cases s with
    | nil => simp at len
    | cons x xs =>
      rw [search,List.any_eq_true]
      refine ⟨x,sub (by simp),ih (s:=xs) ?_ ord.tail ?_ (by simpa using len)⟩
      · intro i hi
        have h := List.mem_cons_of_mem x hi
        simp [sub h,(List.pairwise_cons.mp ord).1 i hi,
          ind x (by simp) i h,ind i h x (by simp)]
      · exact fun i hi j hj => ind i (by simp [hi]) j (by simp [hj])

def test (n k : Nat) (g : Nat → Nat → Bool) :=
  let vs := List.range n
  (vs.all fun i => vs.all fun j => !g i j ||
    (!g j i && vs.all fun l => !g j l || !g i l)) && !search g k vs

theorem witness (m n k : Nat) (f : Assignment) (ok : test n k (edge m f) = true) :
    ExistsGraph m n k := by
  simp only [test,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true'] at ok
  refine ⟨f,?_,?_,?_⟩
  · intro i j hi hj e
    have := ok.1 i hi j hj
    grind
  · intro i j l hi hj hl e d
    have := ok.1 i hi j hj
    grind
  · intro s sub nd ind
    let le := fun i j : Nat => decide (i ≤ j)
    let zs := s.mergeSort le
    have perm : zs.Perm s := List.mergeSort_perm _ _
    have ord : zs.Pairwise (fun i j => le i j = true) :=
      List.sorted_mergeSort (le:=le) (by simp [le]; omega) (by simp [le]; omega) s
    have strict : zs.Pairwise (· < ·) := by
      apply (ord.and (List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr nd))).imp
      simp [le]; omega
    apply Nat.lt_of_not_ge
    intro len
    have hit := complete (pool:=List.range n)
      (fun {_} hi => List.mem_range.mpr (sub _ (perm.mem_iff.mp hi))) strict
      (fun i hi j hj => ind i (perm.mem_iff.mp hi) j (perm.mem_iff.mp hj)) k
      (by rw [perm.length_eq]; exact len)
    exact Bool.false_ne_true (ok.2.symm.trans hit)

def steps (m : Nat) (a b c d : List Nat) (v : Nat) : Bool :=
  match v/m with
  | 0 => a.contains (v%m)
  | 1 => c.contains (v%m)
  | 2 => d.contains ((m-v%m)%m)
  | _ => b.contains (v%m)

theorem lower7 : ExistsGraph 19 38 7 := by
  apply witness _ _ _ (steps 19 [1,4,6,9] [5,6,8,9] [0,3] [9,12])
  native_decide

theorem lower8 : ExistsGraph 23 46 8 := by
  apply witness _ _ _ (steps 23 [1,4,7,9] [4,6,7,9] [0,2,5] [6,9,11])
  native_decide

theorem lower9 : ExistsGraph 30 60 9 := by
  apply witness _ _ _ (steps 30 [6,7,9,17] [6,7,9,17] [0,8,10,11] [14,15,17,25])
  native_decide

theorem lowerCyclic : ExistsGraph 60 60 9 := by
  apply witness _ _ _ (fun i => [5,12,14,18,21,25,27,34].contains i)
  native_decide
end Rings
