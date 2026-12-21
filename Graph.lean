import Std

namespace Rings

def idx (m i j : Nat) := (i/m*2+j/m)*m + (j+m-i%m)%m
abbrev Assignment := Nat → Bool
def edge (m : Nat) (f : Assignment) (i j : Nat) := f (idx m i j)

def Small (n k : Nat) (g : Nat → Nat → Bool) :=
  ∀ s : List Nat, (∀ i ∈ s, i < n) → s.Nodup →
    (∀ i ∈ s, ∀ j ∈ s, g i j = false) → s.length < k

structure Good (n k : Nat) (g : Nat → Nat → Bool) : Prop where
  oriented : ∀ i j, i < n → j < n → g i j = true → g j i = false
  triangle : ∀ i j l, i < n → j < n → l < n →
    g i j = true → g j l = true → g i l = false
  small : Small n k g

def ExistsGraph (m n k : Nat) := ∃ f, Good n k (edge m f)

private theorem splitLength (p : Nat → Bool) (s : List Nat) :
    (s.filter p).length + (s.filter (!p ·)).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : p a <;> simp [h] <;> omega

theorem cutoff {n k : Nat} {g} (h : Good n k g) : n < k*k := by
  suffices ∀ t, ∀ s : List Nat, (∀ i ∈ s, i < n) → s.Nodup →
      (∀ l : List Nat, l ⊆ s → l.Nodup →
        (∀ i ∈ l, ∀ j ∈ l, g i j = false) → l.length < t) → s.length < t*t by
    simpa using this k (List.range n) (by simp) List.nodup_range
      (fun l sl => h.small l (fun i hi => List.mem_range.mp (sl hi)))
  intro t
  induction t with
  | zero =>
    intro s _ _ hs
    have := hs [] (by simp) (by simp) (by simp)
    omega
  | succ t ih =>
    intro s sub nd hs
    cases s with
    | nil => simp [Nat.succ_mul]; omega
    | cons x xs =>
      obtain ⟨hx, sub'⟩ := List.forall_mem_cons.mp sub
      obtain ⟨nx, nd'⟩ := List.nodup_cons.mp nd
      let p := g x
      let q := fun y => g y x
      let ys := xs.filter (!p ·)
      let zs := ys.filter (!q ·)
      have a := splitLength p xs
      have b := splitLength q ys
      have u : (xs.filter p).length < t+1 := by
        apply hs _ (fun {_} hi => List.mem_cons_of_mem _ (List.mem_filter.mp hi).1)
          (nd'.sublist (List.filter_sublist ..))
        simp only [List.mem_filter, p]
        rintro i ⟨hi,ei⟩ j ⟨hj,ej⟩
        exact Bool.eq_false_iff.mpr fun e =>
          Bool.false_ne_true ((h.triangle x i j hx (sub' i hi) (sub' j hj) ei e).symm.trans ej)
      have ny : ys.Nodup := nd'.sublist (List.filter_sublist ..)
      have sy : ∀ i ∈ ys, i < n := fun i hi => sub' i (List.mem_filter.mp hi).1
      have v : (ys.filter q).length < t+1 := by
        apply hs _ (fun {_} hi => List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_filter.mp hi).1).1)
          (ny.sublist (List.filter_sublist ..))
        simp only [List.mem_filter, q]
        rintro i ⟨hi,ei⟩ j ⟨hj,ej⟩
        exact Bool.eq_false_iff.mpr fun e =>
          Bool.false_ne_true ((h.triangle i j x (sub' i hi.1) (sub' j hj.1) hx e ej).symm.trans ei)
      have w : zs.length < t*t := by
        apply ih zs (fun i hi => sy i (List.mem_filter.mp hi).1)
          (ny.sublist (List.filter_sublist ..))
        intro l sl nl il
        have facts (i) (hi : i ∈ l) : i ∈ xs ∧ g x i = false ∧ g i x = false := by
          have := sl hi
          simp [zs,ys,p,q] at this
          exact ⟨this.1,this.2.2,this.2.1⟩
        have loop : g x x = false := by
          cases e : g x x
          · rfl
          · exact e.symm.trans (h.oriented x x hx hx e)
        have bound : (x::l).length < t+1 := by
          apply hs
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hi
            · simp
            · exact List.mem_cons_of_mem _ (facts i hi).1
          · exact List.nodup_cons.mpr ⟨fun hi => nx (facts x hi).1,nl⟩
          · simp only [List.mem_cons]
            rintro i (rfl|hi) j (rfl|hj)
            · exact loop
            · exact (facts j hj).2.1
            · exact (facts i hi).2.2
            · exact il i hi j hj
        simp at bound
        exact bound
      rw [List.length_cons, Nat.succ_mul, Nat.mul_succ]
      change (xs.filter p).length + ys.length = _ at a
      change _ + zs.length = _ at b
      omega
end Rings
