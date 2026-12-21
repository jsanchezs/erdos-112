import Graph

namespace Rings

structure Move where
  target : Nat
  source : Nat
  perm : Nat → Nat

def cross (m n : Nat) : List Move :=
  (List.range (n-m)).flatMap fun j =>
    [⟨idx m 0 m, idx m 0 (m+j), fun i => if i < m then i else m+(i+j)%m⟩,
     ⟨idx m 0 m, idx m (m+j) 0, fun i => if i < m then m+(i+j)%m else i%m⟩]

def units (m : Nat) : List Move :=
  ((List.range m).filter fun j => Nat.gcd j m == 1).map fun j =>
    ⟨idx m 0 1, idx m 0 j, fun i => i/m*m+(i*j)%m⟩

def induced (m : Nat) (p : Nat → Nat) (v : Nat) :=
  idx m (p (v/m/2*m)) (p (v/m%2*m+v%m))

def valid (m n : Nat) (a : Move) :=
  let vs := List.range n
  let p := a.perm
  let q := induced m p
  q a.target == a.source &&
    vs.all fun i => decide (p i < n) && vs.all fun j =>
      (i == j || p i != p j) && (idx m (p i) (p j) == q (idx m i j))

def symmetry (m n : Nat) :=
  ((cross m n).all fun a => valid m n a && a.target == idx m 0 m) &&
  ((units m).all fun a => valid m n a && a.target == idx m 0 1 &&
    induced m a.perm (idx m 0 m) == idx m 0 m &&
    (cross m n).all fun b => (cross m n).any fun c =>
      induced m a.perm b.source == c.source)

theorem relabel {m n k f} (h : Good n k (edge m f)) (a : Move) (ok : valid m n a = true) :
    Good n k (edge m (f ∘ induced m a.perm)) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  have bd := fun i hi => (ok.2 i hi).1
  have eq (i j) (hi : i < n) (hj : j < n) :
      edge m (f ∘ induced m a.perm) i j = edge m f (a.perm i) (a.perm j) :=
    congrArg f (ok.2 i hi |>.2 j hj).2.symm
  constructor
  · intro i j hi hj
    rw [eq i j hi hj, eq j i hj hi]
    exact h.oriented _ _ (bd i hi) (bd j hj)
  · intro i j l hi hj hl
    rw [eq i j hi hj, eq j l hj hl, eq i l hi hl]
    exact h.triangle _ _ _ (bd i hi) (bd j hj) (bd l hl)
  · intro s sub nd ind
    rw [← List.length_map (f := a.perm)]
    apply h.small
    · simp only [List.mem_map]
      rintro _ ⟨i,hi,rfl⟩
      exact bd _ (sub i hi)
    · apply List.pairwise_map.mpr
      rw [List.pairwise_iff_getElem]
      intro i j hi hj lt
      have ne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd) i j hi hj lt
      exact ((ok.2 _ (sub _ (List.getElem_mem hi))).2 _ (sub _ (List.getElem_mem hj))).1.resolve_left ne
    · simp only [List.mem_map]
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      rw [← eq _ _ (sub i hi) (sub j hj)]
      exact ind _ hi _ hj

def respects (f : Assignment) (a : Move) := f a.source = true → f a.target = true

theorem normalize {m n k} (sym : symmetry m n = true) (ex : ExistsGraph m n k) :
    ∃ f, Good n k (edge m f) ∧ ∀ a ∈ cross m n ++ units m, respects f a := by
  simp only [symmetry,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at sym
  have first : ∃ f, Good n k (edge m f) ∧ ∀ a ∈ cross m n, respects f a := by
    obtain ⟨f,h⟩ := ex
    by_cases ok : ∀ a ∈ cross m n, respects f a
    · exact ⟨f,h,ok⟩
    simp only [respects,Classical.not_forall] at ok
    obtain ⟨a,ha,yes,_⟩ := ok
    obtain ⟨v,t⟩ := sym.1 a ha
    refine ⟨_,relabel h a v,fun b hb _ => ?_⟩
    have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp v).1
    simp only [Function.comp_apply,(sym.1 b hb).2,← t,e,yes]
  obtain ⟨f,h,hc⟩ := first
  by_cases ok : ∀ a ∈ units m, respects f a
  · exact ⟨f,h,fun a ha => (List.mem_append.mp ha).elim (hc a) (ok a)⟩
  simp only [respects,Classical.not_forall] at ok
  obtain ⟨a,ha,yes,_⟩ := ok
  obtain ⟨⟨⟨v,t⟩,fix⟩,maps⟩ := sym.2 a ha
  refine ⟨_,relabel h a v,fun b hb e => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨c,cc,ec⟩ := maps b hb
    simp only [Function.comp_apply,ec] at e
    rw [Function.comp_apply,(sym.1 b hb).2,fix,← (sym.1 c cc).2]
    exact hc c cc e
  · have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp v).1
    simp only [Function.comp_apply,(sym.2 b hb).1.1.2,← t,eq,yes]
end Rings
