import Normalize
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace Rings
open Std.Sat Std.Tactic.BVDecide

def insertNew (xs : List Nat) (i : Nat) := if i ∈ xs then xs else i :: xs

theorem memFold (x : Nat) (xs acc : List Nat) :
    x ∈ xs.foldl insertNew acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    unfold insertNew
    split <;> simp only [List.mem_cons] <;> grind

def pairs (m : Nat) (s : List Nat) :=
  s.flatMap fun i => (s.filter (· != i)).map fun j => idx m i j

def hit (m : Nat) (s : List Nat) : CNF.Clause Nat :=
  ((pairs m s).foldl insertNew []).reverse.map fun i => (i,true)

def localRules (m n : Nat) : CNF Nat :=
  ([0,m].filter (· < n)).flatMap fun i =>
    (List.range n).flatMap fun j =>
      [(idx m i j,false),(idx m j i,false)] ::
        (List.range n).map fun l => [(idx m i j,false),(idx m j l,false),(idx m i l,false)]

def formula (m n : Nat) (ss : List (List Nat)) : CNF Nat :=
  localRules m n ++ ((cross m n ++ units m).map fun a =>
    if a.target = a.source then [(idx m 0 0,false)] else [(a.target,true),(a.source,false)]) ++
    ss.map (hit m)

def acceptable (n k : Nat) (s : List Nat) :=
  decide (s.length = k ∧ s.Nodup) && s.all (· < n)

theorem satisfied {m n k f} {ss : List (List Nat)} (h : Good n k (edge m f))
    (pos : 0 < n) (norm : ∀ a ∈ cross m n ++ units m, respects f a)
    (ok : ss.all (acceptable n k) = true) : (formula m n ss).eval f = true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [formula,List.mem_append,List.mem_map,localRules,List.mem_flatMap,
    List.mem_cons,List.mem_filter,List.mem_range,decide_eq_true_eq] at hc
  rcases hc with ((⟨i,⟨_,hi⟩,j,hj,rfl|⟨l,hl,rfl⟩⟩|⟨a,ha,rfl⟩)|⟨s,hs,rfl⟩)
  · have := h.oriented i j hi hj
    simp [edge] at this
    simp [CNF.Clause.eval]; grind
  · have := h.triangle i j l hi hj hl
    simp [edge] at this
    simp [CNF.Clause.eval]; grind
  · have := norm a (List.mem_append.mpr ha)
    unfold respects at this
    have loop := h.oriented 0 0 pos pos
    unfold edge at loop
    split <;> simp [CNF.Clause.eval] <;> grind
  · have check := List.all_eq_true.mp ok _ hs
    simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    apply Classical.byContradiction
    intro bad
    have short : s.length < k := by
      apply h.small s check.2 check.1.2
      intro i hi j hj
      by_cases e : j = i
      · subst j
        have := h.oriented i i (check.2 i hi) (check.2 i hi)
        grind
      apply Bool.eq_false_iff.mpr
      intro yes
      apply bad
      apply List.any_eq_true.mpr
      refine ⟨(idx m i j,true),?_,beq_iff_eq.mpr yes⟩
      simp only [hit,List.mem_map,List.mem_reverse,memFold]
      exact ⟨_,Or.inl (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr e⟩,rfl⟩⟩),rfl⟩
    exact (Nat.ne_of_lt short) check.1.1

def verify (m n k : Nat) (sets proof : String) : Bool :=
  let ss := (sets.splitOn "\n").dropLast.map fun line =>
    (line.splitOn " ").map fun x => x.toNat?.getD n
  let bytes := proof.foldl (fun a c => a.push (c.toNat-256).toUInt8)
    (ByteArray.emptyWithCapacity proof.length)
  symmetry m n && ss.all (acceptable n k) &&
    LRAT.check ((LRAT.parseLRATProof bytes).toOption.getD #[]) (formula m n ss)

theorem exclude (m n k : Nat) (sets proof : String)
    (pos : 0 < n) (ok : verify m n k sets proof = true) : ¬ ExistsGraph m n k := by
  unfold verify at ok
  simp only [Bool.and_eq_true] at ok
  intro ex
  obtain ⟨f,h,norm⟩ := normalize ok.1.1 ex
  exact Bool.false_ne_true ((LRAT.check_sound _ _ ok.2 f).symm.trans (satisfied h pos norm ok.1.2))
end Rings
#print axioms Rings.exclude
