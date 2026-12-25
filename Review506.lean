import Erdos506

/-!
# Formal Conjectures adapter for Erdős Problem 506

The definition `numCircles` and the set in `erdos_506` below are copied from
`FormalConjectures/ErdosProblems/506.lean` at commit
15bd5c6c7ce128f62e04c2862108ca4358e4c0e3 (Apache License 2.0, copyright
The Formal Conjectures Authors). The only edits are that the scoped notation
`ℝ²` is written out as `EuclideanSpace ℝ (Fin 2)`, its definition in
`FormalConjecturesForMathlib/Geometry/2d.lean`, and that the open value
`erdos_506.answer n` is replaced by `answer n`. `verify.py` checks both edits
against the pinned catalogue text.

The proof is Rafał Wrona's theorem `Erdos506.erdos_506`, used unchanged.
-/

namespace FC506

open EuclideanGeometry

noncomputable def numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Set.ncard { s : Sphere (EuclideanSpace ℝ (Fin 2)) | 3 ≤ {p ∈ P | p ∈ s}.ncard }

/-- The value: 8, 11 and 17 at `n = 6, 7, 8`, and otherwise the Formal Conjectures
`large_n` expression, which gives 3 and 5 at `n = 4, 5`. -/
def answer (n : ℕ) : ℕ :=
  if n = 6 then 8 else if n = 7 then 11 else if n = 8 then 17
  else (n - 1).choose 2 + 1 - (n - 1) / 2

/-- The two counting functions are the same definition. -/
theorem numCircles_eq_upstream : numCircles = Erdos506.numCircles := rfl

theorem answer_eq_v1Target (n : ℕ) : answer n = Erdos506.v1Target n := by
  unfold answer Erdos506.v1Target Erdos506.v1UniformTarget
  first
    | (rw [Nat.add_comm 1 ((n - 1).choose 2)]; done)
    | (split_ifs <;> omega)
    | simp [Nat.add_comm]

theorem answer_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    answer n = (n - 1).choose 2 + 1 - (n - 1) / 2 := by
  have h6 : n ≠ 6 := by omega
  have h7 : n ≠ 7 := by omega
  have h8 : n ≠ 8 := by omega
  first
    | simp [answer, h6, h7, h8]
    | (unfold answer; rw [if_neg h6, if_neg h7, if_neg h8])

theorem answer_values :
    [answer 4, answer 5, answer 6, answer 7, answer 8, answer 9, answer 14] =
      [3, 5, 8, 11, 17, 25, 73] := by
  first
    | decide
    | rfl
    | norm_num [answer, Nat.choose]

theorem erdos_506 (n : ℕ) (hn : 4 ≤ n) :
    IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = n ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k }
      (answer n) := by
  rw [answer_eq_v1Target]
  first
    | exact Erdos506.erdos_506 n hn
    | (rw [numCircles_eq_upstream]; exact Erdos506.erdos_506 n hn)

theorem erdos_506_large_n (n : ℕ) (hn : 393 < n) :
    IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = n ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k }
      ((n - 1).choose 2 + 1 - (n - 1) / 2) := by
  have h := erdos_506 n (by omega)
  rwa [answer_of_nine_le (by omega : 9 ≤ n)] at h

end FC506

open EuclideanGeometry

#print axioms Erdos506.erdos_506
#print axioms Erdos506.numCircles_pointSet_eq_circleCount
#print axioms Erdos506.V1.circleCount_ge_v1Target
#print axioms Erdos506.V1.exists_v1_extremizer
#print axioms FC506.answer_eq_v1Target
#print axioms FC506.answer_of_nine_le
#print axioms FC506.answer_values
#print axioms FC506.erdos_506
#print axioms FC506.erdos_506_large_n

/-! Controls: each altered target must be rejected by the type checker. -/

example : True := by
  fail_if_success
    have _changed : IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 9 ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        FC506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k } 26 :=
      FC506.erdos_506 9 (by norm_num)
  trivial

example : True := by
  fail_if_success
    have _changed : IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 9 ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        FC506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k } (FC506.answer 9) :=
      FC506.erdos_506 9 (by norm_num)
  trivial

example : True := by
  fail_if_success
    have _changed : IsGreatest { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 9 ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        FC506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k } (FC506.answer 9) :=
      FC506.erdos_506 9 (by norm_num)
  trivial

example : True := by
  fail_if_success
    have _changed : IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 10 ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        FC506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k } (FC506.answer 9) :=
      FC506.erdos_506 9 (by norm_num)
  trivial
