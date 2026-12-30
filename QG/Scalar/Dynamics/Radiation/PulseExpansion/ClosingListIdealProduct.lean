import QG.Boson.Ordinary
import QG.ScalarModel.Processes

/-! Hilbert norm comparison using only the prefixes of the reference word. -/

noncomputable section

open Filter
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

variable {E : Type*}

/-- Apply letters in increasing order of the transition index. -/
def idealWordPrefix (U : ℕ → E → E) (n : ℕ) (v : E) : E :=
  (List.range n).foldl (fun u j => U j u) v

@[simp] theorem idealWordPrefix_zero (U : ℕ → E → E) (v : E) :
    idealWordPrefix U 0 v = v := rfl

theorem idealWordPrefix_succ (U : ℕ → E → E) (n : ℕ) (v : E) :
    idealWordPrefix U (n + 1) v = U n (idealWordPrefix U n v) := by
  rw [idealWordPrefix, List.range_succ, List.foldl_append]
  rfl

/-- Only the perturbed letters need to act isometrically. Each difference
is evaluated on the input reached by the reference word alone. -/
theorem idealWordPrefix_norm_le [NormedAddCommGroup E] {U U₀ : ℕ → E → E}
    {n : ℕ} {v : E} {price : ℝ}
    (hU : ∀ j < n, Isometry (U j))
    (hStep : ∀ j < n,
      ‖U j (idealWordPrefix U₀ j v) - U₀ j (idealWordPrefix U₀ j v)‖ ≤ price) :
    ‖idealWordPrefix U n v - idealWordPrefix U₀ n v‖ ≤ n * price := by
  have hBound (j : ℕ) (hj : j ≤ n) :
      ‖idealWordPrefix U j v - idealWordPrefix U₀ j v‖ ≤ j * price := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      rw [idealWordPrefix_succ, idealWordPrefix_succ]
      let u := idealWordPrefix U j v
      let u₀ := idealWordPrefix U₀ j v
      have hIso : ‖U j u - U j u₀‖ = ‖u - u₀‖ := by
        simpa only [dist_eq_norm] using (hU j hjn).dist_eq u u₀
      calc
        _ ≤ ‖U j u - U j u₀‖ + ‖U j u₀ - U₀ j u₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ j * price + price := by
          rw [hIso]
          exact add_le_add (ih hjn.le) (hStep j hjn)
        _ = (j + 1 : ℕ) * price := by push_cast; ring
  exact hBound n le_rfl

variable {H : Hilbert}

/-- A phase-corrected letter between two successive ordinary frames.
The output displacement is removed on the same side as the phase. -/
def idealMovingLetter (S : Sectors H) (U : ℕ → Unitary H H)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) (j : ℕ) (u : H.E) : H.E :=
  (S.displacement (labels (j + 1))).symm
    (cis (angle j) • U j (S.displacement (labels j) u))

private theorem idealProduct_cis_norm (t : ℝ) : ‖cis t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

theorem idealMovingLetter_isometry (S : Sectors H) (U : ℕ → Unitary H H)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) (j : ℕ) :
    Isometry (idealMovingLetter S U labels angle j) := by
  apply Isometry.of_dist_eq
  intro u v
  simp only [idealMovingLetter, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map,
    ← smul_sub, norm_smul, idealProduct_cis_norm, one_mul]

/-- Consecutive ordinary frames cancel exactly. The phase of the full
word is the sum of the transition angles, including their signs. -/
theorem idealWordPrefix_moving (S : Sectors H) (U : ℕ → Unitary H H)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) (n : ℕ) (v : H.E) :
    idealWordPrefix (idealMovingLetter S U labels angle) n v =
      (S.displacement (labels n)).symm
        (cis (∑ j ∈ Finset.range n, angle j) •
          idealWordPrefix (fun j u => U j u) n (S.displacement (labels 0) v)) := by
  induction n with
  | zero => simp [cis]
  | succ n ih =>
    rw [idealWordPrefix_succ, idealWordPrefix_succ, ih]
    have hPhase (a b : ℝ) : cis (a + b) = cis b * cis a := by
      rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
      rfl
    simp only [idealMovingLetter, LinearIsometryEquiv.apply_symm_apply, map_smul, smul_smul,
      Finset.sum_range_succ, hPhase]

end QG.Scalar.Dynamics.Radiation
