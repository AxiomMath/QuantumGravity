import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel
import QG.Scalar.Fields.Operators.PlaneColumns

/-! Occupation coefficients of the reference coherent circle at radius √(2n). -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Scalar.Fields
open Scalar.Binding.ReceiptPrecursorExchangeKernel (circleLabel circleLabel_point_norm)
open private anglePhase circleLabel_continuous circleLabel_waveSlot
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel

set_option autoImplicit false

/-- Reference labels use the original unit circle, scaled so that the
coherent occupation has mean n. -/
def levelLabel (B : Resolution 1 0) (n : ℕ) (t : ℝ) : Label :=
  Real.sqrt (2 * (n : ℝ)) • circleLabel B t

/-- The phase-space path is independent of the regular Weyl action. -/
def levelPath (B : Resolution 1 0) (n : ℕ) (t : ℝ) : PhaseSpace (1 + 0) :=
  Real.sqrt (2 * (n : ℝ)) • PlaneAction.point B (circleLabel B t)

theorem levelPath_eq_point (B : Resolution 1 0) (n : ℕ) (t : ℝ) :
    levelPath B n t = PlaneAction.point B (levelLabel B n t) := by
  simp only [levelPath, levelLabel, PlaneAction.point, Prod.smul_fst, Prod.smul_snd, project_smul, ← smul_neg]
  rfl

theorem levelLabel_continuous (B : Resolution 1 0) (n : ℕ) : Continuous (levelLabel B n) := by
  unfold levelLabel
  exact (continuous_const : Continuous (fun _ : ℝ => Real.sqrt (2 * (n : ℝ)))).smul
    (circleLabel_continuous B)

theorem levelPath_continuous (B : Resolution 1 0) (n : ℕ) : Continuous (levelPath B n) := by
  have h := levelLabel_continuous B n
  have hLp : Continuous (WithLp.toLp 2 : Coord (1 + 0) × Coord (1 + 0) → PhaseSpace (1 + 0)) :=
    WithLp.prod_continuous_toLp 2 _ _
  rw [show levelPath B n = fun t => PlaneAction.point B (levelLabel B n t) from
    funext (levelPath_eq_point B n)]
  exact hLp.comp (((continuous_project B).comp h.snd).prodMk ((continuous_project B).comp h.fst).neg)

theorem levelPath_norm (B : Resolution 1 0) (n : ℕ) (t : ℝ) :
    ‖levelPath B n t‖ = Real.sqrt (2 * (n : ℝ)) := by
  rw [levelPath, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), circleLabel_point_norm, mul_one]

/-- At angle zero, the real level-k amplitude of the circle with mean n. -/
def levelAmplitude (n k : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ k / Real.sqrt (k.factorial : ℝ)

theorem levelAmplitude_diagonal_pos (n : ℕ) : 0 < levelAmplitude n n := by
  cases n with
  | zero => norm_num [levelAmplitude]
  | succ n => unfold levelAmplitude; positivity

private theorem level_waveSlot (B : Resolution 1 0) (n : ℕ) (t : ℝ) :
    waveSlot B (levelLabel B n t) 0 =
      (Real.sqrt (2 * (n : ℝ)) : ℂ) * anglePhase t := by
  rw [← circleLabel_waveSlot B t]
  simp only [levelLabel, waveSlot, Prod.smul_fst, Prod.smul_snd, project_smul,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem levelAmplitude_succ (n k : ℕ) :
    Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) * levelAmplitude n (k + 1) =
      Real.sqrt (2 * (n : ℝ)) * levelAmplitude n k := by
  unfold levelAmplitude
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ) + 1), pow_succ,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
  have hk : 0 < Real.sqrt (k.factorial : ℝ) := by positivity
  field_simp

/-- The reference occupation coefficients retain the actual phase of each
orbit point, including the degenerate circle at n = 0. -/
theorem level_projectionCoeff {K : Hilbert} (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (n k : ℕ) (t : ℝ) :
    projectionCoeff one_pos B J (levelLabel B n t) (fun _ => k) =
      (levelAmplitude n k : ℂ) * (anglePhase t) ^ k := by
  induction k with
  | zero =>
    change projectionCoeff one_pos B J (levelLabel B n t) 0 = _
    rw [projection_zero, ← PlaneAction.point_weight, ← levelPath_eq_point, weightG, levelPath_norm,
      Real.sq_sqrt (by positivity)]
    norm_num [temp, levelAmplitude]
    ring_nf
  | succ k ih =>
    have hOccurrence : (fun _ : Fin (1 + 0) => k) + step 0 = fun _ => k + 1 := by
      ext i
      change Fin 1 at i
      rw [show i = 0 from Subsingleton.elim ..]
      simp [step_self]
    apply mul_left_cancel₀ (normalization_ne one_pos (fun _ : Fin (1 + 0) => k) 0)
    rw [← hOccurrence, projection_step, level_waveSlot, ih]
    have hAmplitude : (Real.sqrt 2 : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) *
          (levelAmplitude n (k + 1) : ℂ) =
        (Real.sqrt (2 * (n : ℝ)) : ℂ) * (levelAmplitude n k : ℂ) := by
      exact_mod_cast levelAmplitude_succ n k
    have hNorm : normalization 1 (fun _ : Fin (1 + 0) => k) 0 =
        (Real.sqrt 2 : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) := by
      have h : 2 * Real.sqrt ((1 : ℝ) / 2) = Real.sqrt 2 := by
        apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (1 : ℝ) / 2), Real.sq_sqrt (by norm_num)]
        norm_num
      unfold normalization scale
      push_cast
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, h]
    rw [hNorm, pow_succ]
    calc
      _ = ((Real.sqrt (2 * (n : ℝ)) : ℂ) * (levelAmplitude n k : ℂ)) *
          ((anglePhase t) ^ k * anglePhase t) := by ring
      _ = _ := by rw [← hAmplitude]; ring

end QG.Scalar.Measurements.Laboratory
