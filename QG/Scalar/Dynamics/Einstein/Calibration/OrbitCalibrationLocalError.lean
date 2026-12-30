import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWidthLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilationLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationStage

/-! Convergence on a compact window of physical lengths. Select the
worst dyad along a subsequence before taking a limit of the ratios. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Canonical.RadialDelay (Windows)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

theorem orbit_uniform_select {ι : Type} (P Q : ℕ → ι → Prop)
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ i : ℕ → ι,
      (∀ n, P (φ n) (i n)) → ∃ n, Q (φ n) (i n)) :
    ∀ᶠ n in atTop, ∀ i, P n i → Q n i := by
  by_contra hb
  have hBad (n : ℕ) : ∃ m, ∃ i, n ≤ m ∧ P m i ∧ ¬ Q m i := by
    obtain ⟨m,hm,hNeg⟩ := frequently_atTop.mp (not_eventually.mp hb) n
    obtain ⟨i,hi⟩ := not_forall.mp hNeg
    exact ⟨m,i,hm,not_imp.mp hi⟩
  choose φ i hφ hP hQ using hBad
  obtain ⟨n,hn⟩ := h φ (tendsto_atTop_mono hφ tendsto_id) i hP
  exact hQ n hn

variable {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}

theorem OrbitWidths.dyad (h : OrbitWidths c hw)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {B : ℕ → ℝ} {b : ℝ} (hB : ∀ n, 0 < B n) (hb : 0 < b)
    (hScale : Tendsto B atTop (𝓝 b)) {X : ℕ → E} {x : E} (hX : Tendsto X atTop (𝓝 x))
    {v : ℕ → E} {R : ℝ} (hv : ∀ n, ‖v n‖ ≤ R) :
    Tendsto (fun n => orbitDyadError c (j n) (hw (j n)) (hB n) (X n) (v n)) atTop (𝓝 0) := by
  have hS := (Real.continuous_sqrt.tendsto b).comp hScale
  have hu := hS.smul (orbit_dilate_tendsto hB hb hScale hX)
  have hG := h.limit hj hu
  have hT := ((hScale.inv₀ hb.ne').pow 2).mul (hG.mul (hS.mul_const R))
  rw [zero_mul,mul_zero] at hT
  refine squeeze_zero_norm (fun n => ?_) hT
  rw [orbitDyadError,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))) (sq_nonneg _)
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_left (hv n) (Real.sqrt_nonneg _)

def orbitRowError (W : Windows) (c : Constants) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    {l : ℝ} (hl : 0 < l) (x v : E) (d : ℕ) : ℝ :=
  orbitDyadError c (W.stage (2^d)) (hw (W.stage (2^d))) (div_pos hl (by positivity : 0 < (2:ℝ)^d)) x v

variable {W : Windows} {first i : ℕ} {start D : ℝ} {F : Table c} {L : ℕ → ℝ}

theorem OrbitWidths.local_error (h : OrbitWidths c hw) (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {X : ℕ → E} {x : E} (hX : Tendsto X atTop (𝓝 x))
    {v : ℕ → E} {A : ℝ} (hv : ∀ n, ‖v n‖ ≤ A)
    (R : ℝ) (hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∈ orbitCalibrationBank W first i (L n),
      L n / (2:ℝ)^d ∈ Icc R⁻¹ R →
        |orbitRowError W c hw (hl n) (X n) (v n) d| ≤ ε := by
  suffices H : ∀ᶠ n in atTop, ∀ d : ℕ, d ∈ orbitCalibrationBank W first i (L n) ∧
      L n / (2:ℝ)^d ∈ Icc R⁻¹ R → |orbitRowError W c hw (hl n) (X n) (v n) d| ≤ ε from
    H.mono fun _ hn d hd hB => hn d ⟨hd,hB⟩
  apply orbit_uniform_select
  intro φ hφ d hd
  let B n := L (φ n) / (2:ℝ)^(d n)
  have hB (n) : B n ∈ Icc R⁻¹ R := (hd n).2
  obtain ⟨b,hb,ψ,hψ,hScale⟩ := isCompact_Icc.tendsto_subseq hB
  have hb₀ := lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans_le hR)) hb.1
  have hStage := (orbit_calibration_stage_top (i := i) cal (hL.comp hφ)
    (d := d) (.of_forall fun n => (hd n).1)).2
  have hK := h.dyad (hStage.comp hψ.tendsto_atTop)
    (fun n => div_pos (hl (φ (ψ n))) (by positivity : 0 < (2:ℝ)^(d (ψ n)))) hb₀ hScale
    ((hX.comp hφ).comp hψ.tendsto_atTop) (fun n => hv (φ (ψ n)))
  obtain ⟨n,hn⟩ := (hK.abs.eventually_le_const (by simpa only [abs_zero] using hε)).exists
  exact ⟨ψ n,hn⟩

end QG.Scalar.Dynamics.Einstein
