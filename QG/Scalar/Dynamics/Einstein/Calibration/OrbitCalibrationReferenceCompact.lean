import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrectionCompact
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrectionLimit

/-! Screen-space subsequences along the two straight calibration references. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre)

set_option autoImplicit false

private theorem orbit_reference_date_subsequence (c : Constants) (W : Windows) (first : ℕ)
    (v : Amp) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ uIcc 0 (-1 : ℝ)) :
    ∃ (φ : ℕ → ℕ) (τ : ℝ) (a : ↥screenSpace), StrictMono φ ∧
      Tendsto (fun n => t (φ n)) atTop (𝓝 τ) ∧
      Tendsto (fun n => orbitCorrectionPoint c (OrbitMask.bank W first 0 (hl (φ n))) v)
        atTop (𝓝 a) := by
  obtain ⟨φ, hφ, a, ha⟩ := orbit_correction_subsequence c W first 0 v hl hL
  obtain ⟨τ, _, ψ, hψ, hτ⟩ := isCompact_uIcc.tendsto_subseq fun n => ht (φ n)
  exact ⟨φ ∘ ψ, τ, a, hφ.comp hψ, hτ, ha.comp hψ.tendsto_atTop⟩

/-- Moving dates on the first straight reference give a convergent screen subsequence. -/
theorem orbit_reference_first_subsequence (c : Constants) (W : Windows) (first : ℕ)
    {v : Amp} (hv : X 2 v) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ uIcc 0 (-1 : ℝ)) :
    let x (n : ℕ) := newtonStrongCentre c v + t n •
      orbitCorrection c (OrbitMask.bank W first 0 (hl n)) v
    ∀ hx : ∀ n, Amplitude (x n), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ↥screenSpace,
      Tendsto (fun n => orbitPoint (hx (φ n))) atTop (𝓝 a) := by
  intro x hx
  have hCentre := (amplitude_norm_of_order ((newton_strong_centre c).choose_spec.2 hv).1).1
  obtain ⟨φ, τ, a, hφ, hτ, ha⟩ := orbit_reference_date_subsequence c W first v hl hL ht
  refine ⟨φ, hφ, orbitPoint hCentre + τ • a, ?_⟩
  apply ((tendsto_const_nhds (x := orbitPoint hCentre)).add (hτ.smul ha)).congr
  intro n
  let M := OrbitMask.bank W first 0 (hl (φ n))
  have hCorr := (amplitude_norm_of_order (orbit_correction_X c M v)).1
  symm
  change orbitPoint (amplitude_add hCentre (line_valid hCorr (t (φ n)))) = _
  exact (orbit_point_add hCentre (line_valid hCorr (t (φ n)))).trans
    (congrArg (fun p => orbitPoint hCentre + p)
      (orbit_point_smul (t (φ n)) hCorr (line_valid hCorr (t (φ n)))))

/-- Moving dates on the second straight reference give a convergent screen subsequence. -/
theorem orbit_reference_second_subsequence (c : Constants) (W : Windows) (first : ℕ)
    {v : Amp} (hv : X 2 v) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ uIcc 0 (-1 : ℝ)) :
    let x (n : ℕ) := newtonStrongCentre c v -
      orbitCorrection c (OrbitMask.bank W first 0 (hl n)) v + t n •
      orbitCorrection c (OrbitMask.bank W first 1 (hl n)) v
    ∀ hx : ∀ n, Amplitude (x n), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ↥screenSpace,
      Tendsto (fun n => orbitPoint (hx (φ n))) atTop (𝓝 a) := by
  intro x hx
  let M (i n : ℕ) := OrbitMask.bank W first i (hl n)
  let P (i n : ℕ) := orbitCorrectionPoint c (M i n) v
  have hCentreX := ((newton_strong_centre c).choose_spec.2 hv).1
  have hCentre := (amplitude_norm_of_order hCentreX).1
  have hvAmp := (amplitude_norm_of_order hv).1
  let C := orbitPoint hCentre
  let V := orbitPoint hvAmp
  have hError : Tendsto (fun n => C - P 0 n - P 1 n - V) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (orbit_correction_bank_limit c W first hv hl hL)
    intro n
    have h0 := orbit_correction_X c (M 0 n) v
    have h1 := orbit_correction_X c (M 1 n) v
    calc
      _ = normAmp (newtonStrongCentre c v - orbitCorrection c (M 0 n) v -
          orbitCorrection c (M 1 n) v - v) := by
        simp only [C, P, V, orbitCorrectionPoint, ← orbit_point_sub, orbit_point_norm]
      _ ≤ _ := (amplitude_norm_of_order (x_sub (x_sub (x_sub hCentreX h0) h1) hv)).2
  obtain ⟨φ, τ, a, hφ, hτ, ha⟩ := orbit_reference_date_subsequence c W first v hl hL ht
  have hBase : Tendsto (fun n => C - P 0 (φ n)) atTop (𝓝 (C - a)) :=
    tendsto_const_nhds.sub ha
  have hSecond : Tendsto (fun n => P 1 (φ n)) atTop (𝓝 (C - a - V)) := by
    have h := (hBase.sub (tendsto_const_nhds (x := V))).sub (hError.comp hφ.tendsto_atTop)
    rw [sub_zero] at h
    apply h.congr
    intro n
    change C - P 0 (φ n) - V - (C - P 0 (φ n) - P 1 (φ n) - V) = P 1 (φ n)
    abel
  refine ⟨φ, hφ, C - a + τ • (C - a - V), ?_⟩
  apply (hBase.add (hτ.smul hSecond)).congr
  intro n
  have h0 := (amplitude_norm_of_order (orbit_correction_X c (M 0 (φ n)) v)).1
  have h1 := (amplitude_norm_of_order (orbit_correction_X c (M 1 (φ n)) v)).1
  symm
  change orbitPoint (amplitude_add (amplitude_sub hCentre h0) (line_valid h1 (t (φ n)))) = _
  exact (orbit_point_add (amplitude_sub hCentre h0) (line_valid h1 (t (φ n)))).trans
    (congrArg₂ (· + ·) (orbit_point_sub hCentre h0)
      (orbit_point_smul (t (φ n)) h1 (line_valid h1 (t (φ n)))))

end QG.Scalar.Dynamics.Einstein
