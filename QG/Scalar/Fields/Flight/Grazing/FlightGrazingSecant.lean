import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRates

/-! Order-zero secant estimate for the physical Hessian on a fixed flight input. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open private gradientRate_coordinates from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private second_rate_coordinates from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private gradient_rate_bounds_on from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRates

set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem flight_grazing_secant {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∀ {h : ℝ}, 0 < h →
    ∀ {y a d : ℝ → Amp},
      (∀ s ∈ Icc 0 h, SmoothEnergy (y s) ∧ xNorm 6 (y s) ≤ r ∧
        SmoothEnergy (a s) ∧ xNorm 3 (a s) ≤ M ∧ SmoothEnergy (d s) ∧ xNorm 3 (d s) ≤ M ∧
        HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (a s)) s ∧
        HasDerivAt (coordinates 2 ∘ a) (coordinates 2 (d s)) s) →
    ∀ {v : Amp}, SmoothEnergy v →
      normAmp (F.gradient.linearization (y h) v - F.gradient.linearization (y 0) v -
        h • gradientRate F (y 0) (a 0) v) ≤ B * h^2 * normAmp v := by
  obtain ⟨ρ, hρ, hρG, hUniform⟩ := F.gradient.jet_uniform
  obtain ⟨A, hA, hJet⟩ := hUniform 3
  have hHalf : ρ / 2 < ρ := by linarith
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro M hM
  let cap := max (ρ / 2) M
  have hCap : 0 ≤ cap := hM.trans (le_max_right _ _)
  obtain ⟨C, hC, _, _, hRate⟩ := gradient_rate_bounds_on F hρG hA.le hCap hJet
  let N := Real.sqrt (Fintype.card Component)
  refine ⟨N * (2 * C), by positivity, ?_⟩
  intro h hh y a d hPath v hv
  let S := Icc (0 : ℝ) h
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ (fderiv ℝ P)
  let g₀ (s : ℝ) := G.linearization (y s) v
  let g₁ (s : ℝ) := gradientRate F (y s) (a s) v
  let g₂ (s : ℝ) := gradientSecondRate F (y s) (a s) (a s) (d s) v
  have hBall (s : ℝ) (hs : s ∈ S) : inBall ρ (y s) := by
    obtain ⟨hys, hy6, _⟩ := hPath s hs
    exact ⟨hys 2, ((lower_X (by decide : 2 ≤ 6) (hys 6)).2.trans hy6).trans_lt hHalf⟩
  have hBallG (s : ℝ) (hs : s ∈ S) : inBall G.radius (y s) :=
    ⟨(hBall s hs).1, (hBall s hs).2.trans_le hρG⟩
  have hAnalytic (s : ℝ) (hs : s ∈ S) : AnalyticAt ℝ P (coordinates 2 (y s)) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hBallG s hs)))
  have hX₀ (s : ℝ) : X 2 (g₀ s) := G.linearization_X _ _
  have hX₁ (s : ℝ) : X 2 (g₁ s) := G.jet_X _ _
  have hX₂ (s : ℝ) : X 2 (g₂ s) := x_add (G.jet_X _ _) (G.jet_X _ _)
  let L := scaleBase ∘L scaleBase
  have lower {w : Amp} (hw : X 2 w) : coordinates 0 w = L (coordinates 2 w) := by
    rw [coordinates_lower (m := 0) (lower_X (by decide) hw).1, coordinates_lower (m := 1) hw]
    rfl
  have lowerDerivative {u : ℝ → Amp} {s : ℝ} {w : Amp} (hs : s ∈ S)
      (hu : ∀ t ∈ S, X 2 (u t)) (hw : X 2 w)
      (hd : HasDerivWithinAt (coordinates 2 ∘ u) (coordinates 2 w) S s) :
      HasDerivWithinAt (coordinates 0 ∘ u) (coordinates 0 w) S s := by
    rw [lower hw]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt s hd).congr_of_mem
      (fun t ht => lower (hu t ht)) hs
  have hDeriv₀ (s : ℝ) (hs : s ∈ S) :
      HasDerivWithinAt (coordinates 0 ∘ g₀) (coordinates 0 (g₁ s)) S s := by
    obtain ⟨_, _, _, _, _, _, dy, _⟩ := hPath s hs
    apply lowerDerivative hs (fun t _ => hX₀ t) (hX₁ s)
    have hd := (hAnalytic s hs).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt s dy
    have hd' := hd.clm_apply (hasDerivAt_const s (coordinates 2 v))
    change HasDerivWithinAt _ (coordinates 2 (gradientRate F (y s) (a s) v)) S s
    rw [gradientRate_coordinates F (hBallG s hs)]
    refine (hd'.congr_deriv ?_).hasDerivWithinAt.congr_of_mem ?_ hs
    · simp only [Function.comp_apply, map_zero, add_zero, P, G]
    · exact fun t ht => G.coordinates_linearization (hBallG t ht) v
  have hDeriv₁ (s : ℝ) (hs : s ∈ S) :
      HasDerivWithinAt (coordinates 0 ∘ g₁) (coordinates 0 (g₂ s)) S s := by
    obtain ⟨_, _, _, _, _, _, dy, da⟩ := hPath s hs
    apply lowerDerivative hs (fun t _ => hX₁ t) (hX₂ s)
    have hd : HasDerivAt (D ∘ coordinates 2 ∘ y)
        (fderiv ℝ D (coordinates 2 (y s)) (coordinates 2 (a s))) s :=
      (hAnalytic s hs).fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt s dy
    have hd' := (hd.clm_apply da).clm_apply (hasDerivAt_const s (coordinates 2 v))
    change HasDerivWithinAt _
      (coordinates 2 (gradientSecondRate F (y s) (a s) (a s) (d s) v)) S s
    rw [second_rate_coordinates F (hBallG s hs)]
    refine (hd'.congr_deriv ?_).hasDerivWithinAt.congr_of_mem ?_ hs
    · simp only [Function.comp_apply, add_apply, map_zero, add_zero, D, P, G]
    · exact fun t ht => gradientRate_coordinates F (hBallG t ht)
  let K := 2 * C * normAmp v
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _)
  have hBound (s : ℝ) (hs : s ∈ S) : ‖coordinates 0 (g₂ s)‖ ≤ K := by
    obtain ⟨hys, hy6, has, ha3, hds, hd3, _⟩ := hPath s hs
    have hy4 : xNorm 4 (y s) ≤ cap :=
      (lower_X (by decide : 4 ≤ 6) (hys 6)).2.trans (hy6.trans (le_max_left _ _))
    have haCap : xNorm 3 (a s) ≤ cap := ha3.trans (le_max_right _ _)
    have hdCap : xNorm 3 (d s) ≤ cap := hd3.trans (le_max_right _ _)
    calc
      _ ≤ xNorm 0 (g₂ s) := coordinates_norm_le_xNorm (lower_X (by decide) (hX₂ s)).1
      _ = normAmp (g₂ s) := xNorm_zero_eq_normAmp _
      _ ≤ K := (hRate (hBall s hs) hys hy4 has haCap has haCap hds hdCap hv).2.2.2.1
  have hDiff (s : ℝ) (hs : s ∈ S) : ‖coordinates 0 (g₁ s) - coordinates 0 (g₁ 0)‖ ≤ K * s := by
    simpa only [sub_zero, Function.comp_apply] using
      norm_image_sub_le_of_norm_deriv_le_segment' hDeriv₁
        (fun t ht => hBound t (Ico_subset_Icc_self ht)) s hs
  let R (s : ℝ) := coordinates 0 (g₀ s) - coordinates 0 (g₀ 0) - s • coordinates 0 (g₁ 0)
  have hR (s : ℝ) (hs : s ∈ S) :
      HasDerivWithinAt R (coordinates 0 (g₁ s) - coordinates 0 (g₁ 0)) S s := by
    have h₁ := (hDeriv₀ s hs).fun_sub (hasDerivAt_const s (coordinates 0 (g₀ 0))).hasDerivWithinAt
    have h₂ := ((hasDerivAt_id s).smul_const (coordinates 0 (g₁ 0))).hasDerivWithinAt (s := S)
    simpa only [R, Function.comp_apply, sub_zero, id_eq, one_smul] using h₁.fun_sub h₂
  have hPhase : ‖R h‖ ≤ K * h ^ 2 := by
    have hRZero : R 0 = 0 := by simp [R]
    simpa only [hRZero, sub_zero, pow_two, mul_assoc] using
      norm_image_sub_le_of_norm_deriv_le_segment' hR
        (fun t ht => (hDiff t (Ico_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_left ht.2.le hK))
        h (right_mem_Icc.mpr hh.le)
  let e := g₀ h - g₀ 0 - h • g₁ 0
  have hx₀ (s : ℝ) : X 0 (g₀ s) := (lower_X (by decide) (hX₀ s)).1
  have hx₁ : X 0 (g₁ 0) := (lower_X (by decide) (hX₁ 0)).1
  have he : X 0 e := x_sub (x_sub (hx₀ h) (hx₀ 0)) (x_smul h hx₁)
  have hCoord : coordinates 0 e = R h := by
    dsimp only [e, R]
    rw [coordinates_sub (x_sub (hx₀ h) (hx₀ 0)) (x_smul h hx₁),
      coordinates_sub (hx₀ h) (hx₀ 0), coordinates_smul h hx₁]
  calc
    normAmp e = xNorm 0 e := (xNorm_zero_eq_normAmp e).symm
    _ ≤ N * ‖R h‖ := by
      rw [← hCoord]
      exact xNorm_le_coordinates he
    _ ≤ N * (K * h ^ 2) := mul_le_mul_of_nonneg_left hPhase (Real.sqrt_nonneg _)
    _ = N * (2 * C) * h ^ 2 * normAmp v := by
      dsimp only [K]
      ring

end QG.Scalar.Fields
