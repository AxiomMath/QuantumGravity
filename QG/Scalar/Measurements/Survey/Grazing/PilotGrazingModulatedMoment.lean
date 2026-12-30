import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialCompact
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-! A uniform Fourier second-moment bound for the localized grazing apertures. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

open private radialCoordinate radialCoordinate_apply radialCoordinate_continuous from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialCompact
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false

private abbrev Envelope := 𝓢(Space3, ℂ)

private theorem envelopeLp_norm_sq (f : Envelope) :
    ‖f.toLp 2 volume‖^2 = ∫ x, ‖f x‖^2 := by
  rw [SchwartzMap.norm_toLp' (p := 2) (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)

/-- The squared Fourier norm of each coordinate-weighted aperture is bounded
uniformly over compact envelope families, bounded centres and all carriers. -/
theorem pilotGrazingModulatedMoment {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ l : ℝ, 1 ≤ l → ∀ y p : Space3, ‖y‖ ≤ R →
    ∀ e ∈ U, ∀ φ : 𝓢(Space3, ℂ), (∀ x, φ x = pilotGrazingModulate l y p e x) →
    ∀ a b : Axis, (∫ k, ‖grazingComplexFourier (grazingSchwartzX a (grazingSchwartzX b φ)) k‖^2) ≤ C := by
  let K : Set (Space3 × ℝ × Envelope) := closedBall 0 R ×ˢ (Icc 0 1 ×ˢ U)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod hU)
  let F (a b : Axis) (q : Space3 × ℝ × Envelope) : Envelope :=
    radialCoordinate a q.1 q.2.1 (radialCoordinate b q.1 q.2.1 q.2.2)
  let Q (q : Space3 × ℝ × Envelope) : ℝ :=
    ∑ a : Axis, ∑ b : Axis, ‖(F a b q).toLp 2 volume‖^2
  have hQ : Continuous Q := by
    dsimp only [Q]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    have hF : Continuous (F a b) :=
      radialCoordinate_continuous continuous_fst continuous_snd.fst
        (radialCoordinate_continuous continuous_fst continuous_snd.fst continuous_snd.snd b) a
    exact ((SchwartzMap.continuous_toLp (p := 2) (μ := (volume : Measure Space3))).comp hF).norm.pow 2
  obtain ⟨B, hB⟩ := hK.bddAbove_image hQ.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun l hl y p hy e he φ hφ a b => ?_⟩
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  let q := (y, l⁻¹, e)
  have hq : q ∈ K := ⟨mem_closedBall_zero_iff.mpr hy,
    ⟨⟨inv_nonneg.mpr hlpos.le, inv_le_one_of_one_le₀ hl⟩, he⟩⟩
  let f := F a b q
  have hBound : (∫ X, ‖f X‖^2) ≤ max 1 B := by
    rw [← envelopeLp_norm_sq]
    calc
      ‖f.toLp 2 volume‖^2 ≤ ∑ j : Axis, ‖(F a j q).toLp 2 volume‖^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖(F a j q).toLp 2 volume‖) (Finset.mem_univ b)
      _ ≤ Q q := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖(F i j q).toLp 2 volume‖) (Finset.mem_univ a)
      _ ≤ B := hB ⟨q, hq, rfl⟩
      _ ≤ max 1 B := le_max_right _ _
  let t := grazingSchwartzX a (grazingSchwartzX b φ)
  have hDensity (x : Space3) : ‖t x‖^2 = ‖f (l • (x-y))‖^2 := by
    have hx : y + l⁻¹ • (l • (x-y)) = x := by
      rw [smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul]
      abel
    have hProfile : t x = grazingCarrierPhase (l^2 • p) (x-y) * f (l • (x-y)) := by
      simp only [t, f, F, q, grazingSchwartzX_apply, hφ, pilotGrazingModulate,
        radialCoordinate_apply, hx, grazingCoordinate]
      ring
    rw [hProfile, norm_mul, phase_norm, one_mul]
  calc
    _ = ∫ x, ‖t x‖^2 := by
      change (∫ k, ‖grazingComplexFourier t k‖^2) = _
      simp_rw [grazingComplexFourier_eq_faceFlat]
      simpa only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
        Complex.ofReal_inj] using faceFlatComplexFourier_parseval t t
    _ = (l⁻¹)^3 * ∫ X, ‖f X‖^2 := by
      simp_rw [hDensity]
      rw [integral_sub_right_eq_self (fun x => ‖f (l • x)‖^2) y,
        Measure.integral_comp_smul_of_nonneg volume (fun X => ‖f X‖^2) l (hR := hlpos.le),
        finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]
    _ ≤ ∫ X, ‖f X‖^2 :=
      mul_le_of_le_one_left (integral_nonneg fun X => sq_nonneg ‖f X‖)
        (pow_le_one₀ (inv_nonneg.mpr hlpos.le) (inv_le_one_of_one_le₀ hl))
    _ ≤ max 1 B := hBound

end QG.Scalar.Measurements.Stations
