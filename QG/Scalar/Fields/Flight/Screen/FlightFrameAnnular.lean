import QG.Scalar.Fields.Flight.Screen.FlightFrameTensorTail
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumScreen

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped ContDiff Topology
open QG.Boson.TensorTests Metric
open private cutoff cutoff_smooth cutoff_range cutoff_one cutoff_zero_large from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotPowers
open private spectrumScreen_cutoff_low spectrumScreen_project_smul from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumScreen
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

set_option maxHeartbeats 1800000 in
theorem flight_frame_annular {U : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) (r : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∃ C ≥ (1:ℝ),
    ∀ {N : ℕ} {l : ℝ}, 16 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let m := pilotGrazingSpectrum N 4 (l^2) y p H
    let u := fun k => radialMeshFibreProjection k (m k)
    ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
      let z := pilotGrazingSpectrum N 4 (l^2) y p G
      Amplitude u ∧ Amplitude z ∧ normAmp z ≤ C*l^4 ∧
      (∀ k, z k ≠ 0 → 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4) ∧
      normAmp (u - z) ≤ C*(l⁻¹)^r := by
  have hCompact : HasCompactSupport cutoff := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 5) fun k hk => ?_
    exact cutoff_zero_large k (le_of_lt (lt_of_not_ge
      (by simpa only [mem_closedBall, dist_zero_right] using hk)))
  have hOrigin : cutoff =ᶠ[𝓝 (0 : Space3)] 0 := by
    filter_upwards [ball_mem_nhds (0 : Space3) (by norm_num : (0:ℝ) < 1/16)] with k hk
    rw [mem_ball, dist_zero_right] at hk
    exact spectrumScreen_cutoff_low k hk.le
  obtain ⟨V, hV, hEnvelope⟩ := pilotGrazingScreenEnvelope
    (hU.insert (0 : 𝓢(Space3, ℂ))) cutoff_smooth hCompact hOrigin
  obtain ⟨M, hM, hTail⟩ := flight_frame_tensor_tail hU r
  let Q := Real.sqrt (Fintype.card Component)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  let C := 1 + Q * M
  have hCM : Q * M ≤ C := le_add_of_nonneg_left zero_le_one
  refine ⟨V, hV, C, le_add_of_nonneg_right (mul_nonneg hQ (zero_le_one.trans hM)), ?_⟩
  intro N l hl hNl y p hp₁ hp₂ H hH m u
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hK : 0 < l^2 := sq_pos_of_pos hl₀
  have hK₁ : 16 ≤ l^2 := (by norm_num : (16:ℝ) ≤ 16^2).trans
    (pow_le_pow_left₀ (by norm_num) hl 2)
  let F : Component → 𝓢(Space3, ℂ) := Sum.elim (fun d => H d.1 d.2) (fun _ => 0)
  have hF (a : Component) : F a ∈ insert 0 U := by
    rcases a with ⟨i,j⟩ | a
    · exact mem_insert_of_mem _ (hH i j)
    · exact mem_insert _ _
  obtain ⟨G, hG, hFourier⟩ := hEnvelope hl₁ p F hF
  refine ⟨G, hG, ?_⟩
  let z := pilotGrazingSpectrum N 4 (l^2) y p G
  let χ (k : Space3) := cutoff ((l^2)⁻¹ • k)
  have hZ (k : Space3) : z k = (χ k : ℂ) • u k := by
    let w : Space3 := l⁻¹ • (k - l^2 • p)
    let a : ℂ := ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N : ℂ)^4 * grazingCarrierPhase (-k) y
    have hInv : l⁻¹ * l⁻¹ = (l^2)⁻¹ := by rw [← pow_two, inv_pow]
    have hw : p + l⁻¹ • w = (l^2)⁻¹ • k := by
      dsimp only [w]
      rw [smul_smul, hInv, smul_sub, smul_smul, inv_mul_cancel₀ hK.ne', one_smul]
      abel
    have hFibre : m k = a • (fun d => faceFlatComplexFourier (F d) w) := by
      funext d
      rcases d with ⟨i,j⟩ | d
      · simp only [m, pilotGrazingSpectrum, Sum.elim_inl, Real.sqrt_sq hl₀.le,
          Pi.smul_apply, smul_eq_mul, w, a, F]
      · change (0 : ℂ) = a * faceFlatComplexFourier (0 : 𝓢(Space3, ℂ)) w
        simp only [← grazingComplexFourier_eq_faceFlat, map_zero, zero_apply, mul_zero]
    have hScale (v : Fibre) :
        radialMeshFibreProjection ((l^2)⁻¹ • k) v = radialMeshFibreProjection k v := by
      funext d
      simp only [radialMeshFibreProjection, radialMeshScreen_scale _ _ k (inv_ne_zero hK.ne')]
    funext d
    rcases d with ⟨i,j⟩ | ⟨⟩
    · have hGui := hFourier w i j
      dsimp only at hGui
      dsimp only [z, pilotGrazingSpectrum, tt, Sum.elim_inl]
      rw [Real.sqrt_sq hl₀.le]
      change a * faceFlatComplexFourier (G i j) w =
        (χ k : ℂ) * radialMeshFibreProjection k (m k) (tt i j)
      rw [hGui, hw, hScale, hFibre, spectrumScreen_project_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [χ]
      ring
    · change (0 : ℂ) = (χ k : ℂ) * radialMeshFibreProjection k (m k) sc
      rw [radialMeshFibreProjection_scalar, show m k sc = 0 from rfl, mul_zero]
  have hχ : Continuous χ := cutoff_smooth.continuous.comp
    ((continuous_id : Continuous (id : Space3 → Space3)).const_smul ((l^2)⁻¹ : ℝ))
  have hχRange (k : Space3) : χ k ∈ Icc (0:ℝ) 1 := cutoff_range _
  have hχOne (k : Space3) (hk : ‖(l^2)⁻¹ • k‖ ∈ Icc (1/4:ℝ) 4) : χ k = 1 := cutoff_one _ hk
  let b (k : Space3) := 1 - χ k
  have hb : Measurable b := (continuous_const.sub hχ).measurable
  have hbRange (k : Space3) : b k ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hχRange k).2, sub_le_self _ (hχRange k).1⟩
  have hbZero (k : Space3) (hk : ‖(l^2)⁻¹ • k‖ ∈ Icc (1/4:ℝ) 4) : b k = 0 := by
    simp only [b, hχOne k hk, sub_self]
  have hRaw := hTail hl₁ hNl y p hp₁ hp₂ H hH
  let mask (w : Space3 → ℝ) : Amp := fun k => (w k : ℂ) • m k
  have hMaskNorm {w : Space3 → ℝ} (hw : ∀ k, w k ∈ Icc (0:ℝ) 1)
      (k : Space3) (a : Component) : ‖mask w k a‖ = w k * ‖m k a‖ := by
    simp only [mask, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k).1]
  have hMask {w : Space3 → ℝ} (hw : Measurable w) (hRange : ∀ k, w k ∈ Icc (0:ℝ) 1)
      (a : Component) : MemLp (fun k => mask w k a) 2 volume := by
    exact (hRaw a).1.mono ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.smul
      (hRaw a).1.aestronglyMeasurable) (.of_forall fun k => by
        rw [hMaskNorm hRange]
        exact mul_le_of_le_one_left (norm_nonneg _) (hRange k).2)
  have hProject {f : Amp} (hf : ∀ a, MemLp (fun k => f k a) 2 volume) :
      let P : Amp := fun k => radialMeshFibreProjection k (f k)
      Amplitude P ∧ ∀ {e : ℝ}, 0 ≤ e →
        (∀ a, (∫ k, ‖f k a‖^2) ≤ e^2) → normAmp P ≤ Q * e := by
    intro P
    have hInt (a : Component) : Integrable (fun k => ‖f k a‖^2) :=
      (hf a).integrable_norm_pow (by decide)
    have hSum : Integrable (fun k => ∑ a, ‖f k a‖^2) := integrable_finsetSum _ fun a _ => hInt a
    have hPoint (k : Space3) : (∑ a, ‖P k a‖^2) ≤ ∑ a, ‖f k a‖^2 :=
      radialMeshFibreProjection_sum_norm_sq_le k (f k)
    have hMeas (a : Component) : AEStronglyMeasurable (fun k => P k a) volume := by
      have he : (fun k => P k a) = ∑ d : Component, (fun k => f k d) * (fun k => screenCoordinate d k a) := by
        funext k
        simp only [P, radialMeshFibreProjection, Finset.sum_apply, Pi.mul_apply]
      rw [he]
      exact (Finset.aemeasurable_sum _ fun d _ =>
        (hf d).aestronglyMeasurable.aemeasurable.mul (measurable_screenCoordinate d a).aemeasurable).aestronglyMeasurable
    have hPInt (a : Component) : Integrable (fun k => ‖P k a‖^2) :=
      hSum.mono' ((hMeas a).norm.pow 2) (.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun d _ => sq_nonneg ‖P k d‖) (Finset.mem_univ a)).trans (hPoint k))
    refine ⟨⟨fun a => (memLp_two_iff_integrable_sq_norm (hMeas a)).mpr (hPInt a),
      .of_forall fun k => radialMeshFibreProjection_screen k (f k)⟩, ?_⟩
    intro e he hBound
    have hRe : (pairAmp P P).re = ∫ k, ∑ a, ‖P k a‖^2 := by
      simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        integral_complex_ofReal, Complex.ofReal_re]
    apply le_of_sq_le_sq _ (mul_nonneg hQ he)
    rw [normAmp, hRe, Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, show Q^2 = (Fintype.card Component : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∫ k, ∑ a, ‖f k a‖^2 := integral_mono (integrable_finsetSum _ fun a _ => hPInt a) hSum hPoint
      _ = ∑ a, ∫ k, ‖f k a‖^2 := integral_finsetSum _ fun a _ => hInt a
      _ ≤ ∑ _ : Component, e^2 := Finset.sum_le_sum fun a _ => hBound a
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hUamp : Amplitude u := (hProject (fun a => (hRaw a).1)).1
  have hZE : z = fun k => radialMeshFibreProjection k (mask χ k) := by
    funext k
    dsimp only [mask]
    rw [hZ, spectrumScreen_project_smul]
  have hDE : u - z = fun k => radialMeshFibreProjection k (mask b k) := by
    funext k
    dsimp only [mask]
    rw [Pi.sub_apply, hZ, spectrumScreen_project_smul]
    change u k - (χ k : ℂ) • u k = ((1 - χ k : ℝ) : ℂ) • u k
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hZA : Amplitude z := hZE ▸ (hProject (hMask hχ.measurable hχRange)).1
  have hZN : normAmp z ≤ C*l^4 := by
    rw [hZE]
    have hMaskedBound (a : Component) : (∫ k, ‖mask χ k a‖^2) ≤ (M * l^4)^2 := by
      refine (integral_mono ((hMask hχ.measurable hχRange a).integrable_norm_pow (by decide))
        ((hRaw a).1.integrable_norm_pow (by decide)) (fun k => ?_)).trans (hRaw a).2.1
      rw [hMaskNorm hχRange]
      exact pow_le_pow_left₀ (mul_nonneg (hχRange k).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hχRange k).2) 2
    calc
      _ ≤ Q * (M * l^4) := (hProject (hMask hχ.measurable hχRange)).2
        (mul_nonneg (zero_le_one.trans hM) (pow_nonneg hl₀.le 4)) hMaskedBound
      _ = (Q * M) * l^4 := (mul_assoc _ _ _).symm
      _ ≤ C * l^4 := mul_le_mul_of_nonneg_right hCM (by positivity)
  have hSupport (k : Space3) (hk : z k ≠ 0) : 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4 := by
    have hχne : χ k ≠ 0 := fun hz => hk (by rw [hZ, hz, Complex.ofReal_zero, zero_smul])
    have hRadius : ‖(l^2)⁻¹ • k‖ = (l^2)⁻¹ * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
    constructor
    · by_contra! h
      apply hχne
      apply spectrumScreen_cutoff_low
      rw [hRadius]
      calc
        _ ≤ (l^2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h.le (inv_nonneg.mpr hK.le)
        _ = 1 / l^2 := by rw [mul_one, one_div]
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by norm_num) hK₁
    · by_contra! h
      apply hχne
      apply cutoff_zero_large
      rw [hRadius]
      calc
        (5:ℝ) ≤ 16 := by norm_num
        _ ≤ l^2 := hK₁
        _ = (l^2)⁻¹ * l^4 := by
          rw [show l^4 = (l^2)^2 from pow_mul l 2 2, pow_two (l^2), ← mul_assoc,
            inv_mul_cancel₀ hK.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h.le (inv_nonneg.mpr hK.le)
  refine ⟨hUamp, hZA, hZN, hSupport, ?_⟩
  rw [hDE]
  have hError := (hProject (hMask hb hbRange)).2
    (mul_nonneg (zero_le_one.trans hM) (pow_nonneg (inv_nonneg.mpr hl₀.le) _)) (fun a => by
      simp_rw [hMaskNorm hbRange]
      exact (hRaw a).2.2 b hb hbRange hbZero)
  exact hError.trans ((mul_assoc Q M ((l⁻¹)^r)).symm.le.trans
    (mul_le_mul_of_nonneg_right hCM (pow_nonneg (inv_nonneg.mpr hl₀.le) _)))

end QG.Scalar.Fields
