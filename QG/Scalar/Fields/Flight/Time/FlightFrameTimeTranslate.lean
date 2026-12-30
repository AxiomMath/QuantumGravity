import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWaveLpDerivative

/-! Strong differentiation of the translated Fourier beam with one L² moment. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

open private grazingWaveLp_dominated
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingWaveLpDerivative

theorem flight_frame_time_translate {g : FourierLp}
    (hg : MemLp (fun k : Space3 => ‖k‖ • g k) 2 volume)
    (y : ℝ → Space3) :
    ∃ u : ℝ → FourierLp, (∀ s, ⇑(u s) =ᵐ[volume]
      fun k => grazingCarrierPhase (-k) (y s) * g k) ∧
    ∀ s : ℝ, ∀ v : Space3, HasDerivAt y v s →
      HasDerivAt u (deriv u s) s ∧
      ⇑(deriv u s) =ᵐ[volume] fun k => -Complex.I * (⟪k,v⟫_ℝ : ℂ) * (u s k) := by
  let f (s : ℝ) (k : Space3) := grazingCarrierPhase (-k) (y s) * g k
  have hPhaseNorm (k x : Space3) : ‖grazingCarrierPhase (-k) x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hPhaseCont (x : Space3) : Continuous (fun k : Space3 => grazingCarrierPhase (-k) x) := by
    unfold grazingCarrierPhase
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_neg.inner continuous_const)))
  have hfLp (s : ℝ) : MemLp (f s) 2 volume := by
    apply (Lp.memLp g).mono ((hPhaseCont (y s)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    refine ae_of_all _ fun k => ?_
    change ‖f s k‖ ≤ ‖g k‖
    simp only [f, norm_mul, hPhaseNorm, one_mul, le_refl]
  let u (s : ℝ) : FourierLp := (hfLp s).toLp (f s)
  have hu (s : ℝ) : ⇑(u s) =ᵐ[volume] f s := (hfLp s).coeFn_toLp
  refine ⟨u, hu, ?_⟩
  intro s v hy
  let G (k : Space3) := -Complex.I * (⟪k,v⟫_ℝ : ℂ) * f s k
  let M (k : Space3) := (‖v‖ + 1) * (‖k‖ * ‖g k‖)
  have hWeight : MemLp (fun k : Space3 => ‖k‖ * ‖g k‖) 2 volume := by
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using hg.norm
  have hM : MemLp M 2 volume := hWeight.const_smul (‖v‖ + 1)
  have hMNorm (k : Space3) : ‖M k‖ = M k :=
    Real.norm_of_nonneg (by dsimp only [M]; positivity)
  have hMajorant : Integrable (fun k => (2 * M k)^2) volume := by
    simpa only [mul_pow, hMNorm] using (hM.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul
      ((2 : ℝ)^2)
  have hMultiplier : Continuous (fun k : Space3 => -Complex.I * (⟪k,v⟫_ℝ : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))
  have hGMeas : AEStronglyMeasurable G volume :=
    hMultiplier.aestronglyMeasurable.mul (hfLp s).aestronglyMeasurable
  have hGDom (k : Space3) : ‖G k‖ ≤ M k := by
    simp only [G, f, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hPhaseNorm]
    calc
      _ ≤ (‖k‖ * ‖v‖) * ‖g k‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm k v) (norm_nonneg _)
      _ = ‖v‖ * (‖k‖ * ‖g k‖) := by ring
      _ ≤ M k := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hGLp : MemLp G 2 volume := hM.mono' hGMeas (ae_of_all _ hGDom)
  let D : FourierLp := hGLp.toLp G
  have hD : ⇑D =ᵐ[volume] G := hGLp.coeFn_toLp
  have hPhaseSub (k a b : Space3) :
      ‖grazingCarrierPhase (-k) a - grazingCarrierPhase (-k) b‖ ≤ ‖k‖ * ‖a-b‖ := by
    have hFactor : grazingCarrierPhase (-k) a =
        grazingCarrierPhase (-k) (a-b) * grazingCarrierPhase (-k) b := by
      simp only [grazingCarrierPhase, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
        inner_sub_right, sub_add_cancel]
    calc
      _ = ‖grazingCarrierPhase (-k) (a-b) - 1‖ := by
        rw [hFactor, ← sub_one_mul, norm_mul, hPhaseNorm, mul_one]
      _ ≤ ‖⟪-k,a-b⟫_ℝ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs, norm_neg] using abs_real_inner_le_norm (-k) (a-b)
  have hyBound : ∀ᶠ r in 𝓝[≠] s, ‖slope y s r‖ ≤ ‖v‖ + 1 :=
    (hy.tendsto_slope.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono
      fun _ hr => hr.le
  have hDerivative : HasDerivAt u D s := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine grazingWaveLp_dominated (F := fun r k => slope (fun t => f t k) s r)
      hMajorant ?_ hD ?_ hGDom ?_
    · refine Eventually.of_forall fun r => ?_
      rw [slope_def_module]
      filter_upwards [Lp.coeFn_smul (r-s)⁻¹ (u r - u s), Lp.coeFn_sub (u r) (u s),
        hu r, hu s] with k hsmul hsub hr hs
      simp only [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hr, hs, slope_def_module]
    · filter_upwards [hyBound] with r hr k
      calc
        _ = ‖(r-s)⁻¹‖ * (‖grazingCarrierPhase (-k) (y r) -
              grazingCarrierPhase (-k) (y s)‖ * ‖g k‖) := by
          simp only [slope_def_module, norm_smul, f, ← sub_mul, norm_mul]
        _ ≤ ‖(r-s)⁻¹‖ * ((‖k‖ * ‖y r - y s‖) * ‖g k‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hPhaseSub k (y r) (y s)) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖slope y s r‖ * (‖k‖ * ‖g k‖) := by rw [slope_def_module, norm_smul]; ring
        _ ≤ M k := mul_le_mul_of_nonneg_right hr (by positivity)
    · refine ae_of_all _ fun k => HasDerivAt.tendsto_slope ?_
      have hInner : HasDerivAt (fun r => ⟪k,y r⟫_ℝ) ⟪k,v⟫_ℝ s :=
        (innerSL ℝ k).hasFDerivAt.comp_hasDerivAt s hy
      have hPhase (r : ℝ) : grazingCarrierPhase (-k) (y r) =
          Complex.exp (-Complex.I * (⟪k,y r⟫_ℝ : ℂ)) := by
        simp only [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
      simp only [f, G, hPhase]
      convert ((hInner.ofReal_comp.const_mul (-Complex.I)).cexp.mul_const (g k)) using 1
      ring
  rw [hDerivative.deriv]
  refine ⟨hDerivative, ?_⟩
  filter_upwards [hD, hu s] with k hk hs
  rw [hk, hs]

end QG.Scalar.Fields
