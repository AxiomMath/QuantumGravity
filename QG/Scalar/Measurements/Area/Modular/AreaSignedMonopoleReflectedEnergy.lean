import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleEnergy
import QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitRegularity

/-! The bulk energy estimate for the translated negative logit reflection. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Laboratory

/-- The physical energy of the reflected scalar monopole with the logit shift
`τ`, in Lebesgue measure on the input logit line and output momentum space. -/
theorem areaReflectedMonopole_signedEnergy_le (c : Constants) (H : Harmonics) (I : Band)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (R τ : ℝ)
    (hSupp : ∀ t, R < |t| → q t = 0) :
    let F := scalarMonopoleSignedAmp c H I
      (areaReflectedLogitProfile I.A I.B (fun t => q (t+τ)))
    (pairAmp (toEnergy c F) (toEnergy c F)).re ≤
      Real.exp (R+|τ|)/(I.B-I.A) * ∫ t, (deriv q t)^2 := by
  let g := areaReflectedLogitProfile I.A I.B (fun t => q (t+τ))
  have hab : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hShift : ContDiff ℝ 1 (fun t => q (t+τ)) := hq.comp (contDiff_id.add contDiff_const)
  have hShiftSupp (t : ℝ) (ht : R+|τ| < |t|) : q (t+τ) = 0 := by
    apply hSupp
    have h := abs_sub (t+τ) τ
    rw [add_sub_cancel_right] at h
    linarith
  have hg := areaReflectedLogitProfile_lineData hab hShift hShiftSupp
  change ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
    Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) at hg
  have hSupp' (t : ℝ) (ht : R < |t|) : deriv q t = 0 := by
    have ho : IsOpen {x : ℝ | R < |x|} := isOpen_lt continuous_const continuous_abs
    have he : q =ᶠ[𝓝 t] (fun _ => 0) :=
      mem_of_superset (ho.mem_nhds (show t ∈ {x : ℝ | R < |x|} from ht))
        (fun x hx => hSupp x hx)
    rw [he.deriv_eq, deriv_const]
  have hK : HasCompactSupport (deriv q) := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    (fun t ht => hSupp' t (lt_of_not_ge (fun h => ht (abs_le.mp h))))
  have hqi : Integrable (fun t => (deriv q t)^2) := by
    simp_rw [pow_two]
    have hc := hq.continuous_deriv (by simp)
    exact (hc.mul hc).integrable_of_hasCompactSupport hK.mul_left
  have hgi : Integrable (fun r => (deriv g r)^2) :=
    (memLp_two_iff_integrable_sq hg.2.2.1.aestronglyMeasurable).1 hg.2.2.1
  have h := areaReflectedLogitProfile_shift_energy hab hq R τ hSupp'
  change (∫⁻ r, ENNReal.ofReal ((deriv g r)^2)) ≤ _ at h
  have hqnn : 0 ≤ᵐ[volume] (fun t => (deriv q t)^2) :=
    ae_of_all _ fun _ => sq_nonneg _
  have hgnn : 0 ≤ᵐ[volume] (fun r => (deriv g r)^2) :=
    ae_of_all _ fun _ => sq_nonneg _
  have hC : 0 ≤ 2 * Real.exp (R+|τ|) / (I.B-I.A) := by positivity [sub_pos.mpr hab]
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hgnn,
    ← ofReal_integral_eq_lintegral_ofReal hqi hqnn, ← ENNReal.ofReal_mul hC] at h
  have hb := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _))).1 h
  change (pairAmp (toEnergy c (scalarMonopoleSignedAmp c H I g))
    (toEnergy c (scalarMonopoleSignedAmp c H I g))).re ≤ _
  rw [scalarMonopoleSignedAmp_energy_eq c H I hg, Complex.ofReal_re]
  rw [show 2 * Real.exp (R+|τ|)/(I.B-I.A) * (∫ t, (deriv q t)^2) =
    2 * (Real.exp (R+|τ|)/(I.B-I.A) * (∫ t, (deriv q t)^2)) by ring] at hb
  linarith

end QG.Scalar.Laboratory
