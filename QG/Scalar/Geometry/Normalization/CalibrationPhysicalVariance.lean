import QG.Scalar.Geometry.Normalization.CalibrationPhysicalGaussianMean
import QG.Scalar.Geometry.Normalization.CalibrationStoneVariance

/-! Spectral covariance of the finite physical preparation at entrance. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition PriorGaussian

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 768

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ} {S : Tangent}

/-- The discrepancy in root second moments is bounded by the Wick budget
on the actual finite Gaussian columns in the dilated cut coordinates. -/
theorem calibration_centeredPhysical_root_moment (w : Field x) (E : Shear c) (F : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b) (D : Difference p n S)
    (ρ : State x.H) {L : ℝ} (hL : 0 < L)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) :
    let μ := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
    let d := shift (dilate L f)
    |Real.sqrt (∫ z, z ^ 2 ∂μ) - Real.sqrt (gaussian p n S f)| ≤
      Real.sqrt (((-1 / c.hbar : ℝ) ^ 2) * wickSecondBudget (E.form d) b
        (whiteCovarianceBound D L)) := by
  intro μ d
  let g := dilate L f
  let σ := calibrationTransport x.J ρ
  let U (t : ℝ) := F.displacement (t • g)
  let W (t : ℝ) := w.W (t • g)
  let V (t : ℝ) := (E.form (t • d)).action F b (-1 / c.hbar)
  let ν := QG.Witness.stateLaw ρ (w.freeΦ g)
  have hg := dilate_valid hL hf
  have hd : x.F.D = F.displacement := by unfold Realized.F; rw [hx]; rfl
  have hU : Stone (w.freeΦ g) U := by simpa only [U, ← hd] using w.ordinary g hg
  have hW : Stone (w.Φ g) W := w.physical g hg
  have hρF (u : Amp) (hu : Amplitude u) :
      ρ.read (unitaryOp (F.displacement (dilate L u))) =
        Complex.exp (-(gaussian p n S u / 2 : ℝ) : ℂ) := by rw [← hd]; exact hρ u hu
  have hWU (t : ℝ) (z : x.H.E) : W t (x.J z) = x.J (U t (V t z)) := by
    have ht : Amplitude (t • g) := amplitude_smul (t : ℂ) hg
    dsimp only [W, U, V]
    have hshift : shift (t • g) = t • d := shift_smul t hg
    rw [Fields.field_action x E F b hx w ht, Shear.W_apply, hshift]
    rfl
  have hn : ν = gaussianReal 0 (gaussian p n S f).toNNReal :=
    ordinary_law_of_prior_characteristic w D ρ hL hρ hf
  have hG : 0 ≤ gaussian p n S f := by unfold gaussian; positivity
  have hOrdLp : MemLp id 2 ν := by rw [hn]; exact memLp_id_gaussianReal 2
  have hOrd : ∫ z, z ^ 2 ∂ν = gaussian p n S f := by
    rw [hn]
    have he := variance_fun_id_gaussianReal (μ := 0) (v := (gaussian p n S f).toNNReal)
    have hm : AEMeasurable (fun u : ℝ => u) (gaussianReal 0 (gaussian p n S f).toNNReal) :=
      measurable_id.aemeasurable
    rw [variance_eq_integral hm, integral_id_gaussianReal,
      Real.coe_toNNReal _ hG] at he
    simpa only [sub_zero] using he
  have hPhysLp := (calibration_centeredPhysicalMean w E F b hx D ρ hL hρ hf).1
  rw [← hOrd]
  refine state_stone_increment_compare ρ σ x.J (fun _ => rfl) (w.freeΦ g) (w.Φ g)
    U W hU hW hOrdLp hPhysLp ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [continuous_abs.continuousAt (x := (0 : ℝ)).tendsto.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 from by norm_num))] with t ht
    exact ht.le
  filter_upwards [hsmall] with t ht
  simp_rw [hWU, x.J.symm_apply_apply, ← map_sub (U t), (U t).norm_map]
  exact (white_prior_shearRay E F D ρ hL b hρF d (-1 / c.hbar) ht).1

end QG.Scalar.Geometry
