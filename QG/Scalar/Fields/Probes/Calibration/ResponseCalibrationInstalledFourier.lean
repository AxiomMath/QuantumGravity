import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPlane
import QG.Scalar.Geometry.Dirichlet.Fourier

/-! Exact angular Fourier pairing on a fixed section of the calibration row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private wickRemovedFourier_pair from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPlane

/-- The unitary inverse transform of one exterior leg. -/
def responseCalibrationInstalledInverseFourier (f : Space3 → ℂ) (b : Space3) : ℂ :=
  (fourierNormalization : ℂ) * regularRemovedFourier f (-b)

private theorem calibrationNormalization_sq_mul : fourierNormalization ^ 2 * (2 * Real.pi)^3 = 1 := by
  have hpos : 0 < 2 * Real.pi := by positivity
  unfold fourierNormalization
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_neg hpos.le]
  norm_num only [Real.rpow_ofNat]
  exact inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')

private theorem calibrationInverseFourier_shift (g : Space3 → ℂ) (d b : Space3) :
    responseCalibrationInstalledInverseFourier (fun k => g (k-d)) b =
      cis ⟪d,b⟫_ℝ * responseCalibrationInstalledInverseFourier g b := by
  unfold responseCalibrationInstalledInverseFourier regularRemovedFourier
  simp only [inner_neg_right, neg_neg]
  rw [← integral_add_right_eq_self (fun k : Space3 => cis ⟪k,b⟫_ℝ * g (k-d)) d]
  simp only [inner_add_left, add_sub_cancel_right]
  calc
    _ = (fourierNormalization : ℂ) *
        ∫ k : Space3, cis ⟪d,b⟫_ℝ * (cis ⟪k,b⟫_ℝ * g k) := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
    _ = _ := by rw [integral_const_mul]; ring

/-- With all five interior momenta frozen, the signed sum of those
momenta shifts the incoming exterior momentum. This is an integrable
Plancherel pairing of two exterior Fourier columns. -/
theorem responseCalibration_installedOutside_shiftPair
    {f g : Space3 → ℂ} (hf₁ : Integrable f) (hg₁ : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (d : Space3) :
    Integrable (fun b => conj (responseCalibrationInstalledInverseFourier f b) *
      (cis ⟪d,b⟫_ℝ * responseCalibrationInstalledInverseFourier g b)) ∧
    (∫ b, conj (responseCalibrationInstalledInverseFourier f b) *
      (cis ⟪d,b⟫_ℝ * responseCalibrationInstalledInverseFourier g b)) =
      ∫ k, conj (f k) * g (k-d) := by
  let G (k : Space3) := g (k-d)
  have hd := measurePreserving_add_right (volume : Measure Space3) (-d)
  have hG₁ : Integrable G := by
    simpa only [G, sub_eq_add_neg, Function.comp_def] using hd.integrable_comp_of_integrable hg₁
  have hG₂ : MemLp G 2 volume := by
    simpa only [G, sub_eq_add_neg, Function.comp_def] using hg₂.comp_measurePreserving hd
  have hF (b : Space3) : cis ⟪d,b⟫_ℝ * responseCalibrationInstalledInverseFourier g b =
      responseCalibrationInstalledInverseFourier G b := (calibrationInverseFourier_shift g d b).symm
  simp_rw [hF]
  have hN := Measure.measurePreserving_neg (volume : Measure Space3)
  have hf := (((regularRemovedFourier_plancherel hf₁ hf₂).1).comp_measurePreserving hN).const_mul
    (fourierNormalization : ℂ)
  have hg := (((regularRemovedFourier_plancherel hG₁ hG₂).1).comp_measurePreserving hN).const_mul
    (fourierNormalization : ℂ)
  refine ⟨hf.star.integrable_mul hg, ?_⟩
  have hnorm (b : Space3) : conj (responseCalibrationInstalledInverseFourier f b) * responseCalibrationInstalledInverseFourier G b =
      (fourierNormalization : ℂ)^2 *
        (conj (regularRemovedFourier f (-b)) * regularRemovedFourier G (-b)) := by
    unfold responseCalibrationInstalledInverseFourier
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hnorm]
  rw [integral_const_mul,
    integral_neg_eq_self (fun b => conj (regularRemovedFourier f b) * regularRemovedFourier G b) volume,
    wickRemovedFourier_pair hf₁ hG₁ hf₂ hG₂, ← mul_assoc, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, calibrationNormalization_sq_mul, Complex.ofReal_one, one_mul]

section MeasuredSections

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private theorem calibrationFourier_sections {f : X × Space3 → ℂ} (hfm : Measurable f)
    (hF : MemLp f 2 (μ.prod volume)) :
    ∀ᵐ x ∂μ, MemLp (fun k => f (x,k)) 2 volume := by
  filter_upwards [(hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

private theorem calibrationFourier_measured {f : X × Space3 → ℂ} (hfm : Measurable f)
    (hF : MemLp f 2 (μ.prod volume))
    (hL1 : ∀ᵐ x ∂μ, Integrable (fun k => f (x,k))) :
    MemLp (fun p : X × Space3 => responseCalibrationInstalledInverseFourier (fun k => f (p.1,k)) p.2)
      2 (μ.prod volume) := by
  let T (p : X × Space3) := responseCalibrationInstalledInverseFourier (fun k => f (p.1,k)) p.2
  have hPhase : Continuous (fun p : Space3 × Space3 => cis ⟪p.1,p.2⟫_ℝ) := by
    unfold cis
    fun_prop
  have hRaw : Measurable (fun p : (X × Space3) × Space3 => cis ⟪p.2,p.1.2⟫_ℝ * f (p.1.1,p.2)) :=
    (hPhase.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).mul
      (hfm.comp (measurable_fst.fst.prodMk measurable_snd))
  have hTm : Measurable T := by
    unfold T responseCalibrationInstalledInverseFourier regularRemovedFourier
    simp only [inner_neg_right, neg_neg]
    exact hRaw.stronglyMeasurable.integral_prod_right.measurable.const_mul _
  apply (memLp_two_iff_integrable_sq_norm hTm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hTm.aestronglyMeasurable.norm.pow 2)).mpr
  have he : ∀ᵐ x ∂μ, Integrable (fun b => ‖T (x,b)‖^2) ∧
      (∫ b, ‖T (x,b)‖^2) = ∫ k, ‖f (x,k)‖^2 := by
    filter_upwards [hL1, calibrationFourier_sections hfm hF] with x hx₁ hx₂
    let u (k : Space3) := f (x,k)
    obtain ⟨hP, hPnorm⟩ := regularRemovedFourier_plancherel hx₁ hx₂
    have hN := Measure.measurePreserving_neg (volume : Measure Space3)
    have hTm := (hP.comp_measurePreserving hN).const_mul (fourierNormalization : ℂ)
    refine ⟨hTm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0), ?_⟩
    change (∫ b, ‖(fourierNormalization : ℂ) * regularRemovedFourier u (-b)‖^2) =
      ∫ k, ‖u k‖^2
    have hpos : 0 ≤ fourierNormalization := by unfold fourierNormalization; positivity
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, mul_pow]
    rw [integral_const_mul, integral_neg_eq_self (fun b => ‖regularRemovedFourier u b‖^2) volume,
      hPnorm, ← mul_assoc, calibrationNormalization_sq_mul, one_mul]
  refine ⟨he.mono (fun _ hx => hx.1), ?_⟩
  exact (hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integral_prod_left.congr
    (he.mono fun x hx => by
      change (∫ k, ‖f (x,k)‖^2) = ∫ b, ‖‖T (x,b)‖^2‖
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx.2.symm)

/-- The normalized outside pairing also holds under integration over
the unchanged labels and all frozen momenta. Its position integrand
is absolutely integrable on the original base times position. -/
theorem responseCalibration_installedOutside_measuredShiftPair
    {f g : X × Space3 → ℂ} (hfm : Measurable f) (hgm : Measurable g)
    (hf₂ : MemLp f 2 (μ.prod volume)) (hg₂ : MemLp g 2 (μ.prod volume))
    (hf₁ : ∀ᵐ x ∂μ, Integrable (fun k => f (x,k)))
    (hg₁ : ∀ᵐ x ∂μ, Integrable (fun k => g (x,k)))
    {d : X → Space3} (hd : Measurable d) :
    let A (p : X × Space3) := conj (responseCalibrationInstalledInverseFourier
      (fun k => f (p.1,k)) p.2) *
        (cis ⟪d p.1,p.2⟫_ℝ * responseCalibrationInstalledInverseFourier (fun k => g (p.1,k)) p.2)
    Integrable A (μ.prod volume) ∧
      Integrable (fun p : X × Space3 => conj (f p) * g (p.1,p.2-d p.1)) (μ.prod volume) ∧
      (∫ b, ∫ x, A (x,b) ∂μ) = ∫ x, (∫ k, conj (f (x,k)) * g (x,k-d x)) ∂μ := by
  intro A
  have hF := calibrationFourier_measured hfm hf₂ hf₁
  have hG := calibrationFourier_measured hgm hg₂ hg₁
  have hPhase : Continuous (fun p : Space3 × Space3 => cis ⟪p.1,p.2⟫_ℝ) := by
    unfold cis
    fun_prop
  have hm := hPhase.measurable.comp ((hd.comp measurable_fst).prodMk measurable_snd)
  have hG' : MemLp (fun p : X × Space3 => cis ⟪d p.1,p.2⟫_ℝ *
      responseCalibrationInstalledInverseFourier (fun k => g (p.1,k)) p.2) 2 (μ.prod volume) := by
    refine hG.mono (hm.aestronglyMeasurable.mul hG.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul, show ‖cis ⟪d p.1,p.2⟫_ℝ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  have hA : Integrable A (μ.prod volume) := hF.star.integrable_mul hG'
  have hShift : MeasurePreserving (fun p : X × Space3 => (p.1,p.2-d p.1))
      (μ.prod volume) (μ.prod volume) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun x k => k-d x)
      (measurable_snd.sub (hd.comp measurable_fst))
    exact ae_of_all _ fun x => by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure Space3) (-d x)).map_eq
  refine ⟨hA, hf₂.star.integrable_mul (hg₂.comp_measurePreserving hShift), ?_⟩
  rw [← integral_prod_symm _ hA, integral_prod _ hA]
  apply integral_congr_ae
  filter_upwards [hf₁, hg₁, calibrationFourier_sections hfm hf₂,
    calibrationFourier_sections hgm hg₂] with x hf₁ hg₁ hf₂ hg₂
  exact (responseCalibration_installedOutside_shiftPair hf₁ hg₁ hf₂ hg₂ (d x)).2

private theorem calibrationInverseFourier_congr {u v : Space3 → ℂ} (h : u =ᵐ[volume] v) (b : Space3) :
    responseCalibrationInstalledInverseFourier u b = responseCalibrationInstalledInverseFourier v b := by
  unfold responseCalibrationInstalledInverseFourier regularRemovedFourier
  congr 1
  exact integral_congr_ae (h.mono fun _ hk => congrArg (fun z => _ * z) hk)

/-- Pair the original representatives of the measured profiles. Their
joint square-integrability supplies measurable representatives. -/
theorem responseCalibration_installedOutside_memLpShiftPair
    {f g : X × Space3 → ℂ}
    (hf₂ : MemLp f 2 (μ.prod volume)) (hg₂ : MemLp g 2 (μ.prod volume))
    (hf₁ : ∀ᵐ x ∂μ, Integrable (fun k => f (x,k)))
    (hg₁ : ∀ᵐ x ∂μ, Integrable (fun k => g (x,k)))
    {d : X → Space3} (hd : Measurable d) :
    let A (p : X × Space3) := conj (responseCalibrationInstalledInverseFourier
      (fun k => f (p.1,k)) p.2) *
        (cis ⟪d p.1,p.2⟫_ℝ * responseCalibrationInstalledInverseFourier (fun k => g (p.1,k)) p.2)
    Integrable A (μ.prod volume) ∧
      Integrable (fun p : X × Space3 => conj (f p) * g (p.1,p.2-d p.1)) (μ.prod volume) ∧
      (∫ b, ∫ x, A (x,b) ∂μ) = ∫ x, (∫ k, conj (f (x,k)) * g (x,k-d x)) ∂μ := by
  intro A
  obtain ⟨F, hFm, hf⟩ := hf₂.aestronglyMeasurable
  obtain ⟨G, hGm, hg⟩ := hg₂.aestronglyMeasurable
  have hfrow := ae_ae_of_ae_prod hf
  have hgrow := ae_ae_of_ae_prod hg
  have hF₁ : ∀ᵐ x ∂μ, Integrable (fun k => F (x,k)) := by
    filter_upwards [hf₁, hfrow] with x hi he
    exact hi.congr he
  have hG₁ : ∀ᵐ x ∂μ, Integrable (fun k => G (x,k)) := by
    filter_upwards [hg₁, hgrow] with x hi he
    exact hi.congr he
  obtain ⟨hA, hM, hEq⟩ := responseCalibration_installedOutside_measuredShiftPair
    hFm.measurable hGm.measurable (hf₂.ae_eq hf) (hg₂.ae_eq hg) hF₁ hG₁ hd
  let A' (p : X × Space3) := conj (responseCalibrationInstalledInverseFourier
      (fun k => F (p.1,k)) p.2) *
      (cis ⟪d p.1,p.2⟫_ℝ * responseCalibrationInstalledInverseFourier (fun k => G (p.1,k)) p.2)
  have he (b : Space3) : (fun x => A (x,b)) =ᵐ[μ] (fun x => A' (x,b)) := by
    filter_upwards [hfrow, hgrow] with x hfx hgx
    dsimp only [A, A']
    rw [calibrationInverseFourier_congr hfx b, calibrationInverseFourier_congr hgx b]
  have he' : A =ᵐ[μ.prod volume] A' := by
    have h : ∀ᵐ x ∂μ, ∀ b : Space3, A (x,b) = A' (x,b) := by
      filter_upwards [hfrow, hgrow] with x hfx hgx
      exact fun (b : Space3) => by
        dsimp only [A, A']
        rw [calibrationInverseFourier_congr hfx b, calibrationInverseFourier_congr hgx b]
    exact (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space3))).ae h |>.mono
      (fun z hz => hz z.2)
  have hShift : MeasurePreserving (fun p : X × Space3 => (p.1,p.2-d p.1))
      (μ.prod volume) (μ.prod volume) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun x k => k-d x)
      (measurable_snd.sub (hd.comp measurable_fst))
    exact ae_of_all _ fun x => by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure Space3) (-d x)).map_eq
  have hM' : (fun p : X × Space3 => conj (f p) * g (p.1,p.2-d p.1)) =ᵐ[μ.prod volume]
      fun p => conj (F p) * G (p.1,p.2-d p.1) := by
    filter_upwards [hf, hShift.quasiMeasurePreserving.ae hg] with p hf hg
    rw [hf, hg]
  refine ⟨hA.congr he'.symm, hM.congr hM'.symm, ?_⟩
  calc
    _ = ∫ b, ∫ x, A' (x,b) ∂μ := integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (he b))
    _ = _ := hEq.trans (integral_congr_ae ((ae_ae_of_ae_prod hM').mono fun x hx =>
      (integral_congr_ae hx).symm))

end MeasuredSections

end QG.Scalar.Fields
