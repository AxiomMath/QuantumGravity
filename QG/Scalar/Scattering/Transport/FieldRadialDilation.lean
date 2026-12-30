import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
import QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient

/-! Oscillatory decay under simultaneous momentum dilation and log-mass translation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

abbrev FieldRadialDouble (n : ℕ) := (Space3 × Shell (2+n)) × ℝ × ℝ

def fieldRadialScale {n : ℕ} (r : ℝ) (z : FieldRadialDouble n) : FieldRadialDouble n :=
  ((r • z.1.1, z.1.2), z.2.1 + Real.log r, z.2.2 + Real.log r)

private abbrev RadialFibre (n : ℕ) := Shell (2+n) × ℝ × ℝ

private abbrev radialFibreMeasure (n : ℕ) : Measure (RadialFibre n) :=
  (occupationRestMeasure n).prod (volume : Measure (ℝ × ℝ))

private def radialLogShift (P : Space3) : ℝ × ℝ :=
  (Real.log ‖P‖, Real.log ‖P‖)

private theorem radialLogShift_measurable : Measurable radialLogShift := by
  exact (Real.measurable_log.comp continuous_norm.measurable).prodMk
    (Real.measurable_log.comp continuous_norm.measurable)

private def radialShear (n : ℕ) : FieldRadialDouble n ≃ᵐ FieldRadialDouble n where
  toFun z := (z.1, z.2 + radialLogShift z.1.1)
  invFun z := (z.1, z.2 - radialLogShift z.1.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk
    (measurable_snd.add (radialLogShift_measurable.comp measurable_fst.fst))
  measurable_invFun := measurable_fst.prodMk
    (measurable_snd.sub (radialLogShift_measurable.comp measurable_fst.fst))

private theorem radialShear_preserving (n : ℕ) :
    MeasurePreserving (radialShear n) ((reserveBaseMeasure n).prod volume)
      ((reserveBaseMeasure n).prod volume) := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  exact (MeasurePreserving.id (reserveBaseMeasure n)).skew_product
    (measurable_snd.add (radialLogShift_measurable.comp measurable_fst.fst))
    (.of_forall fun z => (measurePreserving_add_right volume (radialLogShift z.1)).map_eq)

private def radialChart (n : ℕ) : Shell 1 × RadialFibre n ≃ᵐ FieldRadialDouble n :=
  ((MeasurableEquiv.funUnique (Fin 1) Space3).prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.prodAssoc.symm.trans (radialShear n))

private theorem radialChart_preserving (n : ℕ) :
    MeasurePreserving (radialChart n) ((volume : Measure (Shell 1)).prod (radialFibreMeasure n))
      ((reserveBaseMeasure n).prod volume) := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  exact (radialShear_preserving n).comp
    (((measurePreserving_prodAssoc (volume : Measure Space3) (occupationRestMeasure n)
      (volume : Measure (ℝ × ℝ))).symm MeasurableEquiv.prodAssoc).comp
      ((volume_preserving_funUnique (Fin 1) Space3).prod
        (MeasurePreserving.id (radialFibreMeasure n))))

private theorem radialChart_scale {n : ℕ} (k : Shell 1) (y : RadialFibre n) {r : ℝ}
    (hr : 0 < r) (hk : k 0 ≠ 0) :
    radialChart n (r • k, y) = fieldRadialScale r (radialChart n (k, y)) := by
  have hlog : Real.log ‖r • k 0‖ = Real.log r + Real.log ‖k 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hk)]
  change ((r • k 0, y.1), y.2.1 + Real.log ‖r • k 0‖, y.2.2 + Real.log ‖r • k 0‖) =
    ((r • k 0, y.1), (y.2.1 + Real.log ‖k 0‖) + Real.log r,
      (y.2.2 + Real.log ‖k 0‖) + Real.log r)
  rw [hlog, add_comm (Real.log r), ← add_assoc, ← add_assoc]

/-- A measurable phase homogeneous under `fieldRadialScale` and escaping almost
everywhere gives decay against any integrable amplitude on the double radial space. -/
theorem field_radial_dilation {ι : Type} {n : ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → FieldRadialDouble n → ℝ) (he : ∀ t, Measurable (e t))
    (hd : ∀ t (r : ℝ), 0 < r → ∀ z, e t (fieldRadialScale r z) = r * e t z)
    (ht : ∀ᵐ z ∂(reserveBaseMeasure n).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun t => e t z) l (cocompact ℝ))
    {f : FieldRadialDouble n → ℂ} (hf : Integrable f ((reserveBaseMeasure n).prod (volume : Measure (ℝ × ℝ)))) :
    Tendsto (fun t => ∫ z, cis (e t z) * f z ∂(reserveBaseMeasure n).prod (volume : Measure (ℝ × ℝ)))
      l (𝓝 0) := by
  classical
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let ν := radialFibreMeasure n
  let C := radialChart n
  have hC := radialChart_preserving n
  let A (p : Shell 1 × RadialFibre n) := f (C p)
  have hA : Integrable A ((volume : Measure (Shell 1)).prod ν) :=
    (hC.integrable_comp_emb C.measurableEmbedding).2 hf
  let E (t : ι) (p : Shell 1 × RadialFibre n) := if p.1 0 = 0 then 0 else e t (C p)
  have hE (t : ι) : Measurable (E t) :=
    Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
      measurable_const) measurable_const ((he t).comp C.measurable)
  have hzero : ∀ᵐ k : Shell 1 ∂volume, k 0 ≠ 0 :=
    (volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.ae
      (Measure.ae_ne (volume : Measure Space3) (0 : Space3))
  have hEscape : ∀ᵐ y ∂ν, ∀ᵐ k : Shell 1 ∂volume,
      Tendsto (fun t => e t (C (k, y))) l (cocompact ℝ) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hC.quasiMeasurePreserving.ae ht))
  have hFibre : ∀ᵐ y ∂ν,
      Tendsto (fun t => ∫ k : Shell 1, cis (E t (k, y)) * A (k, y)) l (𝓝 0) := by
    filter_upwards [hA.prod_left_ae, hEscape] with y hy hyEscape
    refine field_dilation (fun t k => E t (k, y))
      (fun t => (hE t).comp (measurable_id.prodMk measurable_const)) ?_ ?_ hy
    · intro t r hr k
      by_cases hk : k 0 = 0
      · simp [E, Pi.smul_apply, hk]
      · have hrk : (r • k) 0 ≠ 0 := smul_ne_zero hr.ne' hk
        simp only [E, ite_eq_right hk, ite_eq_right hrk]
        rw [radialChart_scale k y hr hk]
        exact hd t r hr (C (k, y))
    · filter_upwards [hzero, hyEscape] with k hk hkt
      simpa only [E, ite_eq_right hk] using hkt
  let G (t : ι) (p : Shell 1 × RadialFibre n) := cis (E t p) * A p
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hG (t : ι) : Integrable (G t) ((volume : Measure (Shell 1)).prod ν) :=
    hA.bdd_mul (c := 1) (hcis.measurable.comp (hE t)).aestronglyMeasurable
      (.of_forall fun p => (Complex.norm_exp_I_mul_ofReal (E t p)).le)
  have hlim : Tendsto (fun t => ∫ y, (∫ k : Shell 1, G t (k, y)) ∂ν) l (𝓝 0) := by
    rw [← integral_zero (RadialFibre n) ℂ (μ := ν)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ∫ k : Shell 1, ‖A (k, y)‖)
      (.of_forall fun t => (hG t).integral_prod_right.aestronglyMeasurable)
      ?_ hA.integral_norm_prod_right hFibre
    refine .of_forall fun t => .of_forall fun y => ?_
    calc
      ‖∫ k : Shell 1, G t (k, y)‖ ≤ ∫ k : Shell 1, ‖G t (k, y)‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ k : Shell 1, ‖A (k, y)‖ := by
        simp only [G, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine hlim.congr fun t => ?_
  rw [← integral_prod_symm _ (hG t), ← hC.integral_comp' (fun z => cis (e t z) * f z)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hzero] with p hp
  simp only [G, E, ite_eq_right hp, A, C]

end QG.Scalar.Scattering
