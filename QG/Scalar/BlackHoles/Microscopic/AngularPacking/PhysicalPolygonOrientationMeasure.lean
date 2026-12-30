import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCentre
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Raw orientation and Cartesian volume on the fifteen free legs of
a centred ordered polygon. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Binding
open scoped Classical ENNReal InnerProductSpace Matrix Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonOrientationMeasure

open private asRotation asRotation_apply rotate_axis rotate_eq
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
open private vacancyFrameResidual vacancyFrameResidual_ne_zero_iff vacancyAxes vacancyAxes_proper
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private sphereMap sphereMap_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance

abbrev Space2 := EuclideanSpace ℝ (Fin 2)
abbrev Circle := Metric.sphere (0 : Space2) 1
abbrev Positive := Ioi (0 : ℝ)
abbrev Tail := Fin 13 → Space3
abbrev FreeLegs := PhysicalPolygonCentre.FreeLegs

def circleSolid : Measure Circle := (volume : Measure Space2).toSphere

local instance : IsFiniteMeasure circleSolid := inferInstanceAs
  (IsFiniteMeasure (volume : Measure Space2).toSphere)

local instance : IsFiniteMeasure solid := inferInstanceAs
  (IsFiniteMeasure (volume : Measure Space3).toSphere)

private theorem spinFrame_coe (g : VacancySO3) : spinFrame g.val :=
  let h := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h.1, h.2⟩

private def rotation (g : VacancySO3) : VacancyRotation := asRotation g.val (spinFrame_coe g)

private theorem rotation_apply (g : VacancySO3) (x : Space3) :
    (rotation g).val x = rotate g.val x := rfl

private theorem rotate_mul (g h : VacancySO3) (u : Space3) :
    rotate (g * h).val u = rotate g.val (rotate h.val u) := by
  simp only [rotate_eq]
  change (g.val * h.val).toEuclideanLin u = _
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem continuous_rotate : Continuous (fun p : Mat3 × Space3 => rotate p.1 p.2) := by
  unfold rotate Matrix.mulVec dotProduct
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ => by fun_prop

private theorem right_haar (k : VacancySO3) :
    MeasurePreserving (· * k) vacancySO3Haar vacancySO3Haar := by
  let μ := vacancySO3Haar
  have hm : Measurable (fun g : VacancySO3 => g * k) := measurable_id.mul_const k
  refine ⟨hm, ?_⟩
  let ν := Measure.map (· * k) μ
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map (· * k)
  have h := Measure.haarMeasure_unique ν vacancySO3_univ
  change ν = ν univ • μ at h
  have hν : ν univ = 1 := by
    change Measure.map (· * k) vacancySO3Haar univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, vacancySO3Haar_univ]
  change ν = μ
  simpa only [hν, one_smul] using h

private theorem orbit_axis (n : Angle) : ∃ g : VacancySO3, rotate g.val (axis 0) = n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hn₀ : n.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  let W := ℝ ∙ n.val
  have hW : W ≠ ⊤ := by
    intro h
    have he : Module.finrank ℝ W = Module.finrank ℝ (⊤ : Submodule ℝ Space3) :=
      congrArg (fun U : Submodule ℝ Space3 => Module.finrank ℝ U) h
    rw [show Module.finrank ℝ W = 1 from finrank_span_singleton hn₀, finrank_top] at he
    simp [Space3] at he
  obtain ⟨v, hv⟩ : ∃ v : Space3, v ∉ W := by
    by_contra! h
    exact hW (top_unique fun v _ => h v)
  have hres : vacancyFrameResidual n.val v ≠ 0 := by
    rw [vacancyFrameResidual_ne_zero_iff hn₀, LinearIndependent.pair_iff' hn₀]
    intro a ha
    apply hv
    rw [← ha]
    exact Submodule.smul_mem W _ (Submodule.mem_span_singleton_self _)
  let a : VacancyProperFrame := ⟨vacancyAxes n.val v, vacancyAxes_proper hn₀ hres⟩
  refine ⟨a.matrix, ?_⟩
  ext i
  rw [rotate_axis]
  change NormedSpace.normalize n.val i = n.val i
  simp [NormedSpace.normalize, hn]

/-- The first column of probability Haar has the normalized solid-angle law. -/
theorem lintegral_solid_eq_haar {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ n : Angle, f n.val ∂solid) =
      solid univ * ∫⁻ g, f (rotate g.val (axis 0)) ∂vacancySO3Haar := by
  let F (g : VacancySO3) (n : Angle) := f (rotate g.val n.val)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (continuous_rotate.measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)))
  have h₁ (g : VacancySO3) :
      (∫⁻ n, F g n ∂solid) = ∫⁻ n : Angle, f n.val ∂solid :=
    (sphereMap_measurePreserving (rotation g).val
      (rotation g).val.measurePreserving).lintegral_comp (hf.comp measurable_subtype_coe)
  have h₂ (n : Angle) :
      (∫⁻ g, F g n ∂vacancySO3Haar) = ∫⁻ g : VacancySO3,
        f (rotate g.val (axis 0)) ∂vacancySO3Haar := by
    obtain ⟨h, hh⟩ := orbit_axis n
    have hfun : Measurable (fun g : VacancySO3 => f (rotate g.val (axis 0))) :=
      hf.comp (continuous_rotate.measurable.comp (measurable_subtype_coe.prodMk measurable_const))
    simpa only [F, rotate_mul, hh] using (right_haar h).lintegral_comp hfun
  calc
    _ = ∫⁻ g, ∫⁻ n, F g n ∂solid ∂vacancySO3Haar := by
      simp only [h₁, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ n, ∫⁻ g, F g n ∂vacancySO3Haar ∂solid :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by simp only [h₂, lintegral_const, mul_comm]

private theorem lintegral_euclidean_polar {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) =
      ∫⁻ r : Positive, ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (r.val • u.val) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
          ∂Measure.volumeIoiPow (n - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  let μ : Measure E := volume
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ E = n := by simp [E]
  rw [hd] at he
  let f' := fun z : Metric.sphere (0 : E) 1 × Positive => f (z.2.val • z.1.val)
  have hf' : Measurable f' :=
    hf.comp ((measurable_snd.subtype_val).smul (measurable_fst.subtype_val))
  calc
    (∫⁻ x, f x ∂volume) =
        ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
      exact (congrArg (fun τ : Measure E => ∫⁻ x, f x ∂τ)
        (restrict_compl_singleton (μ := μ) (0 : E))).symm
    _ = ∫⁻ z, f' z ∂μ.toSphere.prod (Measure.volumeIoiPow (n - 1)) :=
      ((he.symm e).lintegral_comp_emb e.symm.measurableEmbedding (fun x => f x.val)).symm
    _ = _ := lintegral_prod_symm' _ hf'

/-- Axial coordinate and the two Cartesian coordinates orthogonal to it. -/
def planePoint (a : ℝ) (v : Space2) : Space3 := WithLp.toLp 2 (Fin.cons a v.ofLp)

private def planePointEquiv : (ℝ × Space2) ≃ᵐ Space3 :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private theorem planePointEquiv_apply (z : ℝ × Space2) :
    planePointEquiv z = planePoint z.1 z.2 := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (z.1, z.2.ofLp) j.succ = z.2 j
    rw [← Fin.succAbove_zero]
    simp

private theorem planePoint_preserving : MeasurePreserving planePointEquiv :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _)).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 2))))

private theorem planePoint_measurable :
    Measurable (fun p : ℝ × Space2 => planePoint p.1 p.2) := by
  have h : (fun p : ℝ × Space2 => planePoint p.1 p.2) = planePointEquiv :=
    funext fun p => (planePointEquiv_apply p).symm
  rw [h]
  exact planePointEquiv.measurable

private def circleAxis : Space2 := EuclideanSpace.single 0 1

/-- A proper half-plane rotation carrying the second body axis to an azimuth. -/
private def azimuth (v : Circle) : VacancySO3 := by
  let A : Mat3 := ![![1, 0, 0], ![0, v.val 0, -v.val 1], ![0, v.val 1, v.val 0]]
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 = 1 := by
    have he : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hsq : ‖v.val‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    exact hsq
  refine ⟨A, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp [A]
    nlinarith

private theorem azimuth_axis (v : Circle) : rotate (azimuth v).val (axis 0) = axis 0 := by
  ext i
  rw [rotate_axis]
  fin_cases i <;> norm_num [azimuth, axis, PiLp.single_apply]

private theorem azimuth_planePoint (v : Circle) (a s : ℝ) :
    rotate (azimuth v).val (planePoint a (s • circleAxis)) = planePoint a (s • v.val) := by
  ext i
  change (∑ j : Fin 3, ((azimuth v).val i j) * planePoint a (s • circleAxis) j) = _
  have h0 (w : Space2) : planePoint a w 0 = a := rfl
  have h1 (w : Space2) : planePoint a w 1 = w 0 := by
    change Fin.cons (α := fun _ : Fin 3 => ℝ) a w.ofLp (0 : Fin 2).succ = w.ofLp 0
    rw [Fin.cons_succ]
  have h2 (w : Space2) : planePoint a w 2 = w 1 := by
    change Fin.cons (α := fun _ : Fin 3 => ℝ) a w.ofLp (1 : Fin 2).succ = w.ofLp 1
    rw [Fin.cons_succ]
  fin_cases i <;>
    simp [azimuth, Fin.sum_univ_three, h0, h1, h2, circleAxis, PiLp.smul_apply, mul_comm]

theorem solid_mass : solid univ = ENNReal.ofReal (4 * Real.pi) := by
  change (volume : Measure Space3).toSphere univ = _
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [Space3, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one,
    one_pow, one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem circleSolid_mass : circleSolid univ = ENNReal.ofReal (2 * Real.pi) := by
  unfold circleSolid
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one,
    one_pow, one_mul]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num)]

abbrev Axial := ℝ × Positive
abbrev Cylinder := Axial × Circle
abbrev axialMeasure : Measure Axial := (volume : Measure ℝ).prod (Measure.volumeIoiPow 1)
abbrev cylinderMeasure : Measure Cylinder := axialMeasure.prod circleSolid

private def cylinderPoint (p : Cylinder) : Space3 :=
  planePoint p.1.1 (p.1.2.val • p.2.val)

private def axialPoint (p : Axial) : Space3 :=
  planePoint p.1 (p.2.val • circleAxis)

@[fun_prop] private theorem cylinderPoint_measurable : Measurable cylinderPoint :=
  planePoint_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).subtype_val.smul measurable_snd.subtype_val))

@[fun_prop] private theorem axialPoint_measurable : Measurable axialPoint :=
  planePoint_measurable.comp (measurable_fst.prodMk
    (measurable_snd.subtype_val.smul measurable_const))

/-- The axial variable of a leg is Cartesian; its perpendicular plane
has ordinary two-dimensional polar radius and azimuth. -/
theorem lintegral_cylinder {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f v ∂volume) = ∫⁻ p, f (cylinderPoint p) ∂cylinderMeasure := by
  let F := fun z : ℝ × Space2 => f (planePoint z.1 z.2)
  let G := fun p : Cylinder => f (cylinderPoint p)
  have hF : Measurable F := hf.comp planePoint_measurable
  have hG : Measurable G := hf.comp cylinderPoint_measurable
  calc
    _ = ∫⁻ z, F z ∂((volume : Measure ℝ).prod (volume : Measure Space2)) := by
      change (∫⁻ z : Space3, f z ∂volume) = ∫⁻ z : ℝ × Space2, F z ∂volume
      simpa only [F, planePointEquiv_apply] using (planePoint_preserving.lintegral_comp hf).symm
    _ = ∫⁻ a : ℝ, ∫⁻ v : Space2, F (a, v) ∂volume ∂volume := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ a : ℝ, ∫⁻ s : Positive, ∫⁻ θ, G ((a, s), θ)
        ∂circleSolid ∂Measure.volumeIoiPow 1 ∂volume := by
      apply lintegral_congr
      intro a
      apply lintegral_euclidean_polar (n := 2)
      exact hF.comp (measurable_const.prodMk measurable_id)
    _ = ∫⁻ p, G p ∂cylinderMeasure := by
      rw [lintegral_prod G hG.aemeasurable]
      exact (lintegral_prod _ hG.lintegral_prod_right'.aemeasurable).symm

private def rotatedPair (r : ℝ) (q : Axial) (g : VacancySO3) : Space3 × Space3 :=
  (rotate g.val (r • axis 0), rotate g.val (axialPoint q))

private def rotatedCylinderPair (r : ℝ) (g : VacancySO3) (p : Cylinder) : Space3 × Space3 :=
  (rotate g.val (r • axis 0), rotate g.val (cylinderPoint p))

@[fun_prop] private theorem rotate_measurable :
    Measurable (Function.uncurry (fun g : VacancySO3 => rotate g.val)) :=
  continuous_rotate.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

@[fun_prop] private theorem rotatedPair_measurable :
    Measurable (fun z : ℝ × Axial × VacancySO3 => rotatedPair z.1 z.2.1 z.2.2) := by
  unfold rotatedPair
  apply Measurable.prodMk
  · exact rotate_measurable.comp (by fun_prop :
      Measurable (fun z : ℝ × Axial × VacancySO3 => (z.2.2, z.1 • axis 0)))
  · exact rotate_measurable.comp (by fun_prop :
      Measurable (fun z : ℝ × Axial × VacancySO3 => (z.2.2, axialPoint z.2.1)))

@[fun_prop] private theorem rotatedCylinderPair_measurable (r : ℝ) :
    Measurable (Function.uncurry (rotatedCylinderPair r)) := by
  unfold Function.uncurry rotatedCylinderPair
  apply Measurable.prodMk
  · exact rotate_measurable.comp (by fun_prop :
      Measurable (fun z : VacancySO3 × Cylinder => (z.1, r • axis 0)))
  · exact rotate_measurable.comp (by fun_prop :
      Measurable (fun z : VacancySO3 × Cylinder => (z.1, cylinderPoint z.2)))

private theorem lintegral_haar_azimuth (r : ℝ) {f : Space3 × Space3 → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, ∫⁻ p, f (rotatedCylinderPair r g p) ∂cylinderMeasure ∂vacancySO3Haar) =
      circleSolid univ * ∫⁻ q, ∫⁻ g, f (rotatedPair r q g) ∂vacancySO3Haar ∂axialMeasure := by
  let G (q : Axial) (g : VacancySO3) := f (rotatedPair r q g)
  have hG : Measurable (Function.uncurry G) :=
    hf.comp (rotatedPair_measurable.comp (measurable_const.prodMk measurable_id))
  have haz (p : Cylinder) :
      (∫⁻ g, f (rotatedCylinderPair r g p) ∂vacancySO3Haar) = ∫⁻ g, G p.1 g ∂vacancySO3Haar := by
    have hg : Measurable (G p.1) := hG.comp (measurable_const.prodMk measurable_id)
    have ha : rotate (azimuth p.2).val (r • axis 0) = r • axis 0 := by
      rw [rotate_eq, map_smul, ← rotate_eq, azimuth_axis]
    simpa only [G, rotatedPair, rotatedCylinderPair, rotate_mul, ha, axialPoint, cylinderPoint,
      azimuth_planePoint] using (right_haar (azimuth p.2)).lintegral_comp hg
  calc
    _ = ∫⁻ p, ∫⁻ g, f (rotatedCylinderPair r g p) ∂vacancySO3Haar ∂cylinderMeasure :=
      lintegral_lintegral_swap (hf.comp (rotatedCylinderPair_measurable r)).aemeasurable
    _ = ∫⁻ p, ∫⁻ g, G p.1 g ∂vacancySO3Haar ∂cylinderMeasure := lintegral_congr haz
    _ = _ := by
      have hGc : Measurable (fun p : Cylinder => ∫⁻ g, G p.1 g ∂vacancySO3Haar) :=
        (hG.lintegral_prod_right (ν := vacancySO3Haar)).comp measurable_fst
      rw [lintegral_prod _ hGc.aemeasurable]
      simp only [lintegral_const]
      rw [lintegral_mul_const' _ _ (measure_ne_top circleSolid univ), mul_comm]

/-- The first two vectors in the raw chart have the spherical first radius,
Cartesian second axial coordinate, perpendicular radius, and probability Haar frame. -/
theorem lintegral_pair_oriented {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂((volume : Measure Space3).prod (volume : Measure Space3))) =
      (solid univ * circleSolid univ) *
        ∫⁻ r : Positive, ∫⁻ q, ∫⁻ g, f (rotatedPair r.val q g)
          ∂vacancySO3Haar ∂axialMeasure ∂Measure.volumeIoiPow 2 := by
  let F (u : Space3) := ∫⁻ v : Space3, f (u, v) ∂volume
  have hF : Measurable F := hf.lintegral_prod_right'
  have hsecond (r : Positive) (g : VacancySO3) :
      F (rotate g.val (r.val • axis 0)) =
        ∫⁻ p, f (rotatedCylinderPair r.val g p) ∂cylinderMeasure := by
    let H (v : Space3) := f (rotate g.val (r.val • axis 0), v)
    have hH : Measurable H := hf.comp (measurable_const.prodMk measurable_id)
    have hR : MeasurePreserving (rotation g).val volume volume :=
      (rotation g).val.measurePreserving
    have hHR : Measurable (H ∘ (rotation g).val) := hH.comp hR.measurable
    calc
      _ = ∫⁻ v, H ((rotation g).val v) ∂volume := (hR.lintegral_comp hH).symm
      _ = _ := lintegral_cylinder hHR
  have hr (r : Positive) :
      (∫⁻ u : Angle, F (r.val • u.val) ∂solid) =
        (solid univ * circleSolid univ) *
          ∫⁻ q, ∫⁻ g, f (rotatedPair r.val q g) ∂vacancySO3Haar ∂axialMeasure := by
    have hFr : Measurable (fun x : Space3 => F (r.val • x)) :=
      hF.comp (measurable_const_smul r.val)
    have he (g : VacancySO3) :
        F (r.val • rotate g.val (axis 0)) = F (rotate g.val (r.val • axis 0)) := by
      rw [rotate_eq, rotate_eq, map_smul]
    rw [lintegral_solid_eq_haar hFr]
    simp_rw [he, hsecond]
    rw [lintegral_haar_azimuth r.val hf, mul_assoc]
  rw [lintegral_prod _ hf.aemeasurable, lintegral_euclidean_polar (n := 3) hF]
  change (∫⁻ r : Positive, ∫⁻ u : Angle, F (r.val • u.val) ∂solid ∂Measure.volumeIoiPow 2) = _
  simp_rw [hr]
  exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top (measure_ne_top solid univ)
    (measure_ne_top circleSolid univ))

private def splitTwice (E : Type*) [MeasurableSpace E] (n : ℕ) :
    (Fin (n + 2) → E) ≃ᵐ E × E × (Fin n → E) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => E) 0).trans
    ((MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0))

private theorem splitTwice_apply {E : Type*} [MeasurableSpace E] {n : ℕ}
    (v : Fin (n + 2) → E) : splitTwice E n v = (v 0, v 1, fun j => v j.succ.succ) := by
  change (v 0, v ((0 : Fin (n + 2)).succAbove 0), fun j =>
    v ((0 : Fin (n + 2)).succAbove ((0 : Fin (n + 1)).succAbove j))) = _
  simp only [Fin.succAbove_zero]
  rfl

private def prependPair {E : Type*} {n : ℕ} (u v : E) (w : Fin n → E) : Fin (n + 2) → E :=
  Fin.cons u (Fin.cons v w)

private theorem splitTwice_symm_apply {E : Type*} [MeasurableSpace E] {n : ℕ}
    (p : E × E × (Fin n → E)) : (splitTwice E n).symm p = prependPair p.1 p.2.1 p.2.2 := by
  apply (splitTwice E n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitTwice_apply]
  rfl

private theorem splitTwice_preserving (E : Type*) [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (n : ℕ) : MeasurePreserving (splitTwice E n) :=
  ((MeasurePreserving.id (volume : Measure E)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) 0)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => E) 0)

private theorem volume_preserving_curry (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  symm
  rw [volume_pi]
  let C : Set (Set (Fin n → ℝ)) := Set.pi univ '' Set.pi univ (fun _ => {s | MeasurableSet s})
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    generateFrom_pi
  have h2C : IsPiSystem C := isPiSystem_pi
  have h3C : (volume : Measure (Fin n → ℝ)).FiniteSpanningSetsIn C :=
    MeasureTheory.Measure.FiniteSpanningSetsIn.pi (fun _ =>
      (volume : Measure ℝ).toFiniteSpanningSetsIn)
  apply Measure.pi_eq_generateFrom (C := fun _ => C) (fun _ => hC) (fun _ => h2C) (fun _ => h3C)
  intro s hs
  have hex (i : Fin m) : ∃ t : Fin n → Set ℝ, (∀ j, MeasurableSet (t j)) ∧ univ.pi t = s i := by
    obtain ⟨t, ht, he⟩ := hs i
    exact ⟨t, fun j => ht j (mem_univ j), he⟩
  choose t ht hts using hex
  have het : s = fun i => univ.pi (t i) := funext fun i => (hts i).symm
  subst s
  rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.pi countable_univ
    (fun j _ => MeasurableSet.pi countable_univ (fun k _ => ht j k)))]
  have he : (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) ⁻¹' (univ.pi (fun i => univ.pi (t i))) =
      univ.pi (fun p : Fin m × Fin n => t p.1 p.2) := by
    ext v
    simp only [mem_preimage, mem_univ_pi, MeasurableEquiv.coe_curry, Function.curry, Prod.forall]
  simp only [he, volume_pi_pi]
  rw [← Finset.univ_product_univ, Finset.prod_product]

private def tailEquiv : (Fin 39 → ℝ) ≃ᵐ Tail :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 39 => ℝ) (finProdFinEquiv (m := 13) (n := 3))).symm.trans
    (MeasurableEquiv.curry (Fin 13) (Fin 3) ℝ)).trans
      (MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private theorem tailEquiv_preserving : MeasurePreserving tailEquiv := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 39 => ℝ) (finProdFinEquiv (m := 13) (n := 3))
  have he : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ _
  have hLp : MeasurePreserving (MeasurableEquiv.piCongrRight (fun _ : Fin 13 =>
      MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) :=
    volume_preserving_pi (fun _ : Fin 13 => PiLp.volume_preserving_toLp (Fin 3))
  exact hLp.comp ((volume_preserving_curry 13 3).comp (he.symm e))

abbrev Body := ℝ × ℝ × Tail

/-- Real Cartesian coordinates of the two second-leg components followed by
the thirteen free three-vectors. -/
def splitBody : Shape41 ≃ᵐ Body :=
  (splitTwice ℝ 39).trans
    ((MeasurableEquiv.refl ℝ).prodCongr ((MeasurableEquiv.refl ℝ).prodCongr tailEquiv))

theorem splitBody_preserving : MeasurePreserving splitBody :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod tailEquiv_preserving)).comp
      (splitTwice_preserving ℝ 39)

theorem splitBody_apply (z : Shape41) : splitBody z =
    (z 0, z 1, fun j => WithLp.toLp 2 (fun k => z (PhysicalPolygonGauge.freeIndex j k))) := by
  unfold splitBody
  rw [MeasurableEquiv.trans_apply, splitTwice_apply]
  change (z 0, z 1, tailEquiv (fun j => z j.succ.succ)) = _
  congr 2
  funext j
  apply WithLp.ofLp_injective 2
  funext k
  change z ((finProdFinEquiv (j, k)).succ.succ) = z (PhysicalPolygonGauge.freeIndex j k)
  congr 1
  apply Fin.ext
  change k.val + 3 * j.val + 1 + 1 = 2 + 3 * j.val + k.val
  omega

@[fun_prop] private theorem prependPair_measurable :
    Measurable (fun p : (Space3 × Space3) × Tail => prependPair p.1.1 p.1.2 p.2) := by
  have h := (splitTwice Space3 13).symm.measurable.comp
    (MeasurableEquiv.prodAssoc.measurable :
      Measurable (MeasurableEquiv.prodAssoc : (Space3 × Space3) × Tail ≃ᵐ Space3 × Space3 × Tail))
  convert h using 1
  funext p
  rw [Function.comp_apply, splitTwice_symm_apply]
  rfl

private def absoluteLegs (r : ℝ) (b : Body) (g : VacancySO3) : FreeLegs :=
  prependPair (rotate g.val (r • axis 0)) (rotate g.val (planePoint b.1 (b.2.1 • circleAxis)))
    (fun j => rotate g.val (b.2.2 j))

@[fun_prop] private theorem absoluteLegs_measurable :
    Measurable (fun z : ℝ × Body × VacancySO3 => absoluteLegs z.1 z.2.1 z.2.2) := by
  have ht (j : Fin 13) : Measurable (fun z : ℝ × Body × VacancySO3 =>
      rotate z.2.2.val (z.2.1.2.2 j)) := rotate_measurable.comp
        (measurable_snd.snd.prodMk ((measurable_pi_apply j).comp measurable_snd.fst.snd.snd))
  have ha : Measurable (fun z : ℝ × Body × VacancySO3 => rotate z.2.2.val (z.1 • axis 0)) :=
    rotate_measurable.comp (measurable_snd.snd.prodMk (measurable_fst.smul measurable_const))
  have hb : Measurable (fun z : ℝ × Body × VacancySO3 =>
      rotate z.2.2.val (planePoint z.2.1.1 (z.2.1.2.1 • circleAxis))) := by
    have hp : Measurable (fun z : ℝ × Body × VacancySO3 =>
        planePoint z.2.1.1 (z.2.1.2.1 • circleAxis)) :=
      planePoint_measurable.comp
        (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.fst.smul measurable_const))
    exact rotate_measurable.comp (measurable_snd.snd.prodMk hp)
  exact prependPair_measurable.comp ((ha.prodMk hb).prodMk (measurable_pi_iff.mpr ht))

/-- The absolute radius of either spherical factor becomes ordinary
Lebesgue measure with its radial weight. -/
private theorem lintegral_radial (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r : Positive, f r.val ∂Measure.volumeIoiPow d) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d) * f r ∂volume := by
  unfold Measure.volumeIoiPow
  have hw : Measurable (fun r : Positive => ENNReal.ofReal (r.val ^ d)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  have hf' : Measurable (fun r : Positive => f r.val) := hf.comp measurable_subtype_coe
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf']
  exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ d) * f r)

private theorem lintegral_axial_weight {f : Body → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q : Axial, ∫⁻ w : Tail, f (q.1, q.2.val, w) ∂volume ∂axialMeasure) =
      ∫⁻ b : Body, ENNReal.ofReal b.2.1 * f b ∂volume := by
  let F (a : ℝ) (s : ℝ) := ∫⁻ w : Tail, f (a, s, w) ∂volume
  have hF : Measurable (Function.uncurry F) :=
    (hf.comp (MeasurableEquiv.prodAssoc.measurable :
      Measurable (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Tail ≃ᵐ Body))).lintegral_prod_right'
  have hA : Measurable (fun q : Axial => F q.1 q.2.val) :=
    hF.comp (measurable_fst.prodMk measurable_snd.subtype_val)
  have hW : Measurable (fun b : Body => ENNReal.ofReal b.2.1 * f b) :=
    (ENNReal.measurable_ofReal.comp measurable_snd.fst).mul hf
  have hW' (a : ℝ) : Measurable (fun p : ℝ × Tail => ENNReal.ofReal p.1 * f (a, p)) :=
    hW.comp (measurable_const.prodMk measurable_id)
  change _ = ∫⁻ b, ENNReal.ofReal b.2.1 * f b
    ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure Tail)))
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hW.aemeasurable]
  apply lintegral_congr
  intro a
  rw [lintegral_prod _ (hW' a).aemeasurable]
  have hf_a (s : ℝ) : Measurable (fun w : Tail => f (a, s, w)) :=
    hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  simp_rw [lintegral_const_mul _ (hf_a _)]
  have hFa : Measurable (F a) := hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_radial 1 hFa]
  simp only [pow_one]
  apply setLIntegral_eq_of_support_subset
  intro s hs
  by_contra! hn
  apply hs
  change ENNReal.ofReal s * F a s = 0
  rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn), zero_mul]

private theorem lintegral_raw_cartesian {f : FreeLegs → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂volume) =
      (solid univ * circleSolid univ) *
        ∫⁻ r : Positive, ∫⁻ b : Body, ENNReal.ofReal b.2.1 *
          (∫⁻ g, f (absoluteLegs r.val b g) ∂vacancySO3Haar) ∂volume ∂Measure.volumeIoiPow 2 := by
  let e : (Space3 × Space3) × Tail ≃ᵐ FreeLegs :=
    MeasurableEquiv.prodAssoc.trans (splitTwice Space3 13).symm
  have he : MeasurePreserving e :=
    ((splitTwice_preserving Space3 13).symm _).comp volume_preserving_prodAssoc
  let F (p : Space3 × Space3) := ∫⁻ w : Tail, f (prependPair p.1 p.2 w) ∂volume
  have hFp : Measurable (fun z : (Space3 × Space3) × Tail =>
      f (prependPair z.1.1 z.1.2 z.2)) := hf.comp prependPair_measurable
  have hF : Measurable F := hFp.lintegral_prod_right'
  have htail (r : Positive) (a : Axial) (g : VacancySO3) :
      F (rotatedPair r.val a g) =
        ∫⁻ w, f (absoluteLegs r.val (a.1, a.2.val, w) g) ∂volume := by
    have h : Measurable (fun w : Tail => f (prependPair
        (rotatedPair r.val a g).1 (rotatedPair r.val a g).2 w)) :=
      hFp.comp (measurable_const.prodMk measurable_id)
    exact ((vacancyShellIsometry_measurePreserving (rotation g).val 13).lintegral_comp h).symm
  have hc (r : Positive) :
      (∫⁻ a, ∫⁻ g, F (rotatedPair r.val a g) ∂vacancySO3Haar ∂axialMeasure) =
        ∫⁻ b : Body, ENNReal.ofReal b.2.1 *
          (∫⁻ g, f (absoluteLegs r.val b g) ∂vacancySO3Haar) ∂volume := by
    have hG : Measurable (fun p : Body × VacancySO3 => f (absoluteLegs r.val p.1 p.2)) :=
      hf.comp (absoluteLegs_measurable.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_axial_weight hG.lintegral_prod_right']
    apply lintegral_congr
    intro a
    simp_rw [htail]
    have hGa : Measurable (fun p : VacancySO3 × Tail =>
        f (absoluteLegs r.val (a.1, a.2.val, p.2) p.1)) :=
      hG.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
    exact lintegral_lintegral_swap hGa.aemeasurable
  calc
    _ = ∫⁻ p : (Space3 × Space3) × Tail, f (prependPair p.1.1 p.1.2 p.2) ∂volume := by
      have h (p : (Space3 × Space3) × Tail) : e p = prependPair p.1.1 p.1.2 p.2 := by
        unfold e
        rw [MeasurableEquiv.trans_apply, splitTwice_symm_apply]
        rfl
      simpa only [h] using (he.lintegral_comp hf).symm
    _ = ∫⁻ p, F p ∂((volume : Measure Space3).prod (volume : Measure Space3)) :=
      lintegral_prod _ hFp.aemeasurable
    _ = _ := by rw [lintegral_pair_oriented hF]; simp_rw [hc]

open private vec vec_coord from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge

/-- Frame, absolute first-leg radius, and the dimensionless 41 shape coordinates. -/
abbrev RawInput := VacancySO3 × ℝ × Shape41

/-- The fifteen Cartesian legs. The closing sixteenth leg is determined by their sum. -/
def rawLegs (a : RawInput) : FreeLegs :=
  fun j => a.2.1 • rotate a.1.val (PhysicalPolygonGauge.head a.2.2 j)

theorem rawLegs_normalized (g : VacancySO3) (t : ℝ) (z : Shape41) (j : Fin 15) :
    rawLegs (g, t, z) j = (t * PhysicalPolygonGauge.perimeter z) •
      rotate g.val (PhysicalPolygonGauge.normalize z j.castSucc) := by
  have hp : PhysicalPolygonGauge.perimeter z ≠ 0 := (PhysicalPolygonGauge.perimeter_pos z).ne'
  simp only [rawLegs, PhysicalPolygonGauge.normalize, Pi.smul_apply, PhysicalPolygonGauge.raw,
    Fin.snoc_castSucc, rotate_eq, map_smul, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]

theorem rawLegs_measurable : Measurable rawLegs := by
  have hh (j : Fin 15) : Measurable (fun a : RawInput => PhysicalPolygonGauge.head a.2.2 j) := by
    have he : (fun a : RawInput => PhysicalPolygonGauge.head a.2.2 j) =
        (fun a : RawInput => PhysicalPolygonGauge.raw a.2.2 j.castSucc) := by
      funext a
      rw [PhysicalPolygonGauge.raw, Fin.snoc_castSucc]
    rw [he]
    exact ((continuous_apply j.castSucc).comp (PhysicalPolygonGauge.contDiff_raw 0).continuous).measurable.comp
      measurable_snd.snd
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_snd.fst.smul (rotate_measurable.comp (measurable_fst.prodMk (hh j)))

private theorem rawLegs_eq_absolute (g : VacancySO3) (t : ℝ) (z : Shape41) :
    rawLegs (g, t, z) = absoluteLegs t (t • splitBody z) g := by
  have haxis : vec 1 0 0 = axis 0 := by
    ext i
    fin_cases i <;> norm_num [vec_coord, axis, PiLp.single_apply]
  have hplane : planePoint (t * z 0) ((t * z 1) • circleAxis) = t • vec (z 0) (z 1) 0 := by
    ext i
    fin_cases i
    · rfl
    · change (t * z 1) * circleAxis 0 = t * z 1
      norm_num [circleAxis, PiLp.single_apply]
    · change (t * z 1) * circleAxis 1 = t * 0
      norm_num [circleAxis, PiLp.single_apply]
  rw [show t • splitBody z =
      (t * z 0, t * z 1, fun j => t • WithLp.toLp 2 (fun k => z (PhysicalPolygonGauge.freeIndex j k))) by
        rw [splitBody_apply]; rfl]
  funext j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) j
  · change t • rotate g.val (vec 1 0 0) = rotate g.val (t • axis 0)
    rw [haxis, rotate_eq, rotate_eq, map_smul]
  · change t • rotate g.val (vec (z 0) (z 1) 0) =
      rotate g.val (planePoint (t * z 0) ((t * z 1) • circleAxis))
    rw [hplane, rotate_eq, rotate_eq, map_smul]
  · change t • rotate g.val _ = rotate g.val (t • _)
    rw [rotate_eq, rotate_eq, map_smul]
    simp only [PhysicalPolygonGauge.head, Fin.cons_succ]

private theorem splitBody_smul (t : ℝ) (z : Shape41) : splitBody (t • z) = t • splitBody z := by
  rw [splitBody_apply, splitBody_apply]
  rfl

private theorem lintegral_body_dilation {t : ℝ} (ht : 0 < t) {f : Body → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ b, f b ∂volume) = ENNReal.ofReal (t ^ 41) * ∫⁻ b : Body, f (t • b) ∂volume := by
  have hf' : Measurable (fun b : Body => f (t • b)) := hf.comp (measurable_const_smul t)
  have hfs : Measurable (fun z : Shape41 => f (splitBody z)) := hf.comp splitBody.measurable
  rw [← splitBody_preserving.lintegral_comp hf, ← splitBody_preserving.lintegral_comp hf']
  simp_rw [← splitBody_smul]
  have he : (∫⁻ z : Shape41, f (splitBody (t • z)) ∂volume) =
      ENNReal.ofReal ((t ^ 41)⁻¹) * ∫⁻ z : Shape41, f (splitBody z) ∂volume := by
    rw [← lintegral_map hfs (measurable_const_smul t), Measure.map_addHaar_smul volume ht.ne',
      Module.finrank_pi, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos ht _)),
      lintegral_smul_measure, smul_eq_mul]
  rw [he, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht.le _),
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), ENNReal.ofReal_one, one_mul]

/-- The shape multiplier from the perpendicular polar Jacobian, with
the solid-angle and azimuth masses included for probability Haar. -/
def orientationDensity (z : Shape41) : ℝ := 8 * Real.pi ^ 2 * z 1

theorem orientationDensity_pos {z : Shape41} (h : 0 < z 1) : 0 < orientationDensity z := by
  unfold orientationDensity
  positivity

theorem perpendicular_pos {z : Shape41} (hz : z ∈ PhysicalPolygonGauge.patch) : 0 < z 1 := by
  have h := (PhysicalPolygonGauge.patch_regular hz).1.2.2.2.2.1
  change 0 < (PhysicalPolygonGauge.perimeter z)⁻¹ * z 1 at h
  by_contra! hn
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (PhysicalPolygonGauge.perimeter_pos z).le) hn)) h

private theorem angle_mass : solid univ * circleSolid univ = ENNReal.ofReal (8 * Real.pi ^ 2) := by
  rw [solid_mass, circleSolid_mass, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem lintegral_dimensionless {t : ℝ} (ht : 0 < t) {f : FreeLegs → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ b : Body, ENNReal.ofReal b.2.1 * ∫⁻ g, f (absoluteLegs t b g) ∂vacancySO3Haar ∂volume) =
      ENNReal.ofReal (t ^ 42) *
        ∫⁻ z : Shape41, ENNReal.ofReal (z 1) * ∫⁻ g, f (rawLegs (g, t, z)) ∂vacancySO3Haar ∂volume := by
  let H (b : Body) (g : VacancySO3) := f (absoluteLegs t b g)
  have hH : Measurable (Function.uncurry H) :=
    hf.comp (absoluteLegs_measurable.comp (measurable_const.prodMk measurable_id))
  let F (b : Body) := ENNReal.ofReal b.2.1 * ∫⁻ g, H b g ∂vacancySO3Haar
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp measurable_snd.fst).mul
    hH.lintegral_prod_right
  have hbody : (∫⁻ b : Body, F (t • b) ∂volume) =
      ∫⁻ z : Shape41, F (t • splitBody z) ∂volume :=
    (splitBody_preserving.lintegral_comp (hF.comp (measurable_const_smul t))).symm
  change (∫⁻ b : Body, F b ∂volume) = _
  rw [lintegral_body_dilation ht hF, hbody]
  have h (z : Shape41) : F (t • splitBody z) =
      ENNReal.ofReal t * (ENNReal.ofReal (z 1) * ∫⁻ g, f (rawLegs (g, t, z)) ∂vacancySO3Haar) := by
    have hc : (t • splitBody z).2.1 = t * z 1 := by rw [splitBody_apply]; rfl
    unfold F H
    rw [hc, ENNReal.ofReal_mul ht.le, mul_assoc]
    simp_rw [← rawLegs_eq_absolute]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← pow_succ]

private theorem raw_weight (t : ℝ) (z : Shape41) (v : ℝ≥0∞) :
    ENNReal.ofReal (8 * Real.pi ^ 2) * (ENNReal.ofReal (t ^ 2) *
      (ENNReal.ofReal (t ^ 42) * (ENNReal.ofReal (z 1) * v))) =
        ENNReal.ofReal (orientationDensity z * t ^ 44) * v := by
  calc
    _ = (ENNReal.ofReal (8 * Real.pi ^ 2) * ENNReal.ofReal (t ^ 2) *
          ENNReal.ofReal (t ^ 42) * ENNReal.ofReal (z 1)) * v := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold orientationDensity
      ring

/-- Cartesian integration in the raw coordinates. The radial power is
two from the first sphere, two from the second leg's coordinates, one
from its perpendicular polar weight, and thirty-nine from the free vectors. -/
theorem lintegral_rawLegs {f : FreeLegs → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂volume) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : Shape41,
        ENNReal.ofReal (orientationDensity z * t ^ 44) *
          (∫⁻ g, f (rawLegs (g, t, z)) ∂vacancySO3Haar) ∂volume ∂volume := by
  let K (t : ℝ) := ∫⁻ b : Body, ENNReal.ofReal b.2.1 *
    (∫⁻ g, f (absoluteLegs t b g) ∂vacancySO3Haar) ∂volume
  have hK : Measurable K := by
    have h : Measurable (fun p : ℝ × Body => ∫⁻ g, f (absoluteLegs p.1 p.2 g) ∂vacancySO3Haar) :=
      (hf.comp (absoluteLegs_measurable.comp MeasurableEquiv.prodAssoc.measurable)).lintegral_prod_right'
    have h' : Measurable (fun p : ℝ × Body => ENNReal.ofReal p.2.2.1) :=
      ENNReal.measurable_ofReal.comp measurable_snd.snd.fst
    exact (h'.mul h).lintegral_prod_right'
  rw [lintegral_raw_cartesian hf, angle_mass]
  change ENNReal.ofReal (8 * Real.pi ^ 2) * (∫⁻ t : Positive, K t.val ∂Measure.volumeIoiPow 2) = _
  rw [lintegral_radial 2 hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [show K t = _ from lintegral_dimensionless ht hf]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  exact lintegral_congr fun g => raw_weight t z (f (rawLegs (g, t, z)))

/-- The weighted coordinate measure, using Haar probability on proper rotations.
The shape density vanishes off the positive-perpendicular side. -/
def rawMeasure : Measure RawInput :=
  (vacancySO3Haar.prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Shape41))).withDensity
    (fun a => ENNReal.ofReal (orientationDensity a.2.2 * a.2.1 ^ 44))

theorem rawMeasure_map : Measure.map rawLegs rawMeasure = volume := by
  apply Measure.ext_of_lintegral
  intro f hf
  let w (p : ℝ × Shape41) := ENNReal.ofReal (orientationDensity p.2 * p.1 ^ 44)
  let M := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Shape41)
  have hw : Measurable w := by unfold w orientationDensity; fun_prop
  have hw' : Measurable (fun a : RawInput => w a.2) := hw.comp measurable_snd
  have hF : Measurable (fun a : RawInput => f (rawLegs a)) := hf.comp rawLegs_measurable
  have hG : Measurable (fun a : RawInput => w a.2 * f (rawLegs a)) := (hw.comp measurable_snd).mul hF
  have hG' : Measurable (fun p : ℝ × Shape41 => ∫⁻ g, w p * f (rawLegs (g, p.1, p.2))
      ∂vacancySO3Haar) := (hG.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_map hf rawLegs_measurable, rawMeasure]
  change (∫⁻ a, f (rawLegs a) ∂(vacancySO3Haar.prod M).withDensity (fun a => w a.2)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw' hF]
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm' _ hG, lintegral_prod _ hG'.aemeasurable, lintegral_rawLegs hf]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro z
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Restrict to any measurable physical patch by pulling it back under
the very same raw forward map. -/
theorem rawMeasure_map_restrict {s : Set FreeLegs} (hs : MeasurableSet s) :
    Measure.map rawLegs (rawMeasure.restrict (rawLegs ⁻¹' s)) = volume.restrict s := by
  rw [← Measure.restrict_map rawLegs_measurable hs, rawMeasure_map]

/-- The mirrored raw patch uses the same proper frame and the same density. -/
def signedRawLegs (b : Bool) (a : RawInput) : FreeLegs := if b then -rawLegs a else rawLegs a

theorem signedRawLegs_measurable (b : Bool) : Measurable (signedRawLegs b) := by
  cases b
  · exact rawLegs_measurable
  · exact rawLegs_measurable.neg

theorem signedRawMeasure_map (b : Bool) : Measure.map (signedRawLegs b) rawMeasure = volume := by
  cases b
  · exact rawMeasure_map
  · change Measure.map ((fun x : FreeLegs => -x) ∘ rawLegs) rawMeasure = volume
    rw [← Measure.map_map measurable_neg rawLegs_measurable, rawMeasure_map]
    have h : MeasurePreserving (fun x : FreeLegs => -x) volume volume :=
      volume_preserving_pi (f := fun _ : Fin 15 => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    exact h.map_eq

theorem signedRawMeasure_map_restrict (b : Bool) {s : Set FreeLegs} (hs : MeasurableSet s) :
    Measure.map (signedRawLegs b) (rawMeasure.restrict (signedRawLegs b ⁻¹' s)) =
      volume.restrict s := by
  rw [← Measure.restrict_map (signedRawLegs_measurable b) hs, signedRawMeasure_map]

end QG.Scalar.Microscopic.PhysicalPolygonOrientationMeasure
