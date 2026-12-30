import QG.Scalar.Geometry.CalibrationNative.NativeRadialRatio
import QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

/-! Smooth Fourier coordinates of the actual recentered, tapered and
spherically averaged mesh amplitude. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.NativeMeshSmooth
open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.FractionSymbol NativeAperture
open NativeRadialRatio (datum)
open private sphericalMean polar_sphere_L2 from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem sphericalMean_memLp {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (sphericalMean f) 2 volume := by
  change MemLp (fun k : Space3 => (∫ n : Angle, f (‖k‖ • (n : Space3)) ∂solid) /
    (4 * Real.pi : ℝ)) 2 volume
  simp only [div_eq_mul_inv]
  exact (sphericalIntegral_memLp hf).mul_const _

private def sphericalLift {f : Space3 → ℂ} (hf : MemLp f 2 volume) : FourierLp :=
  (sphericalMean_memLp hf).toLp (sphericalMean f)

private theorem sphericalLift_norm {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    ‖sphericalLift hf‖ ≤ lpNorm f 2 volume := by
  rw [sphericalLift, Lp.norm_toLp, toReal_eLpNorm]
  exact (polar_sphere_L2 hf).2

private theorem sphericalLift_ae {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    ⇑(sphericalLift hf) =ᵐ[volume] sphericalMean f :=
  (sphericalMean_memLp hf).coeFn_toLp

private theorem sphericalLift_add {f g : Space3 → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : sphericalLift (hf.add hg) = sphericalLift hf + sphericalLift hg := by
  apply Lp.ext
  filter_upwards [sphericalLift_ae (hf.add hg), sphericalLift_ae hf, sphericalLift_ae hg,
    Lp.coeFn_add (sphericalLift hf) (sphericalLift hg),
    (polar_sphere_L2 hf).1, (polar_sphere_L2 hg).1] with k hfg h₁ h₂ h₃ hfi hgi
  rw [hfg,h₃]
  simp only [Pi.add_apply,h₁,h₂,sphericalMean,integral_add hfi hgi,add_div]

private theorem sphericalLift_smul {f : Space3 → ℂ} (hf : MemLp f 2 volume) (c : ℂ) :
    sphericalLift (hf.const_smul c) = c • sphericalLift hf := by
  apply Lp.ext
  filter_upwards [sphericalLift_ae (hf.const_smul c),
    sphericalLift_ae hf, Lp.coeFn_smul c (sphericalLift hf)] with k h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [Pi.smul_apply, h₂, sphericalMean, smul_eq_mul]
  rw [integral_const_mul, mul_div_assoc]

private theorem sphericalLift_congr {f g : Space3 → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (h : f =ᵐ[volume] g) : sphericalLift hf = sphericalLift hg := by
  have hdiff : lpNorm (f + (-1 : ℂ) • g) 2 volume = 0 := by
    have hz : f + (-1 : ℂ) • g =ᵐ[volume] (0 : Space3 → ℂ) := by
      filter_upwards [h] with k hk
      simp [hk]
    rw [show lpNorm (f + (-1 : ℂ) • g) 2 volume = lpNorm (0 : Space3 → ℂ) 2 volume from
      congrArg ENNReal.toReal (eLpNorm_congr_ae hz), lpNorm_zero]
  have hzero := norm_le_zero_iff.mp
    ((sphericalLift_norm (hf.add (hg.const_smul (-1 : ℂ)))).trans_eq hdiff)
  rw [sphericalLift_add hf (hg.const_smul (-1 : ℂ)), sphericalLift_smul hg,
    neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

/-- The exact Lebesgue spherical mean descends to a contraction on L². -/
private def sphericalOperator : FourierLp →L[ℂ] FourierLp :=
  LinearMap.mkContinuous
    { toFun := fun u => sphericalLift (Lp.memLp u)
      map_add' := fun u v => (sphericalLift_congr _ _ (Lp.coeFn_add u v)).trans
        (sphericalLift_add (Lp.memLp u) (Lp.memLp v))
      map_smul' := fun c u => (sphericalLift_congr _ _ (Lp.coeFn_smul c u)).trans
        (sphericalLift_smul (Lp.memLp u) c) } 1 fun u => by
    change ‖sphericalLift (Lp.memLp u)‖ ≤ 1 * ‖u‖
    simpa only [one_mul,Lp.norm_def,lpNorm] using sphericalLift_norm (Lp.memLp u)

private theorem sphericalOperator_ae (u : FourierLp) {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (h : ⇑u =ᵐ[volume] f) : ⇑(sphericalOperator u) =ᵐ[volume] sphericalMean f := by
  change ⇑(sphericalLift (Lp.memLp u)) =ᵐ[volume] _
  rw [sphericalLift_congr _ hf h]
  exact sphericalLift_ae hf

variable {s : Schedule} {j : ℕ}

private def meshWeight (S : Stage s j) (D : ℝ) (m : ℕ) (k : Space3) : ℝ :=
  bracket k ^ m * (D ^ 2 * (Real.sqrt (units.hbar * ‖D • k‖) * S.taper ‖D • k‖))

private def meshMode (S : Stage s j) (D : ℝ) (m : ℕ) (i : Fin S.modes.d)
    (k : Space3) : ℂ :=
  meshWeight S D m k • S.modes.b i (D • k) sc

private theorem meshMode_moment_memLp (S : Stage s j) {D : ℝ} (hD : 0 < D)
    (m ℓ : ℕ) (i : Fin S.modes.d) : MemLp (moment ℓ (meshMode S D m i)) 2 volume := by
  let w (k : Space3) := ‖k‖ ^ ℓ * meshWeight S D m k
  have ht : Continuous S.taper := by
    have h : Continuous (fun x => (1 : ℝ) - (1 - S.taper x)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hw : Continuous w := by
    dsimp [w, meshWeight, bracket]
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space3) (s.band j / D)).exists_bound_of_continuousOn
    hw.continuousOn
  have hBound (k : Space3) : ‖w k‖ ≤ max B 0 := by
    by_cases hk : ‖k‖ ≤ s.band j / D
    · exact (hB k (by simpa only [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · have hBand : s.band j ≤ ‖D • k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hD.le, mul_comm]
        exact (div_lt_iff₀ hD).mp (lt_of_not_ge hk) |>.le
      have ht₀ : S.taper ‖D • k‖ = 0 := by
        have h := S.taperStep.2.2.2.2 _ hBand
        linarith
      simp only [w, meshWeight, ht₀, mul_zero, norm_zero, le_max_iff, le_refl, or_true]
  have hwLp : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable (max B 0)
    (.of_forall hBound)
  have hm := (Homeomorph.smulOfNeZero (α := Space3) D hD.ne').measurableEmbedding
  have hb : MemLp (fun k => S.modes.b i (D • k) sc) 2 volume := by
    have hf : MemLp (fun k => S.modes.b i k sc) 2 (Measure.map (fun k : Space3 => D • k) volume) := by
      rw [Measure.map_addHaar_smul volume hD.ne']
      exact ((S.modes.valid i).1 sc).smul_measure ENNReal.ofReal_ne_top
    exact hm.memLp_map_measure_iff.mp hf
  have he : moment ℓ (meshMode S D m i) = w • (fun k => S.modes.b i (D • k) sc) := by
    funext k
    exact smul_smul _ _ _
  rw [he]
  exact hwLp.smul hb

private theorem meshMode_memLp (S : Stage s j) {D : ℝ} (hD : 0 < D)
    (m : ℕ) (i : Fin S.modes.d) : MemLp (meshMode S D m i) 2 volume := by
  have he : moment 0 (meshMode S D m i) = meshMode S D m i := by
    funext k
    change ‖k‖ ^ (0 : ℕ) • meshMode S D m i k = _
    rw [pow_zero, one_smul]
  exact he ▸ meshMode_moment_memLp S hD m 0 i

private def meshKernel (S : Stage s j) (D : ℝ) (m : ℕ) (c : Coeff S) : FourierLp :=
  ∑ i, c i • fourierKernel (meshMode S D m i) (D • centre S.probe S.cutoff (amplitude S c))

private def meshIntegrand (S : Stage s j) (D : ℝ) (m : ℕ) (c : Coeff S) (k : Space3) : ℂ :=
  ∑ i, c i • (cis ⟪k, D • centre S.probe S.cutoff (amplitude S c)⟫_ℝ * meshMode S D m i k)

private theorem meshKernel_ae (S : Stage s j) {D : ℝ} (hD : 0 < D)
    (m : ℕ) (c : Coeff S) : ⇑(meshKernel S D m c) =ᵐ[volume] meshIntegrand S D m c := by
  unfold meshKernel meshIntegrand
  refine (Lp.coeFn_finsetSum Finset.univ _).trans
    ((eventuallyEq_sum (s := Finset.univ) fun i _ => (Lp.coeFn_smul (c i) _).trans
      ((fourierKernel_ae (meshMode_memLp S hD m i) _).const_smul (c i))).trans
      (.of_forall fun p => Finset.sum_apply _ _ _))

private theorem scalar_coordinate_eq_mean (S : Stage s j) {D : ℝ} (hD : 0 < D)
    (m : ℕ) (c : Coeff S) (k : Space3) :
    xWeight m (dilatedEnergy D (toEnergy units (datum S c))) k sc =
      sphericalMean (meshIntegrand S D m c) k := by
  let x := centre S.probe S.cutoff (amplitude S c)
  let a : ℂ := (bracket k ^ m * (D ^ 2 * Real.sqrt (units.hbar * ‖D • k‖)) : ℝ)
  let g (n : Angle) := S.taper ‖D • k‖ •
    DS.translate (-x) (amplitude S c) (‖D • k‖ • (n : Space3)) sc
  have hn (p : Space3) (n : Angle) : ‖‖p‖ • (n : Space3)‖ = ‖p‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have hd (n : Angle) : D • (‖k‖ • (n : Space3)) = ‖D • k‖ • (n : Space3) := by
    rw [norm_smul, Real.norm_of_nonneg hD.le, smul_smul]
  have hPhase (n : Angle) :
      ⟪‖k‖ • (n : Space3), D • centre S.probe S.cutoff (amplitude S c)⟫_ℝ =
        ⟪‖D • k‖ • (n : Space3), x⟫_ℝ := by
    simp only [x, ← hd n, real_inner_smul_left, real_inner_smul_right]
  have hg (n : Angle) : meshIntegrand S D m c (‖k‖ • (n : Space3)) = a * g n := by
    unfold meshIntegrand
    simp_rw [hPhase n]
    simp only [meshMode, meshWeight, bracket, hn, hd]
    simp only [a, bracket, g, DS.translate, inner_neg_right, neg_neg, NativeAperture.amplitude,
      Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (bracket k ^ m) • ((D : ℂ) ^ 2 *
    (Real.sqrt (units.hbar * ‖D • k‖) •
      ((∫ n : Angle, S.taper ‖‖D • k‖ • (n : Space3)‖ •
        DS.translate (-x) (amplitude S c) (‖D • k‖ • (n : Space3)) sc ∂solid) /
          (4 * Real.pi : ℝ)))) = _
  simp only [sphericalMean, hg, hn, integral_const_mul, Complex.real_smul,
    a, Complex.ofReal_mul, Complex.ofReal_pow, g]
  ring

/-- At positive aperture the coordinates of the original finite-mesh
datum, including its native centre, taper, spherical mean and fixed
physical dilation, are smooth in the real mesh coefficients. -/
theorem mesh_coordinates_contDiffAt (S : Stage s j) (c₀ : Coeff S)
    (hA : 0 < aperture S c₀) {D : ℝ} (hD : 0 < D) (m k : ℕ) :
    ContDiffAt ℝ k (fun c => coordinates m (dilatedEnergy D (toEnergy units (datum S c)))) c₀ := by
  have hCentre := (centre_contDiffAt S c₀ hA.ne' k).const_smul D
  have hKernel : ContDiffAt ℝ k (meshKernel S D m) c₀ := by
    unfold meshKernel
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_pi.mp contDiffAt_id i).smul
      ((kernel_contDiff k (fun ℓ _ => meshMode_moment_memLp S hD m ℓ i)).contDiffAt.comp c₀ hCentre)
  apply contDiffAt_pi.mpr
  rintro (i | u)
  · have he (c : Coeff S) (p : Space3) :
        xWeight m (dilatedEnergy D (toEnergy units (datum S c))) p (Sum.inl i) = 0 := by
      simp [xWeight, weightedAmp, dilatedEnergy, toEnergy, datum, Stage.radialData, spherical]
    have hz : (fun c => coordinates m (dilatedEnergy D (toEnergy units (datum S c))) (Sum.inl i)) =
        fun _ : Coeff S => (0 : FourierLp) := by
      funext c
      simp [coordinates, he, show (fun _ : Space3 => (0 : ℂ)) = 0 from rfl, MemLp.toLp_zero]
    rw [hz]
    exact contDiffAt_const
  · cases u
    change ContDiffAt ℝ k (fun c => coordinates m (dilatedEnergy D (toEnergy units (datum S c))) sc) c₀
    have hSmooth := ((sphericalOperator.restrictScalars ℝ).contDiff.contDiffAt.comp c₀ hKernel)
    refine hSmooth.congr_of_eventuallyEq (.of_forall fun c => ?_)
    have hAe := meshKernel_ae S hD m c
    have hMem : MemLp (meshIntegrand S D m c) 2 volume := (Lp.memLp _).ae_eq hAe
    have hEq := scalar_coordinate_eq_mean S hD m c
    have hCoordMem : MemLp (fun p => xWeight m (dilatedEnergy D (toEnergy units (datum S c))) p sc)
        2 volume := (sphericalMean_memLp hMem).ae_eq (.of_forall fun p => (hEq p).symm)
    apply Lp.ext
    simp only [coordinates, dite_eq_left hCoordMem]
    exact (hCoordMem.coeFn_toLp.trans (.of_forall hEq)).trans (sphericalOperator_ae _ hMem hAe).symm

end QG.Scalar.Geometry.NativeMeshSmooth
