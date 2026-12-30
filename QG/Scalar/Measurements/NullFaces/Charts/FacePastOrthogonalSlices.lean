import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalSeed
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPrimalOverlap
import QG.Scalar.Fields.Returns.Laws.MixedScalarFourierRecovery

/-! Pointwise rotations of the free Cauchy readings, with no common
exceptional set required in momentum space. -/

noncomputable section
open Filter Set MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace FourierTransform Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Geometry QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow
open private inverseReal_ae_congr from QG.Canonical.StrongFields
open private weightedSpectrum_ae weightedSpectrum_measurable positionWeight_bound velocityWeight_bound
  spectralMultiplier spectralMultiplier_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open QG.Scalar.Binding.PressureFillingGateCovariance
open private rotationEntry componentRotation_tt componentRotation_sc
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private pureRotation from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private radial_divergenceFree_traceFree_eq_zero
  from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPrimalOverlap
open private inverseReal_inj from QG.Scalar.Fields.Returns.Laws.MixedScalarFourierRecovery
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)

private theorem inverseReal_pull (U : Rotation) (f : Space3 → ℂ) (x : Space3) :
    inverseReal (fun k => f (U.symm k)) (U x) = inverseReal f x := by
  unfold inverseReal
  have he (k : Space3) : ⟪k,U x⟫_ℝ = ⟪U.symm k,x⟫_ℝ := by
    rw [← U.inner_map_map (U.symm k) x, U.apply_symm_apply]
  simp_rw [he]
  rw [U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding
    (fun k => cis ⟪k,x⟫_ℝ * f k)]

private theorem inverseReal_const_mul (a : ℝ) (f : Space3 → ℂ) (x : Space3) :
    inverseReal (fun k => (a : ℂ) * f k) x = a * inverseReal f x := by
  unfold inverseReal
  simp_rw [mul_left_comm _ (a : ℂ), integral_const_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem inverseReal_sum {ι : Type*} [Fintype ι] (f : ι → Space3 → ℂ)
    (hf : ∀ i, Integrable (f i)) (x : Space3) :
    inverseReal (fun k => ∑ i, f i k) x = ∑ i, inverseReal (f i) x := by
  have hc : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by unfold cis; fun_prop
  have hi (i : ι) : Integrable (fun k => cis ⟪k,x⟫_ℝ * f i k) := by
    refine (hf i).mono (hc.aestronglyMeasurable.mul (hf i).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    simp [cis, Complex.norm_exp_I_mul_ofReal]
  unfold inverseReal
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), Complex.re_sum, Finset.mul_sum]

private def freeSpectrum (w : Space3 → ℂ) (s : ℝ) (y : Amp) : Amp :=
  fun k a => w k * (y k a + s • realMate y k a)

private theorem freeSpectrum_fixed (U : Rotation) {y : Amp}
    (hy : facePastRotateAmp U y =ᵐ[volume] y) (w : Space3 → ℂ) (s : ℝ)
    (hw : ∀ k, w (U.symm k) = w k) :
    facePastRotateAmp U (freeSpectrum w s y) =ᵐ[volume] freeSpectrum w s y := by
  filter_upwards [hy, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hy] with k hk hn
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟨⟩⟩
  · change ((componentRotation U).mulVec (freeSpectrum w s y (U.symm k))) (tt i j) = _
    have hp := congrFun hk (tt i j)
    have hm := congrArg (fun v : Fibre => conj (v (tt i j))) hn
    change ((componentRotation U).mulVec (y (U.symm k))) (tt i j) = y k (tt i j) at hp
    change conj (((componentRotation U).mulVec (y (U.symm (-k)))) (tt i j)) = _ at hm
    simp only [componentRotation_tt, map_neg, map_sum, map_mul, Complex.conj_ofReal] at hp hm
    simp only [componentRotation_tt, freeSpectrum, realMate, hw, Complex.real_smul, ← map_neg U.symm]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    calc
      _ = w k * (∑ r, ∑ v, (rotationEntry U i r : ℂ) * (rotationEntry U j v : ℂ) *
          y (U.symm k) (tt r v)) + (w k * (s : ℂ)) *
          (∑ r, ∑ v, (rotationEntry U i r : ℂ) * (rotationEntry U j v : ℂ) *
          conj (y (U.symm (-k)) (tt r v))) := by
        simp only [Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl fun v _ => by ring)
      _ = _ := by
        rw [hp, map_neg, hm]
        rfl
  · change ((componentRotation U).mulVec (freeSpectrum w s y (U.symm k))) sc = _
    have hp := congrFun hk sc
    have hm := congrArg (fun v : Fibre => conj (v sc)) hn
    change ((componentRotation U).mulVec (y (U.symm k))) sc = y k sc at hp
    change conj (((componentRotation U).mulVec (y (U.symm (-k)))) sc) = _ at hm
    simp only [componentRotation_sc, map_neg] at hp hm
    simp only [componentRotation_sc, freeSpectrum, hw, realMate, hp, hm]
    rfl

private theorem inverseRead_covariance (U : Rotation) (f : Amp)
    (hf : ∀ a, Integrable (fun k => f k a)) (hfix : facePastRotateAmp U f =ᵐ[volume] f) :
    (∀ x, inverseReal (fun k => f k sc) (U x) = inverseReal (fun k => f k sc) x) ∧
    (∀ x, (Matrix.of fun i j => inverseReal (fun k => f k (tt i j)) (U x)) =
      (pureRotation U).mat (Matrix.of fun i j => inverseReal (fun k => f k (tt i j)) x)) := by
  have he (a : Component) (x : Space3) : inverseReal (fun k => f k a) (U x) =
      inverseReal (fun k => facePastRotateAmp U f k a) (U x) :=
    congrFun (inverseReal_ae_congr (hfix.symm.fun_comp fun v => v a)) (U x)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [he sc]
    simp only [facePastRotateAmp, componentRotation_sc]
    exact inverseReal_pull U (fun k => f k sc) x
  · ext i j
    change inverseReal (fun k => f k (tt i j)) (U x) = _
    rw [he (tt i j)]
    simp only [facePastRotateAmp, componentRotation_tt, SpatialSimilarity.matrix_entries, Matrix.of_apply]
    have hI (r v : Axis) : Integrable (fun k =>
        (rotationEntry U i r : ℂ) * (rotationEntry U j v : ℂ) * f (U.symm k) (tt r v)) :=
      (U.symm.measurePreserving.integrable_comp_of_integrable (hf (tt r v))).const_mul _
    rw [inverseReal_sum _ (fun r => integrable_finsetSum _ (fun v _ => hI r v))]
    apply Finset.sum_congr rfl
    intro r _
    rw [inverseReal_sum _ (hI r)]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Complex.ofReal_mul, inverseReal_const_mul, inverseReal_pull U (fun k => f k (tt r v)) x]
    rfl

private theorem position_read_covariance {y : Amp} (hy : SmoothEnergy y) (U : Rotation)
    (hfix : facePastRotateAmp U y =ᵐ[volume] y) :
    (∀ x, position y sc (U x) = position y sc x) ∧
    (∀ x, (Matrix.of fun i j => position y (tt i j) (U x)) =
      (pureRotation U).mat (Matrix.of fun i j => position y (tt i j) x)) := by
  have hs (a : Component) := positionDerivative_spectrum (m := 2) (a := []) (by decide) hy a
  have he (a : Component) : position y a =
      inverseReal (fun k => freeSpectrum positionFourierWeight 1 y k a) := (hs a).2
  simp_rw [he]
  exact inverseRead_covariance U _ (fun a => spectrum_integrable (hy 2) (hs a).1 1 a)
    (freeSpectrum_fixed U hfix positionFourierWeight 1 (fun k => by simp only [positionFourierWeight, U.symm.norm_map]))

private theorem velocity_read_covariance {y : Amp} (hy : SmoothEnergy y) (U : Rotation)
    (hfix : facePastRotateAmp U y =ᵐ[volume] y) :
    (∀ x, velocity y sc (U x) = velocity y sc x) ∧
    (∀ x, (Matrix.of fun i j => velocity y (tt i j) (U x)) =
      (pureRotation U).mat (Matrix.of fun i j => velocity y (tt i j) x)) := by
  have hs (a : Component) := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy a
  have he (a : Component) : velocity y a =
      inverseReal (fun k => freeSpectrum velocityFourierWeight (-1) y k a) := (hs a).2
  simp_rw [he]
  exact inverseRead_covariance U _ (fun a => spectrum_integrable (hy 2) (hs a).1 (-1) a)
    (freeSpectrum_fixed U hfix velocityFourierWeight (-1) (fun _ => rfl))


private theorem freeSpectrum_memLp {y : Amp} (hy : X 2 y) (w : Space3 → ℂ)
    (hm : Measurable w) (hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1)
    (s : ℝ) (a : Component) : MemLp (fun k => freeSpectrum w s y k a) 2 volume := by
  let f := spectralMultiplier (weightedSpectrum_measurable 2 hm) hb (fourierSlot s a (coordinates 2 y))
  have he : ⇑f =ᵐ[volume] fun k => freeSpectrum w s y k a :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy s a)
  exact (memLp_congr_ae he).mp (Lp.memLp f)

private theorem zero_spectrum {f : Space3 → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    (hr : ∀ k, conj (f (-k)) = f k) (hz : inverseReal f = 0) : f =ᵐ[volume] 0 := by
  apply inverseReal_inj h₁ (integrable_zero _ _ _) h₂ MemLp.zero hr (by simp)
  rw [show inverseReal (0 : Space3 → ℂ) = 0 by funext x; simp [inverseReal]]
  exact hz

private theorem component_zero_of_cauchy {y : Amp} (hy : SmoothEnergy y) (a : Component)
    (hq : position y a = 0) (hp : velocity y a = 0) : ∀ᵐ k ∂volume, y k a = 0 := by
  let V := velocityFourierWeight
  let P (j : Axis) := spatialWeight [j] positionFourierWeight
  have hV (k : Space3) : conj (freeSpectrum V (-1) y (-k) a) = freeSpectrum V (-1) y k a := by
    simp only [freeSpectrum, V, velocityFourierWeight, realMate, neg_neg, map_mul, map_div₀,
      map_add, map_neg, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_conj, map_one]
    ring
  have hP (j : Axis) (k : Space3) : conj (freeSpectrum (P j) 1 y (-k) a) = freeSpectrum (P j) 1 y k a := by
    have hweight : conj (P j (-k)) = P j k := by
      change conj (((-k) j : ℂ) * Complex.I * ((Real.sqrt 2 * ‖-k‖ : ℝ) : ℂ)⁻¹) = _
      simp [P, spatialWeight, derivWeight, positionFourierWeight, PiLp.neg_apply]
    unfold freeSpectrum
    rw [map_mul, hweight]
    simp only [one_smul, realMate, neg_neg, map_add, Complex.conj_conj, add_comm]
  have hV0 : (fun k => freeSpectrum V (-1) y k a) =ᵐ[volume] 0 := by
    have hs := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy a
    have he : inverseReal (fun k => freeSpectrum V (-1) y k a) = velocity y a := hs.2.symm
    apply zero_spectrum (spectrum_integrable (hy 2) hs.1 (-1) a)
      (freeSpectrum_memLp (hy 2) V measurable_const
        (velocityWeight_bound (a := []) (by decide)) (-1) a) hV
    exact he.trans hp
  have hP0 (j : Axis) : (fun k => freeSpectrum (P j) 1 y k a) =ᵐ[volume] 0 := by
    have hs := positionDerivative_spectrum (m := 3) (a := [j]) (by simp) hy a
    have he : inverseReal (fun k => freeSpectrum (P j) 1 y k a) =
        spatialDerivative (position y a) [j] := hs.2.symm
    have hm : Measurable (P j) := by
      change Measurable (fun k : Space3 =>
        (k j : ℂ) * Complex.I * ((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹)
      fun_prop
    apply zero_spectrum (spectrum_integrable (hy 3) hs.1 1 a)
      (freeSpectrum_memLp (hy 2) (P j) hm
        (positionWeight_bound (a := [j]) (by simp) (by simp)) 1 a) (hP j)
    change inverseReal (fun k => freeSpectrum (P j) 1 y k a) = 0
    rw [he, hq]
    funext x
    simp [spatialDerivative, partialD]
  filter_upwards [hV0, ae_all_iff.mpr hP0, Measure.ae_ne (volume : Measure Space3) 0]
    with k hv hp hk
  have hVne : V k ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))).ne')
  have hdiff : y k a - realMate y k a = 0 := by
    change V k * (y k a + (-1 : ℝ) • realMate y k a) = 0 at hv
    simpa only [neg_one_smul, sub_eq_add_neg] using (mul_eq_zero.mp hv).resolve_left hVne
  obtain ⟨j, hj⟩ : ∃ j : Axis, k j ≠ 0 := by
    by_contra! h
    exact hk (by ext j; exact h j)
  have hPne : P j k ≠ 0 := by
    change (k j : ℂ) * Complex.I * ((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹ ≠ 0
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hj) Complex.I_ne_zero)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos
        (Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))) (norm_pos_iff.mpr hk)).ne'))
  have hsum : y k a + realMate y k a = 0 := by
    have h := hp j
    change P j k * (y k a + (1 : ℝ) • realMate y k a) = 0 at h
    simpa only [one_smul] using (mul_eq_zero.mp h).resolve_left hPne
  linear_combination (hdiff + hsum) / 2

/-- Every orthogonally invariant smooth free amplitude is scalar-only, with
pointwise radial scalar Cauchy readings. -/
theorem facePast_radialFreeData_of_orthogonal {y : Amp} (hy : SmoothEnergy y)
    (hfix : ∀ U : Rotation, facePastRotateAmp U y =ᵐ[volume] y) :
    ScalarOnly y ∧
      (∀ (U : Rotation) x, position y sc (U x) = position y sc x) ∧
      (∀ (U : Rotation) x, velocity y sc (U x) = velocity y sc x) := by
  refine ⟨?_,fun U => (position_read_covariance hy U (hfix U)).1,
    fun U => (velocity_read_covariance hy U (hfix U)).1⟩
  let A (x : Space3) : Mat3 := Matrix.of fun i j => position y (tt i j) x
  let B (x : Space3) : Mat3 := Matrix.of fun i j => velocity y (tt i j) x
  have hT := free_transverse hy
  have hA : ∀ x, A x = 0 := by
    apply radial_divergenceFree_traceFree_eq_zero (D := A)
      (fun U => (position_read_covariance hy U (hfix U)).2)
      (position_tt_trace hy) (fun i j => (Energy.position_smooth hy (tt i j)).of_le (by decide))
    intro x
    convert hT.2.1 0 x using 1
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun f : Function3 => partialD f i x) (Energy.tensor_fields_symm hy 0 i).1
  have hB : ∀ x, B x = 0 := by
    apply radial_divergenceFree_traceFree_eq_zero (D := B)
      (fun U => (velocity_read_covariance hy U (hfix U)).2)
      hT.2.2.1 (fun i j => Energy.velocity_smooth hy (tt i j))
    intro x
    convert hT.2.2.2 0 x using 1
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun f : Function3 => partialD f i x) (Energy.tensor_fields_symm hy 0 i).2
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    component_zero_of_cauchy hy (tt i j)
      (funext fun x => congrArg (fun M : Mat3 => M i j) (hA x))
      (funext fun x => congrArg (fun M : Mat3 => M i j) (hB x))

open PilotGrazingNewtonMargin

/-- All four spherical field identities hold throughout the original
diamond slab for a seed with a radial completion. -/
theorem facePast_sphericalFields_of_seed {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} (D : Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) :
    FacePastSphericalFields D := by
  apply facePast_sphericalFields_of_radialFreeData D
  intro t ht
  obtain ⟨d, hd, hy, hsize, hEnd⟩ := diamond_regular_date ht
  have hstart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart, Canonical.follow]
  rw [hstart] at hy hsize
  change ScalarOnly _ ∧ _
  simp only [Canonical.segment, hstart]
  have hsolve := e.evolution _ d hy hsize hd
  exact facePast_radialFreeData_of_orthogonal (hsolve.1.2 t (abs_le.mp hEnd)).2.1
    (fun U => facePast_seed_flow_orthogonal e U hχ hz hd hsize hEnd)

/-- The actual seeded diamond has the canonical outgoing areal chart with
its original rim. -/
theorem facePast_canonicalArealChart_of_seed {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} (D : Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim :=
  facePast_canonicalArealChart_of_sphericalSeed (facePast_sphericalFields_of_seed D hχ hz) hz

end QG.Scalar.Laboratory
