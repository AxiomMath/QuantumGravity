import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.Geometry.Normalization.Blocks
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPrecut
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialTensorRotation

/-! The original old multiplets and physical precut fibre under rest rotations. -/

noncomputable section

open Filter MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.Precut
open QG.Scalar.Barriers (cartesianHessian)
open QG.Scalar.Binding (VacancyRotation vacancyLorentzRotation vacancyShellIsometry
  vacancyShellIsometry_apply vacancyShellIsometry_measurePreserving)
open QG.Scalar.Binding.BindingSourceRotation (spinEntry spinMix transformAmp_rest wave_boost_rest)
open QG.Scalar.Records (axisRotation entrance_cartesianHessian_rotation entrance_TTproject_rotation
  entrance_oddHarmonic_rotation)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalOldBand (fockSpace oldBand OneParticle point space tests oldAmplitude_iff)
open private oldMode_smul oldTest_smul point_sum sum_amplitude from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBand
open private commute_of_preserves preserve_span from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBandFock
open private energyEvent_measurable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPrecut
open private axial_hess_mix axial_TTproject_mix axial_harmonic_mix
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialTensorRotation
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false

private def withComponent (j : ModeIndex) (i : Fin (2 * j.degree + 1)) : ModeIndex :=
  {j with component := i}

private def mixing (H : Harmonics) (U : Space3 ≃ₗᵢ[ℝ] Space3) (j : ModeIndex)
    (i : Fin (2 * j.degree + 1)) : ℝ :=
  QG.Scalar.Microscopic.partnerAngularRotation H j.degree U.symm j.component i

private theorem sphereHess_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Function3}
    (hY : ContDiff ℝ 2 Y) (p : Space3) :
    sphereHess (Y ∘ U.symm) (U p) = (axisRotation U).mat (sphereHess Y p) := by
  change TTproject (U p) (cartesianHessian (Y ∘ U.symm) (U p)) =
    (axisRotation U).mat (TTproject p (cartesianHessian Y p))
  rw [entrance_cartesianHessian_rotation U hY, entrance_TTproject_rotation]

private theorem sphereHess_mix {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ i, ContDiff ℝ 2 (Y i)) (p : Space3) :
    sphereHess (fun q => ∑ i, a i * Y i q) p = ∑ i, a i • sphereHess (Y i) p := by
  change TTproject p (cartesianHessian (fun q => ∑ i, a i * Y i q) p) =
    ∑ i, a i • TTproject p (cartesianHessian (Y i) p)
  rw [axial_hess_mix a hY, axial_TTproject_mix]

private theorem tensorHarmonic_rotation (H : Harmonics) (R : VacancyRotation) (j : ModeIndex)
    (p : Space3) :
    (axisRotation R.val).mat (tensorHarmonic H j (R.val.symm p)) =
      ∑ i, mixing H R.val j i • tensorHarmonic H (withComponent j i) p := by
  let U := R.val
  let Y := H.Y j.degree
  have hY (i : Fin (2 * j.degree + 1)) : ContDiff ℝ 2 (Y i) := H.smooth j.degree i 2
  have hmix : Y j.component ∘ U.symm = fun q => ∑ i, mixing H U j i * Y i q :=
    funext (QG.Scalar.Microscopic.partnerAngularRotation_read H j.degree U.symm j.component)
  let a := Real.sqrt (2 / (angular j * (angular j - 2)))
  by_cases hp : j.type = .polar
  · have hT (i : Fin (2 * j.degree + 1)) (q : Space3) :
        tensorHarmonic H (withComponent j i) q = a • sphereHess (Y i) q := by
      simp only [tensorHarmonic, withComponent, hp, ite_true]
      rfl
    have h := sphereHess_rotation U (hY j.component) (U.symm p)
    rw [U.apply_symm_apply, hmix, sphereHess_mix _ hY] at h
    rw [show tensorHarmonic H j (U.symm p) = _ from hT j.component (U.symm p)]
    simp only [hT, QG.Geometry.SpatialSimilarity.mat, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm _ a, ← Finset.smul_sum]
    exact congrArg (a • ·) h.symm
  · have hT (i : Fin (2 * j.degree + 1)) (q : Space3) :
        tensorHarmonic H (withComponent j i) q = (-a / 2) • oddHarmonic (Y i) q := by
      ext u v
      simp [a, Y, tensorHarmonic, withComponent, hp, oddHarmonic, angular, Harmonics.atMode]
      ring
    have h := entrance_oddHarmonic_rotation R (hY j.component) (U.symm p)
    change oddHarmonic (Y j.component ∘ U.symm) (U (U.symm p)) =
      (axisRotation U).mat (oddHarmonic (Y j.component) (U.symm p)) at h
    rw [U.apply_symm_apply, hmix, axial_harmonic_mix _ hY] at h
    rw [show tensorHarmonic H j (U.symm p) = _ from hT j.component (U.symm p)]
    simp only [hT, QG.Geometry.SpatialSimilarity.mat, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm _ (-a / 2), ← Finset.smul_sum]
    exact congrArg ((-a / 2) • ·) h.symm

private theorem angularFiber_rotation (H : Harmonics) (R : VacancyRotation) (j : ModeIndex)
    (p : Space3) (σ : Component) :
    (∑ η, spinEntry R.val σ η * (angularFiber H j (R.val.symm p) η : ℂ)) =
      ∑ i, (mixing H R.val j i : ℂ) * angularFiber H (withComponent j i) p σ := by
  by_cases hs : j.type = .scalar
  · rcases σ with ⟨u, v⟩ | ⟨⟩
    · simp [Fintype.sum_sum_type, spinEntry, angularFiber, withComponent, hs]
    · have h := congrArg (fun t : ℝ => (t : ℂ))
        (QG.Scalar.Microscopic.partnerAngularRotation_read H j.degree R.val.symm j.component p)
      simpa [Fintype.sum_sum_type, spinEntry, angularFiber, withComponent, hs, Harmonics.atMode,
        mixing, Complex.ofReal_sum, Complex.ofReal_mul] using h
  · rcases σ with ⟨u, v⟩ | ⟨⟩
    · have h := congrArg (fun M : Mat3 => (M u v : ℂ)) (tensorHarmonic_rotation H R j p)
      simp only [QG.Geometry.SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul, QG.Geometry.SpatialSimilarity.R, axisRotation,
        Matrix.of_apply] at h
      have hTT (q : Space3) (a b : Axis) :
          angularFiber H j q (.inl (a, b)) = tensorHarmonic H j q a b := by
        simp [angularFiber, hs]
      have hTT' (i : Fin (2 * j.degree + 1)) (a b : Axis) :
          angularFiber H (withComponent j i) p (.inl (a, b)) =
            tensorHarmonic H (withComponent j i) p a b := by
        rw [angularFiber, ite_eq_right (show (withComponent j i).type ≠ .scalar from hs)]
        rfl
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, hTT, hTT', spinEntry]
      rw [← h, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · simp [Fintype.sum_sum_type, spinEntry, angularFiber, withComponent, hs]

private theorem oldMode_factor (c : Constants) (H : Harmonics) (j : ModeIndex) (g : Wave)
    (p : Space3) (σ : Component) :
    oldMode c H j g p σ =
      (((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g ‖c.length • p‖ / (‖c.length • p‖ : ℂ)) *
        angularFiber H j (‖c.length • p‖⁻¹ • (c.length • p)) σ := by
  simp only [oldMode, dilate, mode]
  ring

private theorem oldMode_rotation (c : Constants) (H : Harmonics) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (j : ModeIndex) {g : Wave} (hg : Amplitude (oldMode c H j g)) :
    transformAmp A (oldMode c H j g) =ᵐ[volume]
      ∑ i, (mixing H (vacancyLorentzRotation A hA).val j i : ℂ) •
        oldMode c H (withComponent j i) g := by
  let R := vacancyLorentzRotation A hA
  let U := R.val
  filter_upwards [ae_momentum_ne_zero, U.symm.measurePreserving.quasiMeasurePreserving.ae hg.2]
    with p hp hs
  funext σ
  rw [transformAmp_rest A hA _ hp hs]
  change (∑ η, spinEntry U σ η * oldMode c H j g (U.symm p) η) =
    (∑ i, (mixing H U j i : ℂ) • oldMode c H (withComponent j i) g) p σ
  have hpull : c.length • U.symm p = U.symm (c.length • p) :=
    (U.symm.map_smul c.length p).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oldMode_factor, hpull,
    U.symm.norm_map, ← U.symm.map_smul]
  simp_rw [mul_left_comm _ ((((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g ‖c.length • p‖) /
    (‖c.length • p‖ : ℂ))]
  rw [← Finset.mul_sum, ← Finset.mul_sum, angularFiber_rotation H R]

variable {c : Constants}

private theorem rotated_test_mem (H : Harmonics) (s : IdleLaw.Setting) (L : Finset Multiplet)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {j : ModeIndex} {g : Wave}
    (ht : oldTest s L j g) (hg : Amplitude (oldMode c H j g)) :
    point (transform_valid A hg) ∈ Submodule.span ℂ (tests c H s L) := by
  let z (i : Fin (2 * j.degree + 1)) : ℂ := mixing H (vacancyLorentzRotation A hA).val j i
  let a (i : Fin (2 * j.degree + 1)) := oldMode c H (withComponent j i) (z i • g)
  have ht' (i : Fin (2 * j.degree + 1)) : oldTest s L (withComponent j i) (z i • g) :=
    oldTest_smul s L (j := withComponent j i) ⟨ht.1, ht.2⟩ (z i)
  have ha (i : Fin (2 * j.degree + 1)) : Amplitude (a i) :=
    dilate_valid (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
      (QG.Scalar.Evaporation.positiveBand_mode_valid H _ (ht' i).2.1)
  have he : transformAmp A (oldMode c H j g) =ᵐ[volume] ∑ i, a i := by
    simpa only [a, z, oldMode_smul] using oldMode_rotation c H A hA j hg
  rw [show point (transform_valid A hg) = point (sum_amplitude a ha) from
    Subtype.ext (ampLp_congr (transform_valid A hg) (sum_amplitude a ha) he), point_sum a ha]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨withComponent j i, z i • g, ht' i, ha i, rfl⟩

private theorem oldAmplitude_rotation (H : Harmonics) (s : IdleLaw.Setting) (L : Finset Multiplet)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {f : Amp} (hf : Amplitude f)
    (ho : oldAmplitude c H s L f) : oldAmplitude c H s L (transformAmp A f) := by
  rw [oldAmplitude_iff c H s L (transform_valid A hf)]
  change point (transform_valid A hf) ∈
    ((Submodule.span ℂ (tests c H s L)).topologicalClosure : Set OneParticle)
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, j, g, hg, he⟩ := ho (ε / 2) (by positivity)
  let a (i : Fin n) := oldMode c H (j i) (g i)
  let b (i : Fin n) := transformAmp A (a i)
  have ha (i : Fin n) : Amplitude (a i) := (hg i).2
  have hb (i : Fin n) : Amplitude (b i) := transform_valid A (ha i)
  refine ⟨point (sum_amplitude b hb), ?_, ?_⟩
  · change point (sum_amplitude b hb) ∈ Submodule.span ℂ (tests c H s L)
    rw [point_sum b hb]
    exact Submodule.sum_mem _ fun i _ => rotated_test_mem H s L A hA (hg i).1 (ha i)
  · rw [dist_eq_norm]
    change ‖ampLp (transformAmp A f) - ampLp (∑ i, b i)‖ < ε
    have hsub := amplitude_sub (transform_valid A hf) (sum_amplitude b hb)
    rw [← ampLp_sub (transform_valid A hf) (sum_amplitude b hb), ampLp_norm hsub]
    change normAmp (Geometry.transformAmpLinear A f -
      ∑ i, Geometry.transformAmpLinear A (a i)) < ε
    rw [← map_sum, ← map_sub]
    change normAmp (transformAmp A (f - ∑ i, a i)) < ε
    have hd := amplitude_sub hf (sum_amplitude a ha)
    simpa only [normAmp, transform_pair A hd hd] using he.trans_lt (half_lt_self hε)

/-- The closed old multiplet band reduces every physical boost that fixes the rest axis. -/
theorem oldBand_rotation (x : Realized c) (H : Harmonics) (s : IdleLaw.Setting)
    (L : Finset Multiplet) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (oldBand x H s L) (unitaryOp (x.F.boost A)) := by
  have h (R : Lorentz) (hR : R.L (1, 0) = (1, 0)) :
      ∀ v ∈ fockSpace x H s L, unitaryOp (x.F.boost R) v ∈ fockSpace x H s L := by
    apply preserve_span
    intro f hf ho
    change x.F.boost R (x.F.expVec f) ∈ fockSpace x H s L
    rw [x.F.helicity R f hf]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_, ⟨transform_valid R hf, oldAmplitude_rotation H s L R hR hf ho⟩, rfl⟩)
  apply commute_of_preserves x H s L _ (h A hA)
  have hAdj : (unitaryOp (x.F.boost A)).adjoint = unitaryOp (x.F.boost (inverseBoost A)) :=
    (x.F.boost A).adjoint_eq_symm.trans (ContinuousLinearMap.ext (inverse_boost x.F A))
  rw [hAdj]
  exact h _ (vacancyInverse_rest A hA)

private theorem diagonal_commutes_rotation (x : Realized c) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (D : Op x.H) (selected : ∀ n, Shell n → Prop)
    (hD : ∀ n v, ∀ᵐ k ∂volume,
      x.F.wave n (D v) k = if selected n k then x.F.wave n v k else 0)
    (hSelected : ∀ n k,
      selected n (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n k) ↔ selected n k) :
    Commute D (unitaryOp (x.F.boost A)) := by
  let U := (vacancyLorentzRotation A hA).val
  apply ContinuousLinearMap.ext
  intro v
  change D (x.F.boost A v) = x.F.boost A (D v)
  apply (QG.Scalar.Binding.RowTableSpectrum.sectors x).ext
  intro n
  let pull := vacancyShellIsometry U.symm n
  have hPull := (vacancyShellIsometry_measurePreserving U.symm n).quasiMeasurePreserving.ae
    (hD n v)
  filter_upwards [hD n (x.F.boost A v), hPull, wave_boost_rest x.F A hA n v,
    wave_boost_rest x.F A hA n (D v)] with k h₁ h₂ hs ht
  funext σ
  change x.F.wave n (D (x.F.boost A v)) k σ = x.F.wave n (x.F.boost A (D v)) k σ
  change x.F.wave n (D v) (pull k) =
    if selected n (pull k) then x.F.wave n v (pull k) else 0 at h₂
  rw [h₁, ht σ, h₂, hSelected n k]
  by_cases h : selected n k
  · simpa only [h, ite_true] using hs σ
  · simp [h, spinMix]

private theorem energyCut_rotation (x : Realized c) (s : IdleLaw.Setting) (price : ℝ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (energyCut x s price) (unitaryOp (x.F.boost A)) := by
  let E : Set ℝ := {e | |e / c.mass - price| ≤ (r s.1) ^ (1 / 4 : ℝ)}
  have hE : MeasurableSet E := energyEvent_measurable (c := c) s price
  change Commute (x.F.energy.P E) _
  rw [x.F.totalEnergy E hE]
  apply diagonal_commutes_rotation x A hA _ (fun _ k => freeTotal c.hbar k ∈ Prod.fst ⁻¹' E)
    (x.F.particles _ (measurable_fst hE))
  intro n k
  simp only [Set.mem_preimage, freeTotal_time, vacancyShellIsometry_apply,
    LinearIsometryEquiv.norm_map]

private theorem numberCut_rotation (x : Realized c) (s : IdleLaw.Setting)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (numberCut x s) (unitaryOp (x.F.boost A)) :=
  diagonal_commutes_rotation x A hA _ (fun n _ => (n : ℝ) ∈ Icc 0 (r s.1 ^ (17 / 8 : ℝ)))
    (x.F.count _ measurableSet_Icc) (fun _ _ => Iff.rfl)

/-- The physical precut fibre reduces the same rest rotations on the full Fock space. -/
theorem precut_fibre_rotation {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    (P : QG.Canonical.BH.IdleLaw.Opening B s) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (QG.Scalar.Microscopic.PhysicalPrecut.openingData P).fibre (unitaryOp (x.F.boost A)) := by
  change Commute (energyCut x s _ * numberCut x s * oldBand x B.H s _) _
  exact ((energyCut_rotation x s _ A hA).mul_left (numberCut_rotation x s A hA)).mul_left
    (oldBand_rotation x B.H s _ A hA)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
