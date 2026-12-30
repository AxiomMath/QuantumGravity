import QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

/-! Split the signed recoil transform into its spatial and age
unitaries on the original product Lebesgue spaces. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (RecoilSpace RecoilTransform)
open QG.Scalar.Records.RotorFubini
open QG.Scalar.Evaporation.ClockAngularFourierLp (angular angular_ae)
open QG.Scalar.Evaporation.ClockRecoilAge (spatialAtAge)
open private halfDensity a from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private scale scale_pos recoilFourier_factor spatialAtAge_integrable
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockRecoilAge
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Evaporation.ClockRecoilFubini

variable {H : Hilbert}

private abbrev SpatialFibres (H : Hilbert) :=
  Lp (Lp H.E 2 (volume : Measure Space3)) 2 (volume : Measure ℝ)

private abbrev AgeFibres (H : Hilbert) :=
  Lp (Lp H.E 2 (volume : Measure ℝ)) 2 (volume : Measure Space3)

private abbrev spatialCurry : RecoilSpace H ≃ₗᵢ[ℂ] SpatialFibres H :=
  productFubini (volume : Measure ℝ) (volume : Measure Space3)

private abbrev swappedCurry : Lp H.E 2 (volume : Measure (Space3 × ℝ)) ≃ₗᵢ[ℂ] AgeFibres H :=
  productFubini (volume : Measure Space3) (volume : Measure ℝ)

private def swapped : RecoilSpace H →ₗᵢ[ℂ] Lp H.E 2 (volume : Measure (Space3 × ℝ)) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap

def ageCurry : RecoilSpace H →ₗᵢ[ℂ] AgeFibres H :=
  swappedCurry.toLinearIsometry.comp swapped

/-- The original spatial Fourier transform at each physical age, with
Hilbert values and without a momentum restriction. -/
def spatial : RecoilSpace H →L[ℂ] RecoilSpace H :=
  spatialCurry.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((angular (E := Space3) (H := H)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
      (volume : Measure ℝ)).comp spatialCurry.toLinearIsometry.toContinuousLinearMap)

/-- Apply the normalized Fourier transform to every age fibre, leaving
the spatial coordinate and the field Hilbert fibre in place. -/
def ageOnFibres : AgeFibres H →L[ℂ] AgeFibres H :=
  ((angular (E := ℝ) (H := H)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
    (volume : Measure Space3))

theorem ageCurry_ae (u : RecoilSpace H) :
    ∀ᵐ k ∂volume, ⇑(ageCurry u k) =ᵐ[volume] fun t => u (t, k) := by
  have h := Lp.coeFn_compMeasurePreserving u Measure.measurePreserving_swap
  filter_upwards [ae_productFubini_coe (swapped u), Measure.ae_ae_eq_curry_of_prod h] with k hk h'
  exact hk.trans h'

private theorem spatialCurry_spatial_ae (u : RecoilSpace H) :
    ∀ᵐ t ∂volume, spatialCurry (spatial u) t = angular (spatialCurry u t) := by
  let A := (angular (E := Space3) (H := H)).toContinuousLinearEquiv.toContinuousLinearMap
  have h : spatialCurry (spatial u) = A.compLp (spatialCurry u) := by
    change spatialCurry (spatialCurry.symm (A.compLp (spatialCurry u))) = _
    exact spatialCurry.apply_symm_apply _
  rw [h]
  exact A.coeFn_compLp' (spatialCurry u)

private theorem spatialAtAge_measurable (u : RecoilSpace H) :
    StronglyMeasurable (fun q : Four => spatialAtAge (⇑u) q.2 q.1) := by
  let P (q : Four × Space3) := cis (-⟪q.1.2, q.2⟫_ℝ)
  have hP : Continuous P := by unfold P cis; fun_prop
  have hU : StronglyMeasurable (fun q : Four × Space3 => u (q.1.1,q.2)) :=
    (Lp.stronglyMeasurable u).comp_measurable (measurable_fst.fst.prodMk measurable_snd)
  exact ((hP.stronglyMeasurable.smul hU).integral_prod_right').const_smul _

private theorem spatial_factor : halfDensity Space3 a = (Real.sqrt scale)⁻¹ ^ 3 := by
  unfold halfDensity a scale
  rw [show Module.finrank ℝ Space3 = 3 by norm_num [Space3, Axis, finrank_euclideanSpace]]
  have h : 0 ≤ (2 * Real.pi)⁻¹ := (inv_pos.mpr scale_pos).le
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h, Real.sqrt_inv]
  calc
    (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹) := by
      rw [inv_pow, Real.sq_sqrt scale_pos.le]
    _ = _ := rfl

private theorem age_factor : halfDensity ℝ a = (Real.sqrt scale)⁻¹ := by
  unfold halfDensity a scale
  rw [Module.finrank_self, pow_one, Real.sqrt_inv]

private theorem spatial_ae (u : RecoilSpace H) (hu : Integrable (⇑u)) :
    spatial u =ᵐ[volume] fun q : Four => spatialAtAge (⇑u) q.2 q.1 := by
  have hI : ∀ᵐ t ∂volume, Integrable (fun X : Space3 => u (t,X)) := hu.prod_right_ae
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  swap
  · borelize H.E
    exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (spatialAtAge_measurable u).measurable
  filter_upwards [spatialCurry_spatial_ae u, ae_productFubini_coe u,
    ae_productFubini_coe (spatial u), hI] with t ht h₁ h₂ h₃
  have hcu : Integrable (⇑(spatialCurry u t)) := h₃.congr h₁.symm
  filter_upwards [h₂, angular_ae (spatialCurry u t) hcu] with k hk hK
  rw [← hk, ht, hK, spatial_factor, spatialAtAge]
  congr 1
  apply integral_congr_ae
  exact h₁.mono fun X h => by
    change spatialCurry u t X = u (t,X) at h
    exact congrArg (fun v => cis (-⟪k, X⟫_ℝ) • v) h

private theorem recoilAge_factor (u : RecoilSpace H) (hu : Integrable (⇑u)) (k : Space3) (η : ℝ) :
    recoilFourier (H := H) (⇑u) η k =
      halfDensity ℝ a • ∫ t, cis (-(η*t)) • spatialAtAge (⇑u) k t := by
  rw [recoilFourier_factor hu k η, Real.fourier_real_eq_integral_exp_smul, age_factor]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have hη : -2 * Real.pi * t * (η/scale) = -(η*t) := by
    dsimp only [scale]
    field_simp [Real.pi_ne_zero]
  rw [hη, cis, mul_comm Complex.I]

private theorem factor_integrable (T : RecoilTransform H) (u : RecoilSpace H) (hu : Integrable (⇑u)) :
    ageCurry (T.fourier u) = ageOnFibres (ageCurry (spatial u)) := by
  have hS := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (spatial_ae u hu)
  have hT := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (T.kernel u hu)
  let A := (angular (E := ℝ) (H := H)).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [ageCurry_ae (T.fourier u), ageCurry_ae (spatial u),
    A.coeFn_compLp' (ageCurry (spatial u)), Measure.ae_ae_eq_curry_of_prod hS,
    Measure.ae_ae_of_ae_prod hT] with k hOut hSp hF hS' hT'
  change ageCurry (T.fourier u) k = A.compLp (ageCurry (spatial u)) k
  rw [hF]
  have hCompare := hSp.trans hS'
  have hI : Integrable (⇑(ageCurry (spatial u) k)) :=
    (spatialAtAge_integrable hu k).congr hCompare.symm
  apply Lp.ext
  filter_upwards [hOut, hT', angular_ae (ageCurry (spatial u) k) hI] with η hη hK hAngular
  change ageCurry (T.fourier u) k η = angular (ageCurry (spatial u) k) η
  change T.fourier u (η,k) = recoilFourier (H := H) (⇑u) η k at hK
  rw [hη, hK, hAngular, recoilAge_factor u hu k η]
  simp only [Real.inner_apply, mul_comm η]
  congr 1
  apply integral_congr_ae
  exact hCompare.mono fun t h => by
    change ageCurry (spatial u) k t = spatialAtAge (⇑u) k t at h
    exact congrArg (fun w => cis (-(t*η)) • w) h.symm

/-- Every unitary with the canonical signed kernel has the original
space-time product factorization on the complete recoil L². -/
theorem recoil_factor (T : RecoilTransform H) (u : RecoilSpace H) :
    ageCurry (T.fourier u) = ageOnFibres (ageCurry (spatial u)) := by
  let L : Set (RecoilSpace H) := {u | ageCurry (T.fourier u) = ageOnFibres (ageCurry (spatial u))}
  have hClosed : IsClosed L := isClosed_eq
    (ageCurry.continuous.comp T.fourier.continuous)
    (ageOnFibres.continuous.comp (ageCurry.continuous.comp spatial.continuous))
  let S := (Lp.simpleFunc H.E 2 (volume : Measure Four) : Set (RecoilSpace H))
  have hS : S ⊆ L := by
    intro u hu
    let v : Lp.simpleFunc H.E 2 (volume : Measure Four) := ⟨u, hu⟩
    have hI : Integrable (⇑u) :=
      ((SimpleFunc.memLp_iff_integrable (by norm_num) (by norm_num)).mp
        (Lp.simpleFunc.memLp v)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun v)
    exact factor_integrable T u hI
  exact closure_minimal hS hClosed ((Lp.simpleFunc.dense (by norm_num)) u)

/-- The spatial transform leaves the exact age window of an L²
comparison untouched. -/
theorem spatial_age_support (u : RecoilSpace H) {S : Set ℝ} (hS : MeasurableSet S)
    (hu : ∀ᵐ q ∂volume, q.1 ∉ S → u q = 0) :
    ∀ᵐ q ∂volume, q.1 ∉ S → spatial u q = 0 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  swap
  · borelize H.E
    have hh := (measurable_fst hS).union
      (measurableSet_eq_fun (Lp.stronglyMeasurable (spatial u)).measurable (measurable_const (a := (0 : H.E))))
    convert hh using 1
    ext q
    simp [imp_iff_not_or]
  have hU := Measure.ae_ae_of_ae_prod hu
  filter_upwards [spatialCurry_spatial_ae u, ae_productFubini_coe u,
    ae_productFubini_coe (spatial u), hU] with t ht h₁ h₂ h₃
  by_cases h : t ∈ S
  · exact ae_of_all _ fun _ hOut => (hOut h).elim
  · have hZero : spatialCurry u t = 0 := by
      apply Lp.ext
      filter_upwards [h₁, h₃, Lp.coeFn_zero (E := H.E) (p := 2)
        (μ := (volume : Measure Space3))] with k hL hU' hR
      exact hL.trans ((hU' h).trans hR.symm)
    have hh : spatialCurry (spatial u) t = 0 := by rw [ht, hZero, map_zero]
    filter_upwards [h₂, Lp.coeFn_zero (E := H.E) (p := 2) (μ := (volume : Measure Space3))]
      with k hk hK _
    rw [hh, hK] at hk
    exact hk.symm

/-- Acting with the adjoint age unitary in the original recoil fibres
recovers the compact age support for an arbitrary L² comparison. -/
theorem recoil_inverse_age_support (T : RecoilTransform H) (u : RecoilSpace H)
    {S : Set ℝ} (hS : MeasurableSet S) (hu : ∀ᵐ q ∂volume, q.1 ∉ S → u q = 0) :
    ∀ᵐ k ∂volume, ∀ᵐ t ∂volume, t ∉ S →
      angular.symm (ageCurry (T.fourier u) k) t = 0 := by
  have hFact := recoil_factor T u
  let A := (angular (E := ℝ) (H := H)).toContinuousLinearEquiv.toContinuousLinearMap
  change ageCurry (T.fourier u) = A.compLp (ageCurry (spatial u)) at hFact
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (spatial_age_support u hS hu)
  filter_upwards [A.coeFn_compLp' (ageCurry (spatial u)),
    ageCurry_ae (spatial u), Measure.ae_ae_of_ae_prod hSwap] with k hk hV hAge
  rw [hFact, hk]
  change ∀ᵐ t ∂volume, t ∉ S → angular.symm (angular (ageCurry (spatial u) k)) t = 0
  rw [LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [hV, hAge] with t ht hOut htOut
  rw [ht]
  exact hOut htOut

end QG.Scalar.Evaporation.ClockRecoilFubini
