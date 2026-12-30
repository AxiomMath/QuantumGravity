import QG.Scalar.Measurements.Stations.Optics.StationOpticalLaw
import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

/-! Reflection and the areal-radius derivative on the optical axis. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift singleton_margins singleton_profiles_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- Spatial reflection exchanges the two date derivatives, and the optical axis
has the regular areal-radius normalization. -/
theorem stationOpticalAxis {D : Canonical.Null.Diamond e b z}
    (S : FacePastSphericalFields D) {ε : ℝ} (hε : 0 < ε)
    {F : QuotientPoint → QuotientPoint} :
    let I := Ioo (-ε) ε
    let U := I ×ˢ I
    let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
    let r := fun p => singletonPsi e z (F p)^2 * (F p).2
    let E := fun p => singletonLapse e z (F p)^2 *
      (fderiv ℝ F p (1,1)).1 * (fderiv ℝ F p (1,-1)).1
    ContDiffOn ℝ ∞ F U → (∀ p ∈ U, (F p).1 ∈ D.slab) →
    (∀ p ∈ U, F (p.1,-p.2) = ((F p).1,-(F p).2)) →
    (∀ p ∈ U, 0 < p.2 → 0 < (F p).2) →
    (∀ p ∈ U, let A := fderiv ℝ F p (1,1)
      let B := fderiv ℝ F p (1,-1)
      0 < A.1 ∧ 0 < B.1 ∧ A.2 = v ((F p).1,-(F p).2)*A.1 ∧ B.2 = -v (F p)*B.1) →
    (∀ p ∈ U, r (p.1,-p.2) = -r p ∧ E (p.1,-p.2) = E p) ∧
    (∀ p ∈ U, 0 < E p ∧ (0 < p.2 → 0 < r p)) ∧
    (∀ t ∈ I, E (t,0) = (deriv (fun x => r (t,x)) 0)^2) := by
  intro I U v r E hF hDate hReflect hRadius hSlope
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hDiff (p : QuotientPoint) (hp : p ∈ U) : DifferentiableAt ℝ F p :=
    (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  let J : QuotientPoint →L[ℝ] QuotientPoint :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ (p : QuotientPoint) : J p = (p.1,-p.2) := by rfl
  have hMap (p : QuotientPoint) (hp : p ∈ U) : J p ∈ U := by
    rw [hJ]
    exact ⟨hp.1,neg_lt_neg hp.2.2,by simpa only [neg_neg] using neg_lt_neg hp.2.1⟩
  have hChain (p : QuotientPoint) (hp : p ∈ U) :
      fderiv ℝ F (J p) ∘SL J = J ∘SL fderiv ℝ F p := by
    have hLeft := (hDiff (J p) (hMap p hp)).hasFDerivAt.comp p J.hasFDerivAt
    have hRight := J.hasFDerivAt.comp p (hDiff p hp).hasFDerivAt
    have hEq : F ∘ J =ᶠ[𝓝 p] J ∘ F := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa only [Function.comp_apply,hJ] using hReflect q hq
    exact hLeft.unique (hRight.congr_of_eventuallyEq hEq)
  have hSwap (p : QuotientPoint) (hp : p ∈ U) :
      (fderiv ℝ F (p.1,-p.2) (1,1)).1 = (fderiv ℝ F p (1,-1)).1 ∧
      (fderiv ℝ F (p.1,-p.2) (1,-1)).1 = (fderiv ℝ F p (1,1)).1 := by
    constructor
    · have h := congrArg (fun L : QuotientPoint →L[ℝ] QuotientPoint => (L (1,-1)).1) (hChain p hp)
      simpa only [ContinuousLinearMap.comp_apply,hJ,neg_neg] using h
    · have h := congrArg (fun L : QuotientPoint →L[ℝ] QuotientPoint => (L (1,1)).1) (hChain p hp)
      simpa only [ContinuousLinearMap.comp_apply,hJ] using h
  have hPsiPositive (p : QuotientPoint) (hp : p ∈ U) : 0 < singletonPsi e z (F p) :=
    Real.rpow_pos_of_pos (singleton_margins S (F p) ⟨hDate p hp,mem_univ _⟩).1 _
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hPsi,hLapse,_⟩ := S.stationOpticalParity (hDate p hp) (F p).2
    obtain ⟨hA,hB⟩ := hSwap p hp
    constructor
    · dsimp only [r]
      rw [hReflect p hp,hPsi]
      ring
    · dsimp only [E]
      rw [hA,hB,hReflect p hp,hLapse]
      ring
  · intro p hp
    have hLapse := (singleton_margins S (F p) ⟨hDate p hp,mem_univ _⟩).2
    obtain ⟨hA,hB,_,_⟩ := hSlope p hp
    exact ⟨mul_pos (mul_pos (pow_pos hLapse 2) hA) hB,
      fun hx => mul_pos (pow_pos (hPsiPositive p hp) 2) (hRadius p hp hx)⟩
  · intro t ht
    let p : QuotientPoint := (t,0)
    have hp : p ∈ U := ⟨ht,neg_lt_zero.mpr hε,hε⟩
    let ψ := singletonPsi e z (F p)
    let α := singletonLapse e z (F p)
    let A := fderiv ℝ F p (1,1)
    let B := fderiv ℝ F p (1,-1)
    have hZero : (F p).2 = 0 := by
      have h := congrArg Prod.snd (hReflect p hp)
      change (F (t,-(0 : ℝ))).2 = -(F p).2 at h
      rw [neg_zero] at h
      change (F p).2 = -(F p).2 at h
      linarith
    have hOnAxis : F p = ((F p).1,0) := Prod.ext rfl hZero
    have hShift : singletonShift e z (F p) = 0 := by
      have h := (S.stationOpticalParity (hDate p hp) 0).2.2
      rw [neg_zero,← hOnAxis] at h
      linarith
    have hSame : A.1 = B.1 := by
      simpa only [p,neg_zero] using (hSwap p hp).1
    have hA : A.2 = α / ψ^2 * A.1 := by
      have h := (hSlope p hp).2.2.1
      change A.2 = v ((F p).1,-(F p).2) * A.1 at h
      rw [hZero,neg_zero,← hOnAxis] at h
      simpa only [v,seedUpper_speed,hShift,add_zero] using h
    have hB : B.2 = -(α / ψ^2) * B.1 := by
      simpa only [v,seedUpper_speed,hShift,add_zero] using (hSlope p hp).2.2.2
    have hRadial : (fderiv ℝ F p (0,1)).2 = (α / ψ^2) * A.1 := by
      have hVec : ((1,1) : QuotientPoint) - (1,-1) = (2 : ℝ) • ((0,1) : QuotientPoint) := by
        apply Prod.ext <;> norm_num [Prod.smul_mk]
      have hImage := congrArg (fderiv ℝ F p) hVec
      rw [map_sub,map_smul] at hImage
      have h := congrArg Prod.snd hImage
      change A.2 - B.2 = 2 * (fderiv ℝ F p (0,1)).2 at h
      rw [hA,hB,← hSame] at h
      linarith only [h]
    have hFLine : HasDerivAt (fun s => F (t,s)) (fderiv ℝ F p (0,1)) 0 :=
      (hDiff p hp).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' 0))
    have hRadiusLine : HasDerivAt (fun s => (F (t,s)).2) (fderiv ℝ F p (0,1)).2 0 := by
      simpa using hFLine.hasFDerivAt.snd.hasDerivAt
    have hPsiSmooth := (singleton_profiles_smooth S).1.contDiffAt
      ((D.regular.1.prod isOpen_univ).mem_nhds
        (show F p ∈ D.slab ×ˢ (univ : Set ℝ) from ⟨hDate p hp,mem_univ _⟩))
    have hPsiLine := (hPsiSmooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hFLine
    have hDerivative := ((hPsiLine.pow 2).mul hRadiusLine).deriv
    change deriv (fun s => r (t,s)) 0 =
      _ * (F p).2 + ψ^2 * (fderiv ℝ F p (0,1)).2 at hDerivative
    rw [hZero,mul_zero,zero_add,hRadial] at hDerivative
    have hψ : ψ ≠ 0 := (hPsiPositive p hp).ne'
    have hDeriv : deriv (fun s => r (t,s)) 0 = α * A.1 :=
      hDerivative.trans (by field_simp [hψ])
    change α^2 * A.1 * B.1 = (deriv (fun s => r (t,s)) 0)^2
    rw [← hSame,hDeriv]
    ring

end QG.Scalar.Measurements.Stations
