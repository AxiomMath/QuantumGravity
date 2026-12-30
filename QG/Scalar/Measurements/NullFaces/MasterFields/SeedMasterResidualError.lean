import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent

/-! The residual cost of subtracting a target that vanishes near the axis. -/

noncomputable section

open Filter QG.ScalarModel.Null Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_angular_smooth seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

private theorem seedMasterResidualError_angular_congr {f g : QuotientPoint → ℝ} {p : QuotientPoint}
    (h : f =ᶠ[𝓝 p] g) : angularSliceDeriv f p = angularSliceDeriv g p :=
  (h.comp_tendsto
    (show Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) from
      (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq

private theorem seedMasterResidualError_zero_germ (D k : QuotientPoint → ℝ) (a : ℝ)
    {T : QuotientPoint → ℝ} {p : QuotientPoint} (hT : T =ᶠ[𝓝 p] 0) :
    T p = 0 ∧ radialSliceDeriv T p = 0 ∧ seedMasterResidual D k a T p = 0 := by
  have hNear := eventually_eventuallyEq_nhds.mpr hT
  have hRadZero (q : QuotientPoint) : radialSliceDeriv (0 : QuotientPoint → ℝ) q = 0 :=
    deriv_const _ _
  have hAngZero (q : QuotientPoint) : angularSliceDeriv (0 : QuotientPoint → ℝ) q = 0 :=
    deriv_const _ _
  have hRad : radialSliceDeriv T =ᶠ[𝓝 p] 0 := hNear.mono fun q hq =>
    (seedMasterReduced_radial_congr hq).trans (hRadZero q)
  have hAng : angularSliceDeriv T =ᶠ[𝓝 p] 0 := hNear.mono fun q hq =>
    (seedMasterResidualError_angular_congr hq).trans (hAngZero q)
  have hFlux : (fun q => D q * radialSliceDeriv T q) =ᶠ[𝓝 p] 0 := hRad.mono fun q hq => by
    change D q * radialSliceDeriv T q = 0
    rw [show radialSliceDeriv T q = 0 from hq, mul_zero]
  have hVal : T p = 0 := hT.eq_of_nhds
  refine ⟨hVal,hRad.eq_of_nhds,?_⟩
  rw [seedMasterResidual, seedMasterReduced_radial_congr hAng,
    seedMasterReduced_radial_congr hFlux, hRadZero, hVal]
  ring

private theorem seedMasterResidualError_continuousAt (D k T : QuotientPoint → ℝ) (a : ℝ)
    {p : QuotientPoint} (hr : p.2 ≠ 0) (hD : ContDiffAt ℝ 1 D p)
    (hk : ContDiffAt ℝ 1 k p) (hT : ContDiffAt ℝ 2 T p) :
    ContinuousAt (seedMasterResidual D k a T) p := by
  have hMix := (radialSliceDeriv_contDiffAt (m := 0) (seedMasterReduced_angular_smooth hT)).continuousAt
  have hFlux := (radialSliceDeriv_contDiffAt (m := 0)
    (hD.mul (radialSliceDeriv_contDiffAt (m := 1) hT))).continuousAt
  have hRadius : ContinuousAt (Prod.snd : QuotientPoint → ℝ) p := continuous_snd.continuousAt
  have hPot := ((hk.continuousAt.const_mul a).div (hRadius.pow 2) (pow_ne_zero 2 hr)).mul hT.continuousAt
  exact ((hMix.const_mul 2).sub hFlux).add hPot

/-- The target cost on a compact set is finite and can be chosen to vanish
when the target is zero. The axis is covered by the zero germ of the target. -/
theorem seedMasterResidualError_compact (A : Set QuotientPoint) (hA : IsCompact A)
    (D k : QuotientPoint → ℝ) (a B : ℝ) (hB : 0 ≤ B) (T : QuotientPoint → ℝ)
    (hD : ∀ p ∈ A, ContDiffAt ℝ 1 D p) (hk : ∀ p ∈ A, ContDiffAt ℝ 1 k p)
    (hT : ContDiff ℝ 2 T) (hAxis : ∀ p, p.2 = 0 → T =ᶠ[𝓝 p] 0) :
    ∃ H : ℝ, 0 ≤ H ∧ (T = 0 → H = 0) ∧ ∀ p ∈ A,
      4*B*((T p)^2+(radialSliceDeriv T p)^2)+2*(seedMasterResidual D k a T p)^2 ≤ H := by
  classical
  let cost (p : QuotientPoint) :=
    4*B*((T p)^2+(radialSliceDeriv T p)^2)+2*(seedMasterResidual D k a T p)^2
  have hCostZero (p : QuotientPoint) (hZero : T =ᶠ[𝓝 p] 0) : cost p = 0 := by
    obtain ⟨hVal,hRad,hRes⟩ := seedMasterResidualError_zero_germ D k a hZero
    dsimp only [cost]
    rw [hVal,hRad,hRes]
    ring
  by_cases hZero : T = 0
  · refine ⟨0,le_rfl,fun _ => rfl,fun p _ => ?_⟩
    exact (hCostZero p (by rw [hZero])).le
  · have hCostCont : ContinuousOn cost A := by
      intro p hp
      by_cases hr : p.2 = 0
      · have hGerm : cost =ᶠ[𝓝 p] 0 := (eventually_eventuallyEq_nhds.mpr (hAxis p hr)).mono hCostZero
        exact ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hGerm).continuousWithinAt
      · have hTₚ : ContDiffAt ℝ 2 T p := hT.contDiffAt
        have hRad := (radialSliceDeriv_contDiffAt (m := 1) hTₚ).continuousAt
        have hRes := seedMasterResidualError_continuousAt D k T a hr (hD p hp) (hk p hp) hTₚ
        exact ((((hTₚ.continuousAt.pow 2).add (hRad.pow 2)).const_mul (4*B)).add
          ((hRes.pow 2).const_mul 2)).continuousWithinAt
    obtain ⟨H,hH⟩ := hA.exists_bound_of_continuousOn hCostCont
    refine ⟨max H 0,le_max_right _ _,fun h => (hZero h).elim,fun p hp => ?_⟩
    have hNonneg : 0 ≤ cost p := by dsimp only [cost]; positivity
    exact ((Real.norm_of_nonneg hNonneg).ge.trans (hH p hp)).trans (le_max_left _ _)

private theorem seedMasterResidualError_sub (D k : QuotientPoint → ℝ) (a : ℝ)
    (Y T : QuotientPoint → ℝ) {p : QuotientPoint} (hD : ContDiffAt ℝ 1 D p)
    (hY : ContDiffAt ℝ 2 Y p) (hT : ContDiffAt ℝ 2 T p) :
    radialSliceDeriv (Y-T) p = radialSliceDeriv Y p - radialSliceDeriv T p ∧
      seedMasterResidual D k a (Y-T) p = seedMasterResidual D k a Y p - seedMasterResidual D k a T p := by
  have hNear := (hY.eventually (by norm_num)).and (hT.eventually (by norm_num))
  have hRadAt (q : QuotientPoint) (hYq : ContDiffAt ℝ 2 Y q) (hTq : ContDiffAt ℝ 2 T q) :
      radialSliceDeriv (Y-T) q = radialSliceDeriv Y q - radialSliceDeriv T q :=
    ((seedUpper_sliceR (hYq.differentiableAt two_ne_zero)).fun_sub
      (seedUpper_sliceR (hTq.differentiableAt two_ne_zero))).deriv
  have hRad : radialSliceDeriv (Y-T) =ᶠ[𝓝 p] fun q => radialSliceDeriv Y q - radialSliceDeriv T q :=
    hNear.mono fun q hq => hRadAt q hq.1 hq.2
  have hAng : angularSliceDeriv (Y-T) =ᶠ[𝓝 p] fun q => angularSliceDeriv Y q - angularSliceDeriv T q :=
    hNear.mono fun _ hq => ((seedUpper_sliceU (hq.1.differentiableAt two_ne_zero)).fun_sub
      (seedUpper_sliceU (hq.2.differentiableAt two_ne_zero))).deriv
  have hFlux : (fun q => D q * radialSliceDeriv (Y-T) q) =ᶠ[𝓝 p]
      fun q => D q * radialSliceDeriv Y q - D q * radialSliceDeriv T q := hRad.mono fun q hq => by
    dsimp only at hq ⊢
    rw [hq, mul_sub]
  have hMixed : radialSliceDeriv (fun q => angularSliceDeriv Y q-angularSliceDeriv T q) p =
      radialSliceDeriv (angularSliceDeriv Y) p - radialSliceDeriv (angularSliceDeriv T) p :=
    ((seedUpper_sliceR (seedMasterReduced_angular_smooth hY).differentiableAt_one).fun_sub
      (seedUpper_sliceR (seedMasterReduced_angular_smooth hT).differentiableAt_one)).deriv
  have hFluxDeriv : radialSliceDeriv (fun q => D q*radialSliceDeriv Y q-D q*radialSliceDeriv T q) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv Y q) p -
        radialSliceDeriv (fun q => D q*radialSliceDeriv T q) p := by
    have hYr := (radialSliceDeriv_contDiffAt (m := 1) hY).differentiableAt_one
    have hTr := (radialSliceDeriv_contDiffAt (m := 1) hT).differentiableAt_one
    exact ((seedUpper_sliceR (hD.differentiableAt_one.mul hYr)).fun_sub
      (seedUpper_sliceR (hD.differentiableAt_one.mul hTr))).deriv
  refine ⟨hRadAt p hY hT,?_⟩
  simp only [seedMasterResidual, Pi.sub_apply]
  rw [seedMasterReduced_radial_congr hAng,hMixed,seedMasterReduced_radial_congr hFlux,hFluxDeriv]
  ring

/-- Subtracting the target fields costs the sum of their separate bounds
while retaining the summed residual estimate on the corrected family. -/
theorem seedMasterResidualError_sub_modes {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (B : ℝ) (a H : ι → ℝ) (Y T : ι → QuotientPoint → ℝ) {p : QuotientPoint}
    (hD : ContDiffAt ℝ 1 D p) (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hT : ∀ i, ContDiffAt ℝ 2 (T i) p) (hB : 0 ≤ B)
    (hCost : ∀ i, 4*B*((T i p)^2+(radialSliceDeriv (T i) p)^2)+
      2*(seedMasterResidual D k (a i) (T i) p)^2 ≤ H i)
    (hRes : ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
      B * ∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) :
    ∑ i, (seedMasterResidual D k (a i) (Y i-T i) p)^2 ≤
      4*B * (∑ i, (((Y i-T i) p)^2+(radialSliceDeriv (Y i-T i) p)^2)) + ∑ i, H i := by
  let X (i : ι) := Y i-T i
  let size (Z : QuotientPoint → ℝ) := (Z p)^2+(radialSliceDeriv Z p)^2
  let res (i : ι) (Z : QuotientPoint → ℝ) := seedMasterResidual D k (a i) Z p
  have hSub (i : ι) := seedMasterResidualError_sub D k (a i) (Y i) (T i) hD (hY i) (hT i)
  have hResSub (i : ι) : (res i (X i))^2 ≤ 2*(res i (Y i))^2+2*(res i (T i))^2 := by
    dsimp only [res,X]
    rw [(hSub i).2]
    nlinarith only [sq_nonneg (res i (Y i)+res i (T i))]
  have hSize (i : ι) : size (Y i) ≤ 2*size (X i)+2*size (T i) := by
    simp only [size,X,Pi.sub_apply,(hSub i).1]
    nlinarith only [sq_nonneg (Y i p-2*T i p),
      sq_nonneg (radialSliceDeriv (Y i) p-2*radialSliceDeriv (T i) p)]
  change ∑ i, (res i (X i))^2 ≤ 4*B*(∑ i, size (X i))+∑ i, H i
  calc
    _ ≤ ∑ i, (2*(res i (Y i))^2+2*(res i (T i))^2) := Finset.sum_le_sum fun i _ => hResSub i
    _ = 2*(∑ i, (res i (Y i))^2)+2*(∑ i, (res i (T i))^2) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ 2*B*(∑ i, size (Y i))+2*(∑ i, (res i (T i))^2) := by
      rw [mul_assoc 2 B]
      exact add_le_add (mul_le_mul_of_nonneg_left hRes (by norm_num)) le_rfl
    _ = ∑ i, (2*B*size (Y i)+2*(res i (T i))^2) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ ∑ i, (4*B*size (X i)+H i) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ 2*B*(2*size (X i)+2*size (T i))+2*(res i (T i))^2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hSize i) (by positivity)) le_rfl
        _ = 4*B*size (X i)+(4*B*size (T i)+2*(res i (T i))^2) := by ring
        _ ≤ _ := add_le_add le_rfl (hCost i)
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_add_distrib]

end QG.Scalar.Laboratory
