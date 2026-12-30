import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousNorm
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual
import QG.Scalar.Geometry.MassVariation.MassRayCompactHessianOrbit
import QG.Scalar.Geometry.MassVariation.MassRayCompactStrongInverse

/-! Pass compact-date value and rate estimates through the actual ADM
Hessian to the completed order-six inverse. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private ratePowerExponent from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
open private rateDegree fieldHessianCoefficient_scale from QG.Scalar.Geometry.MassVariation.MassRaySecantMultipliers

/-- Uniform ordered value sup norms and rate L³ norms on a compact date
set give uniform Lebesgue bounds for every fixed spatial Hessian word. -/
theorem continuation_centre_hessian_spatialWord_bound_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (hvalues : ∀ w : List Axis, ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x,
      ‖spatialDifferentialWord (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) w x‖ ≤ C)
    (hrates : ∀ w : List Axis, ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      lpNorm (spatialDifferentialWord (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) w)
        3 volume ≤ C)
    (i j : AuxiliaryJet) (w : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
        (coefficientExponent i j) volume ≤ C := by
  let U := {v : ValueCoordinates | 0 < (DensityValues.ofCoords v).metric.det}
  have hU : IsOpen U := isOpen_lt continuous_const valueCoord_det_continuous
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let S := Metric.closedBall (0 : ValueCoordinates) R ∩
    {v : ValueCoordinates | 1 ≤ (DensityValues.ofCoords v).metric.det}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const valueCoord_det_continuous)
  have hSU : S ⊆ U := fun v hs => show 0 < (DensityValues.ofCoords v).metric.det from
    zero_lt_one.trans_le hs.2
  let F (z : ValueCoordinates × RateCoordinates) := fieldHessianCoefficient units z (i,j)
  have hF (v : ValueCoordinates) (hv : v ∈ U) (d : RateCoordinates) (n : ℕ) :
      ContDiffAt ℝ n F (v,d) := densityJetCoefficient_contDiffAt_coords units (v,d) hv i j n
  let v (t : K) (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let d (t : K) (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
  have hvS (t : K) (x : Space3) : v t x ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (hR t t.2 x).1,(hR t t.2 x).2⟩
  have hm : rateDegree i j ≤ 2 := by rcases i with i | i <;> rcases j with j | j <;> norm_num [rateDegree]
  have hv (l : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t, ∀ x, ‖spatialDifferentialWord (v t) l x‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := hvalues l
    exact ⟨C,hC,fun t => h t t.2⟩
  have hd (l : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t, lpNorm (spatialDifferentialWord (d t) l) 3 volume ≤ C := by
    obtain ⟨C,hC,h⟩ := hrates l
    exact ⟨C,hC,fun t => h t t.2⟩
  obtain ⟨C,hC,h⟩ := homogeneous_spatialWord_lpNorm_bound hm hU hS hSU hF
    (fun v hv d q => fieldHessianCoefficient_scale units v d hv q i j) v d
    (fun t => continuation_centre_value_spatialJetMemLp A t)
    (fun t => continuation_centre_rate_spatialJetMemLp A t) hvS hv hd w
  have hp : ratePowerExponent (rateDegree i j) = coefficientExponent i j := by
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have he (t : K) : (fun x => F (v t x,d t x)) = canonicalHessianKernel units (A.y t) (A.a t) i j := by
    funext x
    have hv' (V : DensityValues) : DensityValues.ofCoords V.coords = V := by cases V; rfl
    have hd' (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
    simp only [F,v,d,fieldHessianCoefficient,hv',hd',canonicalHessianKernel]
  exact ⟨C,hC,fun t ht => by simpa only [he,hp] using h ⟨t,ht⟩⟩

/-- The continuation's weak inverse gives a uniform completed inverse once
its actual value and rate norms satisfy the compact-date word bounds. -/
theorem continuation_centre_uniform_strong_inverse_of_value_rate_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (hvalues : ∀ w : List Axis, ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x,
      ‖spatialDifferentialWord (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) w x‖ ≤ C)
    (hrates : ∀ w : List Axis, ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      lpNorm (spatialDifferentialWord (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) w)
        3 volume ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ T₆ : (AuxiliarySlot → ScalarCompletion 6) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion 6),
      (∀ z, strongAuxiliaryForget (T₆ z) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget z)) ∧
      ‖T₆.symm.toContinuousLinearMap‖ ≤ C := by
  classical
  let L := AuxiliaryJet × AuxiliaryJet × Orders 6
  have H (p : L) := continuation_centre_hessian_spatialWord_bound_on_compact A hK hvalues hrates
    p.1 p.2.1 (List.ofFn p.2.2.2)
  choose C hC h using H
  let B := ∑ p : L, C p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hC p
  have hjet (t : ℝ) (ht : t ∈ K) (i j : AuxiliaryJet) (w : List Axis) (hw : w.length ≤ 6) :
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
        (coefficientExponent i j) volume ≤ B := by
    let p : L := (i,j,⟨⟨w.length,Nat.lt_succ_of_le hw⟩,w.get⟩)
    exact (by simpa only [p,List.ofFn_get] using h p t ht :
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
          (coefficientExponent i j) volume ≤ C p).trans
      (Finset.single_le_sum (fun q _ => hC q) (Finset.mem_univ p))
  obtain ⟨M,hM,hshift⟩ := continuation_centre_hessian_shift_bound_of_spatialWord_bounds A hB hjet
  exact continuation_centre_uniform_strong_inverse_of_shift_bounds A hK hM hshift

end QG.Scalar.Geometry.Dirichlet
