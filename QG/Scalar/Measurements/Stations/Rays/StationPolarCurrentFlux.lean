import QG.Scalar.Measurements.Stations.Rays.StationSeamCurrent
import QG.Scalar.Measurements.Stations.Rays.StationPolarSwitch
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! Conservation of the polar Green current between a cut and the future null cap. -/

noncomputable section

open MeasureTheory Set Matrix QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private seedMaster_graphFlux_mono from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-- The conserved polar current gives equal canonical cut and characteristic cap pairings. -/
theorem stationPolarCurrentFlux {ι : Type} [Fintype ι] {d : ℝ} (hd : 0 < d)
    {A V : ℝ × ℝ → Matrix ι ι ℝ} {T Y : ℝ × ℝ → ι → ℝ}
    (h : ∀ p ∈ seedMasterGraphTriangle 1 d, 0 < p.2 →
      DifferentiableAt ℝ A p ∧ (A p)ᵀ = -A p ∧ V p - (V p)ᵀ = (2 : ℝ) • fderiv ℝ A p (-1,1) ∧
      ContDiffAt ℝ 2 T p ∧ stationPolarOperator A V T p = 0 ∧
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A V Y p = 0) :
    let dt := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
    let dx := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
    let J := fun z => facePolarCurrent (A z) (T z) (dt T z) (dx T z) (Y z) (dt Y z) (dx Y z)
    ContinuousOn J (seedMasterGraphTriangle 1 d) →
    (∀ s ∈ Icc 0 d, (J (s,0)).2 = 0) →
    (∀ p ∈ seedMasterGraphTriangle 1 d, 0 < p.2 → ContDiffAt ℝ 1 J p) →
    (∫ r in (0:ℝ)..d, T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
      facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r)) =
    ∫ r in (0:ℝ)..d, -(T (d-r,r) ⬝ᵥ fderiv ℝ Y (d-r,r) (-1,1) -
      fderiv ℝ T (d-r,r) (-1,1) ⬝ᵥ Y (d-r,r)) := by
  intro dt dx J hContinuous hAxis hRegular
  let E (p : ℝ × ℝ) := (J p).1
  let F (p : ℝ × ℝ) := (J p).2
  have hEc : ContinuousOn E (seedMasterGraphTriangle 1 d) := hContinuous.fst
  have hFc : ContinuousOn F (seedMasterGraphTriangle 1 d) := hContinuous.snd
  have hReg (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 d) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p :=
    ⟨(hRegular p hp hr).fst,(hRegular p hp hr).snd⟩
  have hDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 d) (hr : 0 < p.2) :
      angularSliceDeriv E p + radialSliceDeriv F p = 0 := by
    obtain ⟨hA,hSkew,hV,hT,hEqT,hY,hEqY⟩ := h p hp hr
    have hGreen := stationSeamCurrent (T := T) (Y := Y) hA hT hY hSkew hV
    change fderiv ℝ E p (1,0) + fderiv ℝ F p (0,1) =
      T p ⬝ᵥ stationPolarOperator A V Y p - stationPolarOperator A V T p ⬝ᵥ Y p at hGreen
    have hSmooth := hReg p hp hr
    rw [angularSliceDeriv_eq hSmooth.1.differentiableAt_one,
      radialSliceDeriv_eq hSmooth.2.differentiableAt_one]
    simpa only [hEqT,hEqY,dotProduct_zero,zero_dotProduct,sub_self] using hGreen
  have hFlux : (∫ r in (0:ℝ)..d, E (0,r)) = ∫ r in (0:ℝ)..d, E (d-r,r) + F (d-r,r) := by
    apply le_antisymm
    · simpa only [one_mul] using seedMaster_graphFlux_mono (s := 1) zero_lt_one hd E F E F hEc hFc
        (fun s hs => hAxis s (by simpa only [one_mul] using hs))
        (fun _ _ _ => ⟨rfl,rfl⟩) hReg (fun p hp hr => le_of_eq (hDiv p hp hr).symm)
    · have hNeg := seedMaster_graphFlux_mono (s := 1) zero_lt_one hd (-E) (-F) (-E) (-F)
        hEc.neg hFc.neg
        (fun s hs => by
          change -F (s,0) = 0
          rw [show F (s,0) = 0 from hAxis s (by simpa only [one_mul] using hs),neg_zero])
        (fun _ _ _ => ⟨rfl,rfl⟩)
        (fun p hp hr => ⟨(hReg p hp hr).1.neg,(hReg p hp hr).2.neg⟩)
        (fun p hp hr => by
          simp only [angularSliceDeriv,radialSliceDeriv,Pi.neg_apply,deriv.fun_neg,← neg_add]
          change 0 ≤ -(angularSliceDeriv E p + radialSliceDeriv F p)
          rw [hDiv p hp hr,neg_zero])
      simpa only [one_mul,Pi.neg_apply,← neg_add,intervalIntegral.integral_neg,neg_le_neg_iff]
        using hNeg
  have hIntegral {f g : ℝ → ℝ} (hEq : ∀ r ∈ Ioo 0 d, f r = g r) :
      (∫ r in (0:ℝ)..d, f r) = ∫ r in (0:ℝ)..d, g r := by
    rw [intervalIntegral.integral_of_le hd.le,intervalIntegral.integral_of_le hd.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hEq
  calc
    _ = ∫ r in (0:ℝ)..d, E (0,r) := by
      apply hIntegral
      intro r hr
      have hNonneg : 0 ≤ 1 * (d-r) := by simpa only [one_mul] using sub_nonneg.mpr hr.2.le
      have hp : (0,r) ∈ seedMasterGraphTriangle 1 d :=
        ⟨⟨hr.1.le,hr.2.le⟩,le_rfl,hNonneg⟩
      exact (facePolarCurrent_time (A (0,r)) (h (0,r) hp hr.1).2.1 _ _ _ _ _ _).symm
    _ = ∫ r in (0:ℝ)..d, E (d-r,r) + F (d-r,r) := hFlux
    _ = _ := by
      apply hIntegral
      intro r hr
      rw [show ((-1,1) : ℝ × ℝ) = (0,1) - (1,0) by ext <;> norm_num,map_sub,map_sub]
      exact facePolarCurrent_futureCap (A (d-r,r)) (T (d-r,r)) (dt T (d-r,r)) (dx T (d-r,r))
        (Y (d-r,r)) (dt Y (d-r,r)) (dx Y (d-r,r))

end QG.Scalar.Measurements.Stations
