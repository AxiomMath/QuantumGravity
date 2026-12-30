import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentAxis
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentForced
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphComparison

/-! Cut energy of a forced field with zero data on the tilted graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterGraph_map_mem from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

/-- A squared residual with additive error `H` and zero tilted graph data
gives a cut energy of order `s * H`, uniformly in the finite family. -/
theorem seedMaster_graphEnergyForced {ι : Type*} [Fintype ι]
    (D k : QuotientPoint → ℝ) (a : ι → ℝ) (B s R H : ℝ)
    (Y Y₀ : ι → QuotientPoint → ℝ) (Ω : Set QuotientPoint)
    (hΩ : IsOpen Ω) (hTriangle : seedMasterGraphTriangle s R ⊆ Ω)
    (hD : ∀ p ∈ Ω, ContDiffAt ℝ 1 D p) (hk : ∀ p ∈ Ω, ContDiffAt ℝ 1 k p)
    (hY : ∀ i p, p ∈ Ω → 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (hY₀ : ∀ i p, p ∈ Ω → p.2 = 0 → ContDiffAt ℝ 1 (Y₀ i) p)
    (hFactor : ∀ i p, p ∈ Ω → 0 < p.2 → Y i p = p.2 * Y₀ i p)
    (hs : 0 < s) (hR : 0 < R) (hB : 1 ≤ B) (hsB : s * B ≤ 1/2) (hH : 0 ≤ H)
    (ha : ∀ i, 0 ≤ a i)
    (hBounds : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      (B⁻¹ ≤ D p ∧ D p ≤ B) ∧ (B⁻¹ ≤ k p ∧ k p ≤ B) ∧
      |angularSliceDeriv D p| ≤ B ∧ |angularSliceDeriv k p| ≤ B)
    (hResidual : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
        B * (∑ i, ((Y i p)^2 + (radialSliceDeriv (Y i) p)^2)) + H)
    (hZero : ∀ i r, r ∈ Ioc 0 R →
      let p : QuotientPoint := (s * (R - r),r)
      Y i p = 0 ∧ radialSliceDeriv (Y i) p = 0 ∧ angularSliceDeriv (Y i) p = 0) :
    (∫ r in (0 : ℝ)..R, ∑ i, seedMasterEnergy D k (a i) (Y i) (0,r)) ≤
      Real.exp ((3*B+2)*R)*R*s*H := by
  let A := seedMasterGraphTriangle s R
  let E (p : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) p
  let E' (p : QuotientPoint) := E p + s*H
  let F (p : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) p
  let C := (3*B+2)/s
  let g (r : ℝ) : QuotientPoint := (s * (R - r),r)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hShift : 0 ≤ s*H := mul_nonneg hs.le hH
  have hC : 0 ≤ C := div_nonneg (by positivity) hs.le
  obtain ⟨E₀,F₀,hE₀,hF₀,hAxis,hMatch⟩ := seedMasterCurrent_axis_modes Ω A hΩ hTriangle
    (fun _ hp => hp.1.1) D k a Y Y₀ hD hk
    (fun i p hp hr => (hY i p hp hr).of_le (by decide)) hY₀ hFactor
  have hCutPoint (r : ℝ) (hr : r ∈ Icc 0 R) : (0,r) ∈ A := by
    simpa only [zero_mul] using seedMasterGraph_map_mem hs.le ⟨le_rfl,zero_le_one⟩ hr
  have hCutPos (r : ℝ) (hr : r ∈ Ioc 0 R) : 0 ≤ E (0,r) := by
    obtain ⟨hd,hk',_,_⟩ := hBounds (0,r) (hCutPoint r ⟨hr.1.le,hr.2⟩) hr.1
    have hd₀ := (inv_nonneg.mpr hB₀).trans hd.1
    have hk₀ := (inv_nonneg.mpr hB₀).trans hk'.1
    apply Finset.sum_nonneg
    intro i _
    unfold seedMasterEnergy
    have hi := ha i
    positivity
  have hGraph (r : ℝ) (hr : r ∈ Ioc 0 R) : E' (g r) + s * F (g r) = s * H := by
    have hE (i : ι) : seedMasterEnergy D k (a i) (Y i) (g r) = 0 := by
      obtain ⟨hy,hyr,_⟩ := hZero i r hr
      change Y i (g r) = 0 at hy
      change radialSliceDeriv (Y i) (g r) = 0 at hyr
      simp [seedMasterEnergy,hy,hyr]
    have hF (i : ι) : seedMasterFlux D (Y i) (g r) = 0 := by
      have hyu : angularSliceDeriv (Y i) (g r) = 0 := (hZero i r hr).2.2
      simp [seedMasterFlux,hyu]
    simp [E',E,F,hE,hF]
  have hCurrent (p : QuotientPoint) (hp : p ∈ A) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 E' p ∧ ContDiffAt ℝ 1 F p ∧
        |angularSliceDeriv E' p + radialSliceDeriv F p| ≤ C*(E' p + s*F p) := by
    obtain ⟨hd,hk',hDu,hku⟩ := hBounds p hp hr
    have hMem := hTriangle hp
    exact seedMasterCurrent_forced D k a B s H Y hr hB hd hk' hs hsB hH ha
      (hD p hMem) (hk p hMem) (fun i => hY i p hMem hr) hDu hku (hResidual p hp hr)
  have hAxisZero (u : ℝ) (hu : u ∈ Icc 0 (s*R)) : F₀ (u,0) = 0 := by
    have hPoint : (u,0) ∈ A :=
      ⟨⟨le_rfl,hR.le⟩,hu.1,by simpa only [sub_zero] using hu.2⟩
    exact (hAxis (u,0) hPoint rfl).2
  have hComparison := (seedMaster_graphEnergyComparison hs hR hC E' F
    (fun p => E₀ p + s*H) F₀ (hE₀.add continuousOn_const) hF₀ hAxisZero
    (fun p hp hr => ⟨congrArg (· + s*H) (hMatch p hp hr).1,(hMatch p hp hr).2⟩)
    (fun p hp hr => ⟨(hCurrent p hp hr).1,(hCurrent p hp hr).2.1⟩)
    (fun r hr => add_nonneg (hCutPos r hr) hShift)
    (fun r hr => (hGraph r hr).symm ▸ hShift)
    (fun p hp hr => (hCurrent p hp hr).2.2)).1
  have hGraphInt : (∫ r in (0 : ℝ)..R, E' (g r) + s * F (g r)) = R*s*H := by
    calc
      _ = ∫ _ in (0 : ℝ)..R, s*H := by
        apply intervalIntegral.integral_congr_ae
        exact Eventually.of_forall fun r hr => hGraph r (by simpa only [uIoc_of_le hR.le] using hr)
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_assoc]
  change Real.exp (-(C*s*R)) * (∫ r in (0 : ℝ)..R, E' (0,r)) ≤
    ∫ r in (0 : ℝ)..R, E' (g r) + s * F (g r) at hComparison
  rw [hGraphInt] at hComparison
  have hCutInt : IntervalIntegrable (fun r => E (0,r)) volume 0 R := by
    have hCont : ContinuousOn (fun r => E₀ (0,r)) (Icc 0 R) :=
      hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hCutPoint
    refine (hCont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0 : ℝ) R))] with r hr
    rw [uIoc_of_le hR.le] at hr
    exact (hMatch (0,r) (hCutPoint r ⟨hr.1.le,hr.2⟩) hr.1).1
  have hCutLe : (∫ r in (0 : ℝ)..R, E (0,r)) ≤ ∫ r in (0 : ℝ)..R, E' (0,r) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hR.le hCutInt (hCutInt.add intervalIntegrable_const)
      (fun r _ => le_add_of_nonneg_right hShift)
  have hScale : C*s*R = (3*B+2)*R := by
    dsimp only [C]
    rw [div_mul_cancel₀ _ hs.ne']
  have hScaled := mul_le_mul_of_nonneg_left hComparison (Real.exp_pos (C*s*R)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,hScale] at hScaled
  exact hCutLe.trans (hScaled.trans_eq (by ring))

end QG.Scalar.Laboratory
