import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphComparison

/-! Transfer of the finite-mode energy from the cut to the areal graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_angular_smooth from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private seedMasterGraph_map_mem from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The graph norm includes both first derivatives and the full angular weight.
It is integrable up to the axis, and the comparison constants are independent
of the number of modes and their angular coefficients. -/
theorem seedMaster_graphEnergyModes {ι : Type*} [Fintype ι]
    (D k : QuotientPoint → ℝ) (a : ι → ℝ) (B s R : ℝ) (Y : ι → QuotientPoint → ℝ)
    (E₀ F₀ : QuotientPoint → ℝ) (hs : 0 < s) (hR : 0 < R) (hB : 1 ≤ B)
    (hsB : s * B ≤ 1/2) (ha : ∀ i, 0 ≤ a i)
    (hBounds : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      (B⁻¹ ≤ D p ∧ D p ≤ B) ∧ (B⁻¹ ≤ k p ∧ k p ≤ B) ∧
      |angularSliceDeriv D p| ≤ B ∧ |angularSliceDeriv k p| ≤ B)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      ContDiffAt ℝ 1 D p ∧ ContDiffAt ℝ 1 k p ∧ ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hResidual : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
        B * ∑ i, ((Y i p)^2 + (radialSliceDeriv (Y i) p)^2))
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle s R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle s R))
    (hAxis : ∀ u ∈ Icc 0 (s * R), F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      E₀ p = (∑ i, seedMasterEnergy D k (a i) (Y i) p) ∧ F₀ p = ∑ i, seedMasterFlux D (Y i) p) :
    let E (p : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) p
    let p (r : ℝ) : QuotientPoint := (s * (R - r),r)
    let N (r : ℝ) := ∑ i, ((radialSliceDeriv (Y i) (p r))^2 + (angularSliceDeriv (Y i) (p r))^2 +
      (1 + a i / (p r).2^2) * (Y i (p r))^2)
    let C := (3 * B + 2) / min (1 / (2 * B)) s
    let cut := ∫ r in (0 : ℝ)..R, E (0,r)
    IntervalIntegrable N volume 0 R ∧
      Real.exp (-(C * s * R)) * cut ≤ (2 * B + 3 * s) * (∫ r in (0 : ℝ)..R, N r) ∧
      min (1 / (2 * B)) s * (∫ r in (0 : ℝ)..R, N r) ≤ Real.exp (C * s * R) * cut := by
  intro E p N C cut
  let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
  let Q (r : ℝ) := E (p r) + s * F (p r)
  let Q₀ (r : ℝ) := E₀ (p r) + s * F₀ (p r)
  let l := min (1 / (2 * B)) s
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  have hl : 0 < l := lt_min (by positivity) hs
  have hC : 0 ≤ C := by exact div_nonneg (by positivity) hl.le
  have hp (r : ℝ) (hr : r ∈ Icc 0 R) : p r ∈ seedMasterGraphTriangle s R := by
    simpa only [p,one_mul] using seedMasterGraph_map_mem hs.le ⟨zero_le_one,le_rfl⟩ hr
  have hTilt (r : ℝ) (hr : r ∈ Ioc 0 R) : l * N r ≤ Q r ∧ Q r ≤ (2 * B + 3 * s) * N r := by
    obtain ⟨hd,hk,_,_⟩ := hBounds (p r) (hp r ⟨hr.1.le,hr.2⟩) hr.1
    exact seedMasterCurrent_tilted_modes D k a B s Y hr.1 hB hd hk hs hsB ha
  have hNpos (r : ℝ) : 0 ≤ N r := by
    apply Finset.sum_nonneg
    intro i _
    have hi := ha i
    positivity
  have hCutPos (r : ℝ) (hr : r ∈ Ioc 0 R) : 0 ≤ E (0,r) := by
    have hq : (0,r) ∈ seedMasterGraphTriangle s R := by
      simpa only [zero_mul] using seedMasterGraph_map_mem hs.le ⟨le_rfl,zero_le_one⟩ ⟨hr.1.le,hr.2⟩
    obtain ⟨hd,hk,_,_⟩ := hBounds (0,r) hq hr.1
    have hd₀ := (inv_nonneg.mpr hBPos.le).trans hd.1
    have hk₀ := (inv_nonneg.mpr hBPos.le).trans hk.1
    apply Finset.sum_nonneg
    intro i _
    unfold seedMasterEnergy
    have hi := ha i
    positivity
  have hCurrReg (q : QuotientPoint) (hq : q ∈ seedMasterGraphTriangle s R) (hr : 0 < q.2) :
      ContDiffAt ℝ 1 E q ∧ ContDiffAt ℝ 1 F q := by
    obtain ⟨hd,hk,hy⟩ := hRegular q hq hr
    have hCurr (i : ι) := seedMasterCurrent_identity D k (a i) (Y i) hr hd hk (hy i)
    exact ⟨ContDiffAt.sum (fun i _ => (hCurr i).1),ContDiffAt.sum (fun i _ => (hCurr i).2.1)⟩
  have hDiv (q : QuotientPoint) (hq : q ∈ seedMasterGraphTriangle s R) (hr : 0 < q.2) :
      |angularSliceDeriv E q + radialSliceDeriv F q| ≤ C * (E q + s * F q) := by
    obtain ⟨hd,hk,hdu,hku⟩ := hBounds q hq hr
    obtain ⟨hdd,hkd,hy⟩ := hRegular q hq hr
    exact seedMasterCurrent_divergence_modes D k a B s Y hr hB hd hk hs hsB ha hdd hkd hy hdu hku
      (hResidual q hq hr)
  have hTransfer : Real.exp (-(C * s * R)) * cut ≤ (∫ r in (0 : ℝ)..R, Q r) ∧
      (∫ r in (0 : ℝ)..R, Q r) ≤ Real.exp (C * s * R) * cut :=
    seedMaster_graphEnergyComparison hs hR hC E F E₀ F₀ hE₀ hF₀ hAxis hMatch hCurrReg hCutPos
      (fun r hr => (mul_nonneg hl.le (hNpos r)).trans (hTilt r hr).1) hDiv
  have hpSmooth : ContDiff ℝ 1 p :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).prodMk contDiff_id
  have hContQ₀ : ContinuousOn Q₀ (Icc 0 R) :=
    (hE₀.comp hpSmooth.continuous.continuousOn hp).add
      (continuousOn_const.mul (hF₀.comp hpSmooth.continuous.continuousOn hp))
  have hIntQ : IntervalIntegrable Q volume 0 R := by
    refine (hContQ₀.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0 : ℝ) R))] with r hr
    rw [uIoc_of_le hR.le] at hr
    obtain ⟨he,hf⟩ := hMatch (p r) (hp r ⟨hr.1.le,hr.2⟩) hr.1
    exact congrArg₂ (fun e f : ℝ => e + s * f) he hf
  have hContN : ContinuousOn N (Ioc 0 R) := by
    intro r hr
    obtain ⟨_,_,hy⟩ := hRegular (p r) (hp r ⟨hr.1.le,hr.2⟩) hr.1
    have hN : ContDiffAt ℝ 1 N r := by
      apply ContDiffAt.sum
      intro i _
      have hrad := (radialSliceDeriv_contDiffAt (m := 1) (hy i)).comp r hpSmooth.contDiffAt
      have htime := (seedMasterReduced_angular_smooth (hy i)).comp r hpSmooth.contDiffAt
      have hY : ContDiffAt ℝ 1 (fun t => Y i (p t)) r :=
        ((hy i).of_le (by decide)).comp r hpSmooth.contDiffAt
      have hWeight : ContDiffAt ℝ 1 (fun t : ℝ => 1 + a i / t^2) r :=
        contDiffAt_const.add (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr.1.ne'))
      exact ((hrad.pow 2).add (htime.pow 2)).add (hWeight.mul (hY.pow 2))
    exact hN.continuousAt.continuousWithinAt
  have hIntN : IntervalIntegrable N volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hIntQ ⊢
    refine (hIntQ.div_const l).mono' (hContN.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) R))] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (hNpos r)]
    exact (le_div_iff₀ hl).mpr (by simpa only [mul_comm (N r)] using (hTilt r hr).1)
  have hLower : l * (∫ r in (0 : ℝ)..R, N r) ≤ ∫ r in (0 : ℝ)..R, Q r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hIntN.const_mul l) hIntQ
      (fun r hr => (hTilt r (Ioo_subset_Ioc_self hr)).1)
  have hUpper : (∫ r in (0 : ℝ)..R, Q r) ≤ (2 * B + 3 * s) * (∫ r in (0 : ℝ)..R, N r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hR.le hIntQ (hIntN.const_mul _)
      (fun r hr => (hTilt r (Ioo_subset_Ioc_self hr)).2)
  exact ⟨hIntN,hTransfer.1.trans hUpper,hLower.trans hTransfer.2⟩

end QG.Scalar.Laboratory
