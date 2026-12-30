import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanCenteredCompressed

/-! Use the commuted mean estimate on the original affine cutoff orbit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private reopenedMean_constant_integral from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanCenteredFlight
open private cutDensity cutDensity_measurable cutPrice_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 6000
set_option maxHeartbeats 7500000

/-- The commuted wave equation on the actual old increment. Its flat
forcing includes the divergence of the fixed spatial entrance rates. -/
theorem carrierCompressed_axis_timeMean_le_of_commuted_source
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (v₀ : ReducedRate → CylinderL2) (j : ReducedComponent)
    {t T R : ℝ} (ht : |t| < T) (hTR : T < R) (x : Space3) (i : Axis) (d : ℕ)
    (h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)))
    (htraj : ∀ r ∈ Icc (-T) T,
      let X := configurationSources s n a (u r)
      HasDerivAt u (cylinderCompressedField P M s n Q a (u r)) r ∧
      P.Fits s X ∧ M.Fits s X ∧ ‖cylinderMassSource M s X‖ ≤ 1 / 2 ∧
      ∀ b : Axis, u r (.inr (b.succ,j)) =
        cylinderCut n (v₀ (b.succ,j)) + cylinderCutDerivative Q n b (u r (.inl j)))
    {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume, ‖(carrierCutAxisJet n i d (cylinderCut n (v₀ (0,j)))) (0,k)‖ ≤ b k)
    (A B : ℝ)
    (hForce : ∀ r ∈ uIcc 0 t, ∀ y,
      let F := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M s n Q a (u r) j +
          ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j)))
      |carrierRealMean n F 0 y| ≤ A ∧ ‖carrierCutRealMeanGradient n F (0,y)‖ ≤ B) :
    |(iteratedDeriv d (fun r : ℝ =>
      carrierCutMeanReadout n (x + r • axis i) (u t (.inr (0,j)))) 0).re| ≤
      ‖(auxFourierNormalization : ℂ)‖ * (∫ k, b k) + |t| * (A + R * B) := by
  let z (r : ℝ) := u r (.inl j)
  let v (r : ℝ) := u r (.inr (0,j))
  let F₀ (r : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u r) j
  let C := ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j))
  let F (r : ℝ) := F₀ r + C
  have hT : 0 < T := (abs_nonneg t).trans_lt ht
  have hU : ContinuousOn u (Icc (-T) T) := fun r hr =>
    (htraj r hr).1.continuousAt.continuousWithinAt
  have hF₀ : ContinuousOn F₀ (Icc (-T) T) := by
    intro r hr
    obtain ⟨_,hP,hM,hm,_⟩ := htraj r hr
    have hAt : ContinuousAt (cylinderCompressedField P M s n Q a) (u r) :=
      (contDiffAt_cylinderCompressedField P M s n Q a hP hM
        (hm.trans_lt (by norm_num : (1/2 : ℝ) < 1))).continuousAt
    have hfield := hAt.comp_continuousWithinAt_of_eq (hU r hr) rfl
    have hflat : ContinuousOn (fun q => ∑ b : Axis,
        cylinderCutDerivative Q n b (u q (.inr (b.succ,j)))) (Icc (-T) T) :=
      continuousOn_finsetSum _ fun b _ => (cylinderCutDerivative Q n b).continuous.comp_continuousOn
        (continuousOn_pi.mp hU (.inr (b.succ,j)))
    exact (continuousWithinAt_pi.mp hfield (.inr (0,j))).sub (hflat r hr)
  have hF : ContinuousOn F (Icc (-T) T) := hF₀.add continuousOn_const
  let Fext := IccExtend (show -T ≤ T by linarith) (fun y : Icc (-T) T => F y)
  have hFC : Continuous Fext := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hF)
  have hFext r (hr : r ∈ Icc (-T) T) : Fext r = F r := IccExtend_of_mem _ _ hr
  have hZ r (hr : r ∈ Ioo (-T) T) : HasDerivAt z (v r) r :=
    (hasDerivAt_pi.mp (htraj r (Ioo_subset_Icc_self hr)).1) (.inl j)
  have hV r (hr : r ∈ Ioo (-T) T) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z r) + Fext r) r := by
    have hLocal := htraj r (Ioo_subset_Icc_self hr)
    have hd := (hasDerivAt_pi.mp hLocal.1) (.inr (0,j))
    refine hd.congr_deriv ?_
    rw [hFext r (Ioo_subset_Icc_self hr)]
    simp only [F,F₀,C,cylinderCompressedWaveForcing,hLocal.2.2.2.2,map_add,
      cylinderCutDerivative_cut_input,Finset.sum_add_distrib,sum_cylinderCutDerivative_sq,z]
    abel
  have hInitial : ∀ᵐ k ∂volume,
      ‖k‖ * ‖(carrierCutAxisJet n i d (z 0)) (0,k)‖ +
        ‖(carrierCutAxisJet n i d (v 0)) (0,k)‖ ≤ b k := by
    have hz : z 0 = 0 := by dsimp only [z]; rw [h₀]; rfl
    have hv : v 0 = cylinderCut n (v₀ (0,j)) := by dsimp only [v]; rw [h₀]; rfl
    rw [hz,hv,map_zero]
    filter_upwards [hB,cylinder_ae_section (Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure) 0]
      with k hB hz
    change (0 : CylinderL2) (0,k) = (0 : ℂ) at hz
    rw [hz,norm_zero,mul_zero,zero_add]
    exact hB
  have htime : uIcc 0 t ⊆ Icc (-T) T :=
    ordConnected_Icc.uIcc_subset (by constructor <;> linarith) (abs_le.mp ht.le)
  let D := fun r => carrierCutAxisJet n i d (Fext r)
  have hValue r (hr : r ∈ uIcc 0 t) (y : Space3) : |carrierRealMean n D r y| ≤ A := by
    simpa only [carrierRealMean,D,hFext r (htime hr),F] using (hForce r hr y).1
  have hGrad r (hr : r ∈ uIcc 0 t) (y : Space3) :
      ‖carrierCutRealMeanGradient n D (r,y)‖ ≤ B := by
    simpa only [carrierCutRealMeanGradient,carrierRealMean,D,hFext r (htime hr),F] using
      (hForce r hr y).2
  have h := carrierCut_axis_timeMean_le_of_commuted_source Q n ht x i d z v Fext hZ hV hFC
    hb hInitial (fun _ => A) (fun _ => B) continuousOn_const continuousOn_const hValue hGrad
  rw [reopenedMean_constant_integral] at h
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hGrad 0 (left_mem_uIcc) x)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTR.le hB₀)) (abs_nonneg t)))

end QG.Scalar.Geometry.AuxiliaryPrice
