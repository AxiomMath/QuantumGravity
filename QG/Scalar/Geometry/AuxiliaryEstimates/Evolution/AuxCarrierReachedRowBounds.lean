import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSourceFit
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-! Small Fourier L¹ rows of the exact undivided carrier matrices. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private taylorSource_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices

private theorem cylinderUndividedCoefficient_zero {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (k : Option ReducedCoefficient) :
    cylinderUndividedCoefficient P M s 0 k = 0 := by
  cases k with
  | none => exact cylinderMassSource_zero M s
  | some i =>
    simp only [cylinderUndividedCoefficient,Option.elim_some,undividedCoefficientTail,coefficientTail,
      taylorSource_zero,smul_zero,map_zero,add_zero]

/-- A common neighborhood controls all actual time and spatial tails
in the original Fourier L¹ norm and their phase-space readouts. -/
theorem exists_norm_cylinderUndividedRows_le_near_flat {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ →
      ‖cylinderMassSource M s Z‖ ≤ η ∧
      (∀ b, (∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 4 * η) ∧
      (∀ i b k, ‖cylinderUndividedSpaceTail P M s Z i b k‖ ≤ η) ∧
      ∀ k Q θ x, ‖cylinderL1Readout Q θ x (cylinderUndividedCoefficient P M s Z k)‖ ≤
        ‖auxFourierNormalization‖ * η := by
  obtain ⟨hP,hM,_⟩ := (eventually_cylinderCompressed_nearFlat P M s).self_of_nhds
  have hnear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0,
      ∀ k, ‖cylinderUndividedCoefficient P M s Z k‖ < η := by
    apply eventually_all.mpr
    intro k
    have hd := (contDiffAt_cylinderUndividedCoefficient P M s 0 hP hM k).continuousAt.norm
    apply hd.eventually (gt_mem_nhds ?_)
    simpa only [cylinderUndividedCoefficient_zero,norm_zero] using hη
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,fun Z hZ => ?_⟩
  have hCoeff k := (hBall (show Z ∈ ball 0 δ by simpa only [mem_ball,dist_zero_right] using hZ) k).le
  have hTime (b k : Index) : ‖cylinderUndividedTimeTail P M s Z b k‖ ≤ η := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCoeff none
    · exact norm_zero.trans_le hη.le
    · exact norm_zero.trans_le hη.le
    · exact hCoeff (some (.inl (_, _)))
  have hSpace (i : Axis) (b k : Index) : ‖cylinderUndividedSpaceTail P M s Z i b k‖ ≤ η := by
    induction b using Fin.cases with
    | zero => exact hCoeff (some (.inl (i,k)))
    | succ b =>
      induction k using Fin.cases
      · exact hCoeff (some (.inl (i,b.succ)))
      · exact norm_zero.trans_le hη.le
  refine ⟨hCoeff none,?_,hSpace,fun k Q θ x =>
    (cylinderL1Readout_norm_le Q θ x _).trans (mul_le_mul_of_nonneg_left (hCoeff k) (norm_nonneg _))⟩
  intro b
  calc
    _ ≤ ∑ _ : Index, η := Finset.sum_le_sum fun k _ => hTime b k
    _ = _ := by simp [Finset.sum_const,Index]

/-- The actual configuration bootstrap supplies the quarter-row
condition for the undivided time block and a common small physical
coefficient multiplier bound. One scale threshold works for all cutoffs. -/
theorem eventually_carrierUndividedRows_bootstrap_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {γ b C η : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hη : 0 < η) (hη₁ : η ≤ 1/32)
    (hdecay : γ * ((2*(s+2) : ℕ) : ℝ) + b < 1/2) :
    ∀ᶠ S : ℝ in atTop, ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      (∀ j, ‖a j‖ ≤ C * weakScale S) →
      (∀ j, eLpNorm (cylinderRescaledMode (S ^ (-γ)) (s+2) (fun l k => u (.inl j) (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (C * (S ^ b * weakScale S))) →
      let Z := configurationSources s n a u
      P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ < 1 ∧
      (∀ j, (∑ k, ‖cylinderUndividedTimeTail P M s Z j k‖) ≤ 1/4) ∧
      ((∑ j, ∑ k, ‖cylinderUndividedTimeTail P M s Z j k‖) ≤ 1/2) ∧
      (∀ i j k, ‖cylinderUndividedSpaceTail P M s Z i j k‖ ≤ η) ∧
      ∀ k Q θ x, ‖cylinderL1Readout Q θ x (cylinderUndividedCoefficient P M s Z k)‖ ≤
        ‖auxFourierNormalization‖ * η := by
  obtain ⟨δ,hδ,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s hη
  filter_upwards [eventually_carrierConfigurationSources_bootstrap_fits P M s hγ hC hδ hdecay] with S hS
  intro n a u ha hu Z
  obtain ⟨hZ,hP,hM,hMass,_⟩ := hS n a u ha hu
  obtain ⟨_,hTime,hSpace,hRead⟩ := hRows Z hZ
  refine ⟨hP,hM,hMass.trans (by norm_num),fun j => (hTime j).trans ?_,?_,hSpace,hRead⟩
  · linarith only [hη₁]
  · calc
      _ ≤ ∑ _ : Index, 4 * η := Finset.sum_le_sum fun j _ => hTime j
      _ = 16 * η := by simp [Finset.sum_const,Index]; ring
      _ ≤ _ := by linarith only [hη₁]

end QG.Scalar.Geometry.AuxiliaryPrice
