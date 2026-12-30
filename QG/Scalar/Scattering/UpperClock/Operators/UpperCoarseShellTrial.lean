import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
import QG.Scalar.Scattering.Delay.DelayFockTransfer

/-! The coarse upper decisions use the exact compression of the summed
trial interaction on the original Fock space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral
open private TrialShellBounds.cutoffIndex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private trialEnergyClamp trialEnergyClamp_bounded coarseSpatialCut_commutes_multiplier
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c) {a ζ : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ)

private theorem ae_freeEnergy_nonneg (v : x.H.E) :
    ∀ᵐ e ∂x.F.energy.law v, 0 ≤ e := by
  have hp : x.F.energy.P (Iio 0) = 0 := by
    rw [x.F.totalEnergy _ measurableSet_Iio]
    let A : Set Four := Prod.fst ⁻¹' Iio 0
    have hA : MeasurableSet A := measurable_fst measurableSet_Iio
    have hsub : A ⊆ coneᶜ := fun p hp hc =>
      (show p.1 < 0 from hp).not_ge ((norm_nonneg p.2).trans hc)
    change x.F.charge.P A = 0
    rw [← inter_eq_left.mpr hsub, x.F.charge.inter _ _ hA measurableCone.compl,
      Boson.charge_future x.F c.quantum.le, mul_zero]
  rw [ae_iff]
  simpa only [not_le, Iio] using (lawZero _ measurableSet_Iio v).mpr (by rw [hp, zero_apply])

/-- The bounded clamped free multiplier gives the actual free graph on
the entire physical cut at 32*b, including the vacuum. -/
theorem coarseFreeEnergy_graph {b : ℝ} (hb : 0 < b) (v : x.H.E) :
    Graph x.F.energy.operator (x.F.energy.P (Iic (32*b)) v)
      (coarseFreeEnergy x b (x.F.energy.P (Iic (32*b)) v)) := by
  let hI := indBB (X := ℝ) (measurableSet_Iic (a := 32*b))
  let f := fun e => (trialEnergyClamp b e : ℂ)
  have hf : IsBoundedBorel f := trialEnergyClamp_bounded hb
  have hP := graphBounded x.F.energy hI v
  have hEq : freq * ind (Iic (32*b)) =ᵐ[x.F.energy.law v] f * ind (Iic (32*b)) := by
    filter_upwards [ae_freeEnergy_nonneg x v] with e he
    by_cases h : e ∈ Iic (32*b)
    · have h' : e ≤ 32*b := h
      simp only [Pi.mul_apply, freq, f, trialEnergyClamp, min_eq_left h', max_eq_right he]
    · simp only [Pi.mul_apply, ind, indicator_of_notMem h, mul_zero]
  rw [← boundedInd x.F.energy measurableSet_Iic]
  apply (graphProduct hI.1 freqMeas hP).mpr
  apply (graphCongr x.F.energy (freqMeas.mul hI.1) (hf.1.mul hI.1) hEq).mpr
  rw [coarseFreeEnergy, boundedMul _ hf hI]
  exact graphBounded x.F.energy (bbMul hf hI) v

/-- The interaction used by the physical coarse test is the double
compression of the self-adjoint trial graph's interaction at 32*b. -/
theorem coarseShellCompression_eq {b : ℝ} (hb : 0 < b) (v : x.H.E) :
    D.compression (32*b) v =
      x.F.energy.P (Iic (32*b))
        (D.interaction ⟨x.F.energy.P (Iic (32*b)) v, (coarseFreeEnergy_graph x hb v).choose⟩) :=
  D.compression_apply _

/-- Strong decay of the shells on the two free orbits implies strong
decay for the exact finite compression used at a coarse boundary. -/
theorem shellCompression_decaysOnFree (L : ℝ)
    (hdisp : ∀ j, Canonical.CellFrame.decaysOnFree x (C j)) :
    Canonical.CellFrame.decaysOnFree x (D.compression L) := by
  intro out v
  let P := x.F.energy.P (Iic L)
  let J := Finset.range (TrialShellBounds.cutoffIndex D L)
  have hl : Tendsto (fun t => ∑ j ∈ J, C j (x.F.free t (P v)))
      (times out) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, times] using tendsto_finsetSum J (fun j _ => hdisp j out (P v))
  have hp := (P.continuous.tendsto 0).comp hl
  rw [map_zero] at hp
  exact hp.congr fun t => by
    simp only [Function.comp_apply, TrialShellBounds.compression, J, P, sum_apply,
      mul_apply_eq_comp, ← delayFreeCommutation_of_energyProjection x measurableSet_Iic, map_sum]

/-- The rounded, spatially restricted coarse projection of the actual
shell sum has both free limits when the shell rows disperse and preserve
the prescribed spatial momentum cut. -/
theorem coarseRoundedShellTrialCut_free {b : ℝ} (hb : 0 < b) (s : ℝ)
    (hspatial : ∀ j, Commute (C j) (coarseSpatialCut x b))
    (hdisp : ∀ j, Canonical.CellFrame.decaysOnFree x (C j)) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x
      (coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s) t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) := by
  have hP : Commute (x.F.energy.P (Iic (32*b))) (coarseSpatialCut x b) := by
    rw [← boundedInd x.F.energy measurableSet_Iic]
    exact (coarseSpatialCut_commutes_multiplier x b (indBB measurableSet_Iic)).symm
  have hC := D.compression_commutes (32*b) hP hspatial
  exact coarseRoundedTrialCut_free x hb (D.compression_selfAdjoint _) s
    (coarseTrialJointCut_projection x hb (D.compression_selfAdjoint _) s hC).1
    (shellCompression_decaysOnFree x D _ hdisp) out v

end QG.Scalar.Scattering
