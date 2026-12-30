import QG.Scalar.Scattering.Clustering.ClusterPowerDense
import QG.Scalar.Scattering.DatedPackets.DatedFlightMask

/-! The common momentum projection on all legs of the dated-flight recursion. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral Fields

open private config_total from QG.Boson.Removal.Extension
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private clusterPowerOutside clusterPowerOutside_measurable clusterPowerLegCut
  clusterPowerLegCut_commute clusterPowerLegCut_fixed clusterPowerLegCut_expVec
  clusterPowerCut clusterPowerCut_expVec_mem from QG.Scalar.Scattering.Clustering.ClusterPowerDense

variable {c : Constants} {x : Realized c}

/-- Keep the configurations with no momentum leg outside the closed radius-`R` ball. -/
def datedFlightLegCut (S : Sectors x.H) (R : ℝ) : Op x.H :=
  clusterPowerLegCut S R

private theorem datedFlightLegCut_split (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (R : ℝ) (k : ℕ) (v : x.H.E) :
    orderedSplit S 1 k (datedFlightLegCut S R v) =
      orderedTensorMap (datedFlightLegCut S R) (datedFlightLegCut S R)
        (orderedSplit S 1 k v) := by
  let P := datedFlightLegCut S R
  let U := orderedSplit S 1 k
  have hQ : U ∘L P = orderedTensorMap P P ∘L U := by
    apply onTotal (config_total S)
    intro h
    obtain ⟨b, hb, _⟩ := datedFlight_power_mask p S hF R h
    have hmask : configuration b =ᵐ[volume] (clusterPowerOutside R)ᶜ.indicator (configuration h) := by
      refine (Boson.undo_congr hb).trans (.of_forall fun y => ?_)
      by_cases hy : ‖y‖ ≤ R
      · have hy' : y ∈ (clusterPowerOutside R)ᶜ := not_lt_of_ge hy
        rw [indicator_of_mem hy']
        funext i
        simp [configuration, undoScalar, hy]
      · have hy' : y ∉ (clusterPowerOutside R)ᶜ := fun hy' => hy' (lt_of_not_ge hy)
        rw [indicator_of_notMem hy']
        funext i
        simp [undoScalar, hy]
    have hexp : P (S.expVec (configuration h)) = S.expVec (configuration b) := by
      change clusterPowerLegCut S R (S.expVec (configuration h)) = _
      rw [clusterPowerLegCut_expVec S R (config_valid h)]
      exact S.expVec_congr (amplitude_offBand (clusterPowerOutside_measurable R) (config_valid h))
        (config_valid b) hmask.symm
    have hpower (m : ℕ) : P (orderedPower S m h) = orderedPower S m b := by
      change clusterPowerLegCut S R (orderedCount S m (S.expVec (configuration h))) = _
      rw [clusterPowerLegCut_commute]
      exact congrArg (orderedCount S m) hexp
    simp only [U, ContinuousLinearMap.comp_apply, hexp, orderedSplit_exp, orderedTensorMap_pure,
      hpower]
  exact DFunLike.congr_fun hQ v

private theorem datedFlightLegCut_energy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (v : x.H.E) (hv : v ∈ orderedLow S N)
    (hfix : datedFlightLegCut S R v = v) : boundedEnergy x ((N : ℝ) * (c.hbar * R)) v := by
  let C := clusterPowerCut S N R
  let E := x.F.energy.P (Iic ((N : ℝ) * (c.hbar * R)))
  have hC : C v = v := by
    simp only [C, clusterPowerCut, ContinuousLinearMap.comp_apply, sum_apply, orderedLow_sum S hv]
    exact hfix
  have hE : E ∘L C = C := by
    apply onTotal (config_total S)
    intro h
    exact (clusterPowerSpan_support S hF hR
      (clusterPowerCut_expVec_mem S N R (config_valid h))).1
  change E v = v
  simpa only [ContinuousLinearMap.comp_apply, hC] using DFunLike.congr_fun hE v

/-- The momentum leg cut intertwines the ordered splits and gives a
total energy cap on each finite occupation range. -/
theorem datedFlight_leg_cut (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} (hR : 0 ≤ R) :
    let P := datedFlightLegCut S R
    P.adjoint = P ∧ (∀ v, P (P v) = P v) ∧ P S.vac = S.vac ∧
      (∀ k v, orderedSplit S 1 k (P v) = orderedTensorMap P P (orderedSplit S 1 k v)) ∧
      (∀ v, boundedEnergy x (c.hbar * R) v → P v = v) ∧
      ∀ (N : ℕ) v, v ∈ orderedLow S N → P v = v → boundedEnergy x ((N : ℝ) * (c.hbar * R)) v := by
  intro P
  let F := (sharpBandCount _ (clusterPowerOutside_measurable R)).spectral S
  have hp : P.adjoint = P := (F.symm {0} (measurableSet_singleton (0 : ℝ))).adjoint_eq
  have hPP : P * P = P := by
    change F.P {0} * F.P {0} = F.P {0}
    rw [← F.inter _ _ (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton (0 : ℝ)),
      inter_self]
  have hvac : P S.vac = S.vac := by
    change clusterPowerLegCut S R (S.expVec 0) = S.expVec 0
    rw [clusterPowerLegCut_expVec S R zero_amplitude]
    change S.expVec ((clusterPowerOutside R)ᶜ.indicator (fun _ => 0)) = S.expVec 0
    rw [indicator_zero]
    exact congrArg S.expVec (funext fun _ => rfl)
  exact ⟨hp, fun v => DFunLike.congr_fun hPP v, hvac, datedFlightLegCut_split p S hF R,
    fun _ hv => clusterPowerLegCut_fixed S hF le_rfl hv, datedFlightLegCut_energy S hF hR⟩

end QG.Scalar.Scattering
