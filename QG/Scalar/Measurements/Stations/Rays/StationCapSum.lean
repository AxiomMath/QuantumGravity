import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatForms
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCoordinates
import QG.Scalar.Measurements.Stations.Ward.StationWardPolar
import QG.Scalar.Measurements.Stations.Ward.StationModePairs

/-! The positive affine energy decomposed into scalar modes and high polar pairs. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationCapMode (B : ℝ) (n : ℕ) (G : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..B, (deriv G s)^2 + (n:ℝ)*(n+1)*(G s / s)^2

/-- The squared affine energy norm is the sum of the modal cap energies. -/
theorem stationCapSum {B : ℝ} {G : Profile} (hB : 0 < B)
    (hG : smoothList G (Ioo 0 B)) {s : Finset ModeIndex} (hs : Function.support G ⊆ ↑s)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (hSplit : ∀ f : ModeIndex → ℝ, Function.support f ⊆ ↑s →
      ∑ j ∈ s, f j = (∑ j ∈ S, f j) +
        ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i)) :
    ‖faceEnergy (faceEnergyDomain_smooth (positive := true) hB hG)‖^2 =
      (∑ j ∈ S, stationCapMode B (order true j) (G j)) +
      ∑ m ∈ P, ∑ i, stationCapMode B m.1.val (G (seedMasterHighPair m.1.property m.2 i)) := by
  let density (j : ModeIndex) (t : ℝ) : ℝ :=
    let n := (order true j : ℝ)
    (deriv (G j) t)^2 + n*(n+1)*(G j t/t)^2
  let modeEnergy (j : ModeIndex) : ℝ≥0∞ := ∫⁻ t in Ioo 0 B, ENNReal.ofReal (density j t)
  let E (j : ModeIndex) := stationCapMode B (order true j) (G j)
  have hEnergy : energyForm true B G = ∑' j, modeEnergy j := rfl
  have hTotal := (faceEnergyDomain_smooth (positive := true) hB hG).2.2
  rw [hEnergy] at hTotal
  have hFinite (j : ModeIndex) : modeEnergy j ≠ ⊤ :=
    ((ENNReal.le_tsum (f := modeEnergy) j).trans_lt hTotal).ne
  have hOutside (j : ModeIndex) (hj : j ∉ s) : G j = 0 :=
    Function.notMem_support.mp fun h => hj (hs h)
  have hZero (j : ModeIndex) (hj : j ∉ s) : modeEnergy j = 0 := by
    simp [modeEnergy,density,hOutside j hj,Pi.zero_def]
  have hSupport : Function.support E ⊆ ↑s := by
    intro j hj
    by_contra hn
    exact hj (by simp [E,stationCapMode,hOutside j hn,Pi.zero_def])
  have hRead (j : ModeIndex) : (modeEnergy j).toReal = E j := by
    have hNonneg (t : ℝ) : 0 ≤ density j t := by
      dsimp only [density]
      positivity
    have hMeas : Measurable (density j) := by
      have hc := (hG.2.1 j 0).continuous.measurable
      exact ((measurable_deriv (G j)).pow_const 2).add
        (measurable_const.mul ((hc.div measurable_id).pow_const 2))
    have hInt : IntegrableOn (density j) (Ioo 0 B) :=
      (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
        (ae_of_all _ hNonneg)).mp (hFinite j)
    dsimp only [modeEnergy,E,stationCapMode]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t _ => hNonneg t),
      intervalIntegral.integral_of_le hB.le,integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∑ j ∈ s, (modeEnergy j).toReal := by
      rw [faceEnergy_norm_sq,hEnergy,tsum_eq_sum hZero,ENNReal.toReal_sum (fun j _ => hFinite j)]
    _ = ∑ j ∈ s, E j := Finset.sum_congr rfl fun j _ => hRead j
    _ = (∑ j ∈ S, E j) + ∑ m ∈ P, ∑ i, E (seedMasterHighPair m.1.property m.2 i) :=
      hSplit E hSupport
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
      have hDeg : (seedMasterHighPair m.1.property m.2 i).degree = m.1.val := by
        fin_cases i <;> rfl
      have hm := m.1.property
      have h₀ : m.1.val ≠ 0 := by omega
      have h₁ : m.1.val ≠ 1 := by omega
      simp [E,order,hDeg,h₀,h₁]

end QG.Scalar.Measurements.Stations
