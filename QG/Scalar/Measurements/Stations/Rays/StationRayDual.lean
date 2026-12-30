import QG.Scalar.Measurements.Stations.Rays.StationRayL2
import QG.Scalar.Measurements.Stations.Rays.StationRayPrimitive
import QG.Scalar.Measurements.Stations.Rays.StationRayFactor
import QG.Scalar.Measurements.Stations.Rays.StationRayInverse

/-! Duality for the finite affine synthesis at the inverse energy weight. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

open private stationFlatMode_profile stationFlatMode_smoothList
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMode
open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

variable {d : ℝ} {G : Profile}

theorem stationRayEnergyData {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioo 0 d) : RadialEnergyData n f := by
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)
  obtain ⟨J,hJ⟩ := stationFlatMode_band hc (hs.trans Ioo_subset_Ioi_self)
  let j : ModeIndex := ⟨.scalar,n,0,fun h => (h rfl).elim⟩
  have ht : transformShape (stationFlatMode_profile j f) j = f := by
    simp [transformShape,stationFlatMode_profile,show j.type = .scalar from rfl]
  have h := transformed_radialEnergyData (stationFlatMode_smoothList j (J := J) hf hc hJ) j
  rwa [ht] at h

/-- Uniform over the finite list. The test can reach the outer rim. -/
theorem stationRayDual (c : Constants) (I : Band) (s : Finset ModeIndex)
    (hd : 0 < d) (hG : smoothList G (Ioo 0 d))
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ W : Profile, (∀ j, ContDiff ℝ ∞ (W j) ∧ ∃ δ > (0:ℝ), ∀ r < δ, W j r = 0) →
      Function.support W ⊆ ↑s →
      |∑ j ∈ s, ∫ r in (0:ℝ)..d, G j r * deriv (W j) r| ≤
        L * Real.sqrt (∑ j ∈ s, stationCapMode d j.degree (W j))) :
    normAmp (toAmp c (stationFlatSum c I s G))^2 ≤ (2/c.hbar) * L^2 := by
  classical
  have factor (j : ↥s) :=
    stationRayFactor hd j.val.degree
      (stationRayEnergyData j.val.degree (flatCore_data hG j.val).1 (flatCore_data hG j.val).2.2)
      (fun _ hr => image_eq_zero_of_notMem_tsupport
        fun h₀ => hr.not_ge ((flatCore_data hG j.val).2.2 h₀).2.le)
  choose g hg hsq hread using factor
  rw [(stationRayInverse c I s hd hG).2]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two c.quantum.le)
  rw [← Finset.sum_coe_sort s]
  simp_rw [← hsq]
  apply stationRayL2 hd g hg hL
  intro v hv
  choose W hW h₀ de hE using fun j : ↥s =>
    stationRayPrimitive hd j.val.degree (hv j).1 (hv j).2
  let F : Profile := fun j => if hj : j ∈ s then W ⟨j,hj⟩ else 0
  have he (j : ↥s) : F j.val = W j := dite_eq_left j.property
  have smooth (j : ModeIndex) : ContDiff ℝ ∞ (F j) ∧ ∃ δ > (0:ℝ), ∀ r < δ, F j r = 0 := by
    by_cases hj : j ∈ s
    · rw [he ⟨j,hj⟩]
      exact ⟨hW _,h₀ _⟩
    · rw [show F j = 0 from dite_eq_right hj]
      exact ⟨contDiff_zero_fun,1,zero_lt_one,fun _ _ => rfl⟩
  have supp : Function.support F ⊆ ↑s :=
    fun j hj => Classical.byContradiction fun hn => hj (dite_eq_right hn)
  have hEq (j : ↥s) :
      (∫ r in (0:ℝ)..d, g j r * v j r) =
        ∫ r in (0:ℝ)..d, G j.val r * deriv (F j.val) r := by
    rw [he j,hread j (W j) (hW j) (h₀ j)]
    exact intervalIntegral.integral_congr_Ioo_of_le hd.le fun r hr => by rw [de j r hr]
  have bound := h F smooth supp
  rw [← Finset.sum_coe_sort s,← Finset.sum_coe_sort s] at bound
  simp_rw [hEq]
  refine bound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hL)
  exact Finset.sum_le_sum fun j _ => by rw [he j]; exact hE j

end QG.Scalar.Measurements.Stations
