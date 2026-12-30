import QG.Scalar.Laboratory.Newton.Flow.NewtonRateDilation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! Uniform L³ rate control by the dilated free phase. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (RateIndex dilatedEnergy physicalFields_l3_xNorm_two
  xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (fieldRate rateValue)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private physicalRate fieldRate_physical_ae physicalRate_dilation rate_pullback_l3
  from QG.Scalar.Laboratory.Newton.Flow.NewtonRateDilation

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Each free test rate has a uniform L³ bound at every positive dilation scale. -/
theorem newton_rate_test (c : Constants) (i : RateIndex) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
      let f := rateValue (fieldRate c i (coordinates 2 v, 0))
      MemLp (⇑f) 3 volume ∧ eLpNorm (⇑f) 3 volume ≤
        ENNReal.ofReal (C * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖) := by
  obtain ⟨K, hK, hFields⟩ := physicalFields_l3_xNorm_two
  let A := max 1 (max ‖c.kappa‖ ‖c.kappa⁻¹‖)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let N := Real.sqrt (Fintype.card Component)
  have hN : 0 < N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨sc⟩))
  refine ⟨A * K * N, mul_pos (mul_pos hA hK) hN, ?_⟩
  intro s hs v hv f
  let z := dilatedEnergy s v
  have hz : SmoothEnergy z := fun m => (dilatedEnergy_X_of_pos hs (hv m)).1
  have hPhase := xNorm_le_coordinates (hz 2)
  have hBound (g : Space3 → ℝ) (t : ℝ) (ht : ‖t‖ ≤ A)
      (hg : MemLp g 3 volume ∧ eLpNorm g 3 volume ≤ ENNReal.ofReal (K * xNorm 2 z)) :
      MemLp (t • g) 3 volume ∧
        eLpNorm (t • g) 3 volume ≤ ENNReal.ofReal ((A * K) * xNorm 2 z) := by
    refine ⟨hg.1.const_smul t, ?_⟩
    rw [eLpNorm_const_smul, ← ofReal_norm, mul_assoc, ENNReal.ofReal_mul hA.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht) hg.2
  have hUnit (g : Space3 → ℝ)
      (hg : MemLp g 3 volume ∧ eLpNorm g 3 volume ≤ ENNReal.ofReal (K * xNorm 2 z)) :
      MemLp g 3 volume ∧ eLpNorm g 3 volume ≤ ENNReal.ofReal ((A * K) * xNorm 2 z) := by
    simpa only [one_smul] using hBound g 1 (by simpa only [norm_one] using le_max_left 1 _) hg
  have hPhys : MemLp (physicalRate c z i) 3 volume ∧
      eLpNorm (physicalRate c z i) 3 volume ≤ ENNReal.ofReal ((A * K) * xNorm 2 z) := by
    rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
    · exact hBound _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((hFields z hz (tt i j)).2 k)
    · exact hBound _ _ ((le_max_right _ _).trans (le_max_right _ _)) (hFields z hz (tt i j)).1
    · exact hUnit _ (hFields z hz sc).1
    · exact hUnit _ ((hFields z hz sc).2 i)
    · exact ⟨MemLp.zero, by simp [physicalRate]⟩
    · exact ⟨MemLp.zero, by simp [physicalRate]⟩
  have hPhysical := fieldRate_physical_ae c i hv
  have hPull := rate_pullback_l3 hs hPhys.1
  rw [← physicalRate_dilation c i hs v] at hPull
  refine ⟨(memLp_congr_ae hPhysical).2 hPull.1, ?_⟩
  rw [eLpNorm_congr_ae hPhysical, hPull.2, newtonPhaseDilation_apply]
  change eLpNorm (physicalRate c z i) 3 volume ≤ ENNReal.ofReal (A * K * N * ‖coordinates 2 z‖)
  apply hPhys.2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (A * K) N]
  exact mul_le_mul_of_nonneg_left hPhase ((mul_pos hA hK).le)

end QG.Scalar.Laboratory
