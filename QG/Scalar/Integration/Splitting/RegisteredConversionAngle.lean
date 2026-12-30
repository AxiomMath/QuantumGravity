import QG.Scalar.Integration.Splitting.RegisteredConversionWindow
import QG.Scalar.Integration.Splitting.RegisteredConversionFloor
import QG.Scalar.Integration.Operations.DyadicSquareGates
import QG.Scalar.Integration.Operations.DyadicStageSelection

/-! The moving angle on the actual laboratory spectrum, with the
common narrow and wide windows and an arbitrary first active dyad. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredConversionWindow

open ScalarModel ScalarModel.BH Fields.ScalarConversion
open private gateProfile gateProfile_smooth from QG.Scalar.Integration.Operations.DyadicSquareGates
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- A single pair of smooth profiles works for all choices of the
opening floor, every registered schedule and every mass. -/
theorem commonProfiles :
    ∃ χ ψ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
      ∀ (c : Constants) (s : Schedule), s.χ = dyadicGate s.floor →
        ∀ k ≥ s.floor, ∀ e,
          narrow c s k e = χ (e / (c.mass * r k)) ∧
          wide c k e = ψ (e / (c.mass * r k)) := by
  let ψ (u : ℝ) := Real.smoothTransition (12 * (u - 1 / 4)) * Real.smoothTransition (4 - u)
  refine ⟨gateProfile, ψ, gateProfile_smooth, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  intro c s h k hk e
  refine ⟨?_, rfl⟩
  rw [narrow, h, dyadicGate, ite_eq_left hk, div_div]

/-- The same wide plateau contains the whole narrow support. -/
theorem wide_of_narrow {c : Constants} {s : Schedule} {k : ℕ} {e : ℝ}
    (h : narrow c s k e ≠ 0) : wide c k e = 1 := by
  have hχ : s.χ k (e / c.mass) ≠ 0 := by simpa [narrow] using h
  obtain ⟨hl, hu⟩ := (s.support k).2.1 (subset_tsupport _ (Function.mem_support.mpr hχ))
  apply wide_plateau
  rw [← div_div]
  exact ⟨(le_div_iff₀ (radialDyad_pos k)).mpr (by linarith),
    (div_le_iff₀ (radialDyad_pos k)).mpr (by linarith [radialDyad_pos k])⟩

/-- At each fixed finite resolution the physical first-window
truncation preserves the normalized angle. Both transfer identities
hold on every active summand and the wide factor is exactly one. -/
theorem movingTransfers (s : Schedule) (c : Constants) {a : ℝ} (ha : 0 < a)
    (first : ℕ) (labels : Finset ℕ) :
    ∃ e₀ > (0 : ℝ), ∀ e ≥ e₀, ∀ j ∈ labels,
      HasSum (fun k => if first ≤ k then
        narrow c s k e ^ 2 * wide c k e * (stageWeight (r k) j : ℂ) else 0) 1 ∧
      ∀ k, narrow c s k e ≠ 0 → first ≤ k ∧ wide c k e = 1 ∧ Window c a (r k) j ∧
        ∀ η : MomentumL2,
          stageTransfer c ha (r k) (stageSource c a (r k) j η) = stageDyad c ha (r k) j η ∧
          (stageTransfer c ha (r k)).adjoint (stageDyad c ha (r k) j η) =
            stageSource c a (r k) j η := by
  obtain ⟨E₀, _, hAngle⟩ := movingAngle s c ha labels
  refine ⟨max E₀ (2 * r first) * c.mass,
    mul_pos (lt_max_of_lt_right (mul_pos (by norm_num) (radialDyad_pos first))) (mass_pos c), ?_⟩
  intro e he j hj
  have hE := (le_div_iff₀ (mass_pos c)).mpr he
  obtain ⟨hWindow, hSum⟩ := hAngle _ ((le_max_left ..).trans hE) j hj
  have active (k : ℕ) (hk : narrow c s k e ≠ 0) :
      first ≤ k ∧ wide c k e = 1 ∧ Window c a (r k) j := by
    have hχ : s.χ k (e / c.mass) ≠ 0 := by simpa [narrow] using hk
    have hu := ((s.support k).2.1 (subset_tsupport _ (Function.mem_support.mpr hχ))).2
    have h₀ : 2 * r first ≤ e / c.mass := (le_max_right ..).trans hE
    exact ⟨radialDyad_strictMono.le_iff_le.mp (by linarith only [h₀, hu]),
      wide_of_narrow hk, hWindow k hχ⟩
  constructor
  · have hComplex := hSum.mapL Complex.ofRealCLM
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at hComplex
    apply hComplex.congr_fun
    intro k
    by_cases hk : narrow c s k e = 0
    · have hχ : s.χ k (e / c.mass) = 0 := by simpa [narrow] using hk
      simp [hk, hχ]
    · obtain ⟨hfirst, hw, _⟩ := active k hk
      simp [hfirst, hw, narrow]
  · intro k hk
    obtain ⟨hfirst, hw, h⟩ := active k hk
    exact ⟨hfirst, hw, h, h.transfers ha⟩

end QG.Scalar.Integration.RegisteredConversionWindow
