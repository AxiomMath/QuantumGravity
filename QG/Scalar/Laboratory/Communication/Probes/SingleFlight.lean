import QG.Scalar.Laboratory.Communication.Probes.SymbolPrice
import QG.Scalar.Fields.SplitStress.LabSplitSingleApplied

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Canonical.AppliedStress (timeBump centerBump)

def singleFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (j : Axis) (s : Spins 3) (e : Bool) : SplitSymbol :=
  fun n p f g => labSplitSingleFlight c K 1 j.succ 0 s e false R n f g p

theorem singleFlight_price {c : Constants} {H : Hilbert} (S : Sectors H)
    {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing)
    (j : Axis) (s : Spins 3) (e : Bool) :
    SymbolPrice c S R (singleFlight c K R j s e) := by
  obtain ⟨D, hD, price⟩ := labSplitSingle_applied S (c := c) hC hK hlog hzero R
  refine ⟨D, hD, ?_⟩
  intro ρ hρ
  have hWidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg hρ.le _
  refine ⟨D * ρ ^ (-3 : ℤ), mul_nonneg hD hWidth, ?_⟩
  intro r
  have hClose (a b : Axis) : |(1 : Mat3) a b - (1 : Mat3) a b| ≤ 3 / 16 := by
    rw [sub_self, abs_zero]
    norm_num
  obtain ⟨W, T, _, hW, entry, limit⟩ :=
    price ρ hρ r 1 Matrix.PosDef.one hClose j.succ 0 s e false
  refine ⟨W, ?_, hW, ?_⟩
  · intro n f g hf hg _ z _ hz
    obtain ⟨hIntegrable, hEntry⟩ := entry n f g hf hg z hz
    simp only [← mul_assoc] at hIntegrable hEntry
    have hExp : IsUnit (Complex.exp (pairAmp f g)) := (Complex.exp_ne_zero _).isUnit
    refine ⟨(integrable_mul_const_iff hExp _).mp hIntegrable, ?_⟩
    rw [integral_mul_const] at hEntry
    exact hEntry
  · intro v y z hy hz
    obtain ⟨hTendsto, hBound⟩ := limit v y z hy hz
    refine ⟨T y, hTendsto, fun hρ₂ => hBound.trans ?_⟩
    have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ₂
    have hLog : 1 ≤ (1 + Real.log ρ) ^ D :=
      Real.one_le_rpow (le_add_of_nonneg_right (Real.log_nonneg hρ₁)) hD
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg hD hWidth) hLog) (norm_nonneg z)

end QG.Scalar.Measurements.Laboratory
