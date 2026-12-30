import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarAperture
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCommonBank

/-! Fixed-order costs of the unchanged depthwise annular probe bank. -/

noncomputable section

open Metric Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeStageDifferentiation
open ScalarModel.BH (Schedule units)

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

/-- A finite bank fixes both scalar profiles, including the reciprocal
power multiplier on the whole needed energy ball, before the starts. -/
structure NativeCollarBankCost (S : Stage s j) (M : ℝ) where
  aperture : ℝ
  multiplier : ℝ
  apertureNonneg : 0 ≤ aperture
  multiplierNonneg : 0 ≤ multiplier
  apertureJet : ∀ m, 1 ≤ m → m ≤ 3 → ∀ u : Fin S.count → ℂ,
    ‖iteratedFDeriv ℝ m (S.cutoff ∘ nativeCollarProbePower) u‖ ≤ aperture
  multiplierJet : ∀ m ≤ 3, ∀ u : Fin S.count → ℂ, ‖u‖ ≤ nativeCollarProbePrice S * M →
    ‖iteratedFDeriv ℝ m (fun v => S.cutoff (nativeCollarProbePower v) /
      (nativeCollarProbePower v) ^ 2) u‖ ≤ multiplier

def nativeCollarBankCost (S : Stage s j) (M : ℝ) : NativeCollarBankCost S M := by
  let G (u : Fin S.count → ℂ) := S.cutoff (nativeCollarProbePower u) / (nativeCollarProbePower u) ^ 2
  have hG (m : ℕ) : ContDiff ℝ m G := (cutoff_div_sq_contDiff S m).comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  have hC (m : Fin 4) :
      ∃ C ≥ (0 : ℝ), ∀ u : Fin S.count → ℂ, ‖u‖ ≤ nativeCollarProbePrice S * M →
        ‖iteratedFDeriv ℝ m.val G u‖ ≤ C := by
    let K := closedBall (0 : Fin S.count → ℂ) (nativeCollarProbePrice S * M)
    obtain ⟨C, hBound⟩ := ((show IsCompact K from isCompact_closedBall _ _).image
      ((hG m.val).continuous_iteratedFDeriv le_rfl).norm).bddAbove
    exact ⟨max 0 C, le_max_left _ _, fun u hu =>
      (hBound (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hu))).trans (le_max_right _ _)⟩
  choose C hC₀ hCjet using hC
  choose A hA₀ hAjet using fun m : Fin 3 =>
    regularHeatScheduled_aperture_cutoff_profile S.edgePositive S.cutoffStep (m.val + 1) (by omega)
  refine ⟨∑ m, A m, ∑ m, C m, Finset.sum_nonneg (fun m _ => hA₀ m),
    Finset.sum_nonneg (fun m _ => hC₀ m), ?_, ?_⟩
  · intro m hm hm₃ u
    let k : Fin 3 := ⟨m - 1, by omega⟩
    have hk : k.val + 1 = m := by dsimp [k]; omega
    have h := hAjet k u
    rw [hk] at h
    exact h.trans (Finset.single_le_sum (fun l _ => hA₀ l) (Finset.mem_univ k))
  · intro m hm u hu
    let k : Fin 4 := ⟨m, by omega⟩
    exact (hCjet k u hu).trans (Finset.single_le_sum (fun l _ => hC₀ l) (Finset.mem_univ k))

theorem nativeCollarProbePrice_match {t : Schedule} {k : ℕ}
    {S : Stage s j} {T : Stage t k} (h : RegularEnergyGateProbeMatch T S) :
    nativeCollarProbePrice S = nativeCollarProbePrice T := by
  classical
  unfold nativeCollarProbePrice
  refine Finset.sum_equiv (finCongr h.count) (by simp) ?_
  intro i _
  rw [h.probe]
  rfl

/-- Reindexing a bank preserves the cutoff and both feature prices. -/
def NativeCollarBankCost.installed {t : Schedule} {k : ℕ} {S : Stage s j} {T : Stage t k}
    {M : ℝ} (C : NativeCollarBankCost T M) (h : RegularEnergyGateProbeMatch T S) :
    NativeCollarBankCost S M where
  aperture := C.aperture
  multiplier := C.multiplier
  apertureNonneg := C.apertureNonneg
  multiplierNonneg := C.multiplierNonneg
  apertureJet := by
    have hA := C.apertureJet
    rw [← h.count, ← h.cutoff] at hA
    exact hA
  multiplierJet := by
    have hM := C.multiplierJet
    rw [← nativeCollarProbePrice_match h, ← h.count, ← h.cutoff] at hM
    exact hM

/-- The fixed-order collar costs, selected on the template used by the
registered common clock. -/
def nativeCollarBankPrice (S : Stage s j) (M : ℝ) : ℝ :=
  let b := nativeCollarBankCost S M
  max (nativeCollarProbePrice S) (max b.aperture b.multiplier)

end QG.Scalar.Fields
