import QG.Scalar.Laboratory.Communication.Probes.NormalPrices

/-! Turn the scalar entries and their prices into the estimated
vacuum-subtracted operator on the full transported energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

theorem wickPrice_of_symbols {A : Shear c} (b : WhiteBasis)
    (prices : ∀ j, SymbolPrice c S R (rowSymbol A R j)) : WickPrice A S b R := by
  choose B hB price using prices
  let D := ∑ j, B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hB j
  refine ⟨D,hD,?_⟩
  intro ρ hρ
  choose M hM rows using fun j => price j ρ hρ
  refine ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM j, ?_⟩
  intro r j
  obtain ⟨W,hEntry,hBound,hLimit⟩ := rows j r
  refine ⟨W,?_,fun n => (hBound n).trans (Finset.single_le_sum
    (fun k _ => hM k) (Finset.mem_univ j)),?_⟩
  · intro n f g hf hg y z hy hz
    refine ⟨fun p => rowSymbol A R j n p f g * Complex.exp (pairAmp f g),
      fun p U V O => (residual_symbol A S b R j n p hf hg U V O).symm, ?_⟩
    rw [(hEntry n f g hf hg y z hy hz).2, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => mul_assoc _ _ _
  · intro v y z hy hz
    obtain ⟨w,ht,hw⟩ := hLimit v y z hy hz
    refine ⟨w,ht,fun h₂ => (hw h₂).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))⟩
    have hBD : B j ≤ D := Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ j)
    have hL : 1 ≤ 1 + Real.log ρ :=
      le_add_of_nonneg_right (Real.log_nonneg (by linarith))
    have hW : 0 ≤ ρ ^ (-3:ℤ) := zpow_nonneg hρ.le _
    exact mul_le_mul (mul_le_mul_of_nonneg_right hBD hW)
      (Real.rpow_le_rpow_of_exponent_le hL hBD) (Real.rpow_nonneg (zero_le_one.trans hL) _)
      (mul_nonneg hD hW)

theorem NormalPrices.wick {A : Shear c} (h : NormalPrices A S R) (b : WhiteBasis) :
    WickPrice A S b R := wickPrice_of_symbols b h.rows

end QG.Scalar.Measurements.Laboratory
