import QG.Scalar.Laboratory.Communication.Probes.ListCore
import QG.Scalar.Laboratory.Communication.Probes.ListRegion

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

namespace SignSplit

variable (P : SignSplit a d e)

theorem small_kernel (R : Smoothing) (s : Spins m) {C : ℝ} (hC : 0 ≤ C)
    {ρ : ℝ} (hρ : 2 ≤ ρ) {Z : Shell m → ℂ} (hZ : Measurable Z)
    (hDom : ∀ q, ‖Z q‖ ≤ C * listEnvelope R a ρ q) :
    let K := P.kernel s Z - P.kernel s ((moderate ρ m).indicator Z)
    ∃ h : MemLp K 2 ((dm d).prod (dm e)),
      ‖h.toLp _‖ ≤ (C * 24^m * ‖(weighted_prod_mem m).toLp _‖) * ρ^(-3 : ℤ) := by
  intro K
  let X := Z - (moderate ρ m).indicator Z
  let W (q : Shell m) : ℝ := ∏ i, weightedTail (q i)
  let B : ℝ := C * 24^m * ρ^(-3 : ℤ)
  have hρpos : 0 < ρ := (by norm_num : (0 : ℝ) < 2).trans_le hρ
  have hB : 0 ≤ B := mul_nonneg (by positivity) (zpow_nonneg hρpos.le _)
  have hPoint (q : Shell m) : ‖X q‖ ≤ B * ‖W q‖ := by
    by_cases hq : q ∈ moderate ρ m
    · simp only [X, Pi.sub_apply, Set.indicator_of_mem hq, sub_self, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
    · simp only [X, Pi.sub_apply, Set.indicator_of_notMem hq, sub_zero]
      calc
        ‖Z q‖ ≤ C * listEnvelope R a ρ q := hDom q
        _ ≤ C * ∏ i, logTail (q i) :=
          mul_le_mul_of_nonneg_left (listEnvelope_le R a hρpos q) hC
        _ ≤ C * (ρ^(-3 : ℤ) * 24^m * W q) :=
          mul_le_mul_of_nonneg_left (small_prod hρ hq) hC
        _ = B * ‖W q‖ := by
          rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => (weightedTail_pos (q i)).le))]
          dsimp only [B]
          ring
  have hW : MemLp W 2 volume := weighted_prod_mem m
  have hXmeas : Measurable X := hZ.sub (hZ.indicator (moderate_measurable ρ m))
  have hX : MemLp X 2 volume := by
    refine (hW.const_mul B).mono hXmeas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simpa only [norm_mul, Real.norm_of_nonneg hB] using hPoint q
  have hK : K = P.kernel s X := by
    funext p
    by_cases hp : p ∈ spinSlice (P.left s) ×ˢ spinSlice (P.right s) <;>
      simp [K, X, kernel, spinKernel, Set.indicator, hp]
  rw [hK]
  refine ⟨P.kernel_mem s hX, ?_⟩
  rw [P.kernel_norm s hX]
  have hLp : ‖hX.toLp X‖ ≤ B * ‖hW.toLp W‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hX.coeFn_toLp, hW.coeFn_toLp] with q hqX hqW
    rw [hqX, hqW]
    exact hPoint q
  exact hLp.trans_eq (by dsimp only [B, W]; ring)

end SignSplit

end QG.Scalar.Measurements.Laboratory
