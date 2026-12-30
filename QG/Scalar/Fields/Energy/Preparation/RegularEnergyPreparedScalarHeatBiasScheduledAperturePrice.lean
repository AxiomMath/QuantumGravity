import QG.Scalar.Geometry.CalibrationNative.NativeAperture
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative prices for the aperture with the original spatial Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeStageDifferentiation

section CompactIntegral

universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [ProperSpace E] in
private theorem scheduled_partialFirst_profile {F : E × Space3 → V} {n : ℕ}
    (hF : ContDiff ℝ (n + 1 : ℕ) F) (x : E × Space3) :
    ContDiff ℝ n (partialFirst F) ∧
      ‖iteratedFDeriv ℝ n (partialFirst F) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F x‖ := by
  let T := ContinuousLinearMap.inl ℝ E Space3
  let L := (ContinuousLinearMap.compL ℝ E (E × Space3) V).flip T
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    change ‖f.comp T‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le f T).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E Space3))
  have hF' : ContDiff ℝ n (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  refine ⟨L.contDiff.comp hF', ?_⟩
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ F) x‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ F) x‖ :=
      L.norm_iteratedFDeriv_comp_left hF'.contDiffAt le_rfl
    _ ≤ ‖iteratedFDeriv ℝ n (fderiv ℝ F) x‖ := mul_le_of_le_one_left (norm_nonneg _) hL
    _ = _ := norm_iteratedFDeriv_fderiv

/-- A joint integrand derivative profile bounds the coefficient derivative of
the compact integral at the same order, times the volume of its spatial set. -/
theorem regularHeatScheduled_compactIntegral_deriv_le {K : Set Space3} (hK : IsCompact K)
    {F : E × Space3 → V} {n : ℕ} (hF : ContDiff ℝ n F) (p : E) {D : ℝ}
    (hD : ∀ y ∈ K, ‖iteratedFDeriv ℝ n F (p, y)‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (compactIntegral K F) p‖ ≤ D * volume.real K := by
  induction n generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hD ⊢
    let μ := (volume : Measure Space3).restrict K
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
    simpa [μ, compactIntegral, measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => F (p, y)) (C := D) (by
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        exact hD y hy))
  | succ n ih =>
    have hOne : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos n)
    have hd : fderiv ℝ (compactIntegral K F) = compactIntegral K (partialFirst F) :=
      funext fun q => (compactIntegral_hasFDerivAt hOne hK q).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    exact ih (scheduled_partialFirst_profile hF (p, 0)).1 fun y hy =>
      (scheduled_partialFirst_profile hF (p, y)).2.trans (hD y hy)

end CompactIntegral

/-- One spatial ball contains the support locally at every point of a compact
coefficient set. The same ball can be used for every derivative order. -/
theorem regularHeatScheduled_aperture_commonBall_on_compact {s : Schedule} {j : ℕ}
    (S : Stage s j) {V : Set (Coeff S)} (hV : IsCompact V) :
    ∃ H > (0 : ℝ), ∀ p ∈ V, ∀ᶠ q in 𝓝 p,
      Function.support (weight S.probe S.cutoff (amplitude S q)) ⊆ closedBall 0 H := by
  classical
  choose r hr hBall using aperture_commonBall S
  let U (p : V) : Set (Coeff S) :=
    interior {q | Function.support (weight S.probe S.cutoff (amplitude S q)) ⊆ closedBall 0 (r p)}
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover U (fun _ => isOpen_interior) fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.mpr (hBall p)⟩
  let H := 1 + ∑ p ∈ t, r p
  refine ⟨H, by dsimp [H]; linarith [Finset.sum_nonneg (fun p (_ : p ∈ t) => (hr p).le)], ?_⟩
  intro p hp
  obtain ⟨w, hwt, hpw⟩ := mem_iUnion₂.mp (ht hp)
  have hrH : r w ≤ H := by
    have h := Finset.single_le_sum (f := fun p : V => r p)
      (fun p (_ : p ∈ t) => (hr p).le) hwt
    dsimp [H]
    linarith
  filter_upwards [isOpen_interior.mem_nhds hpw] with q hq
  exact (interior_subset hq).trans (closedBall_subset_closedBall hrH)

/-- The same ball prices all orders on the closed coefficient collar. The
joint integrand bound is allowed to vary by order and coefficient. -/
theorem regularHeatScheduled_aperture_deriv_le_on_compact {s : Schedule} {j : ℕ}
    (S : Stage s j) {V : Set (Coeff S)} (hV : IsCompact V) :
    ∃ H > (0 : ℝ), ∀ p ∈ V, ∀ (n : ℕ) (D : ℝ),
      (∀ y ∈ closedBall 0 H, ‖iteratedFDeriv ℝ n (weightIntegrand S) (p, y)‖ ≤ D) →
      ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ D * volume.real (closedBall (0 : Space3) H) := by
  obtain ⟨H, hH, hBall⟩ := regularHeatScheduled_aperture_commonBall_on_compact S hV
  refine ⟨H, hH, fun p hp n D hD => ?_⟩
  have hEq : aperture S =ᶠ[𝓝 p] compactIntegral (closedBall 0 H) (weightIntegrand S) := by
    filter_upwards [hBall p hp] with q hq
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => not_not.mp fun h => hy (hq h))
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact regularHeatScheduled_compactIntegral_deriv_le (isCompact_closedBall 0 H)
    (weight_contDiff S n) p hD

/-- The exact aperture and first moment use one ball for every finite derivative
order at the coefficient in question. The multiplier of the joint integrand
derivative profile is the volume of that same ball. -/
theorem regularHeatScheduled_aperture_and_moment_deriv_le {s : Schedule} {j : ℕ}
    (S : Stage s j) (p : Coeff S) :
    ∃ H > (0 : ℝ), ∀ (n : ℕ) (D₀ D₁ : ℝ),
      (∀ y ∈ closedBall 0 H, ‖iteratedFDeriv ℝ n (weightIntegrand S) (p, y)‖ ≤ D₀) →
      (∀ y ∈ closedBall 0 H, ‖iteratedFDeriv ℝ n (momentIntegrand S) (p, y)‖ ≤ D₁) →
      ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ D₀ * volume.real (closedBall (0 : Space3) H) ∧
      ‖iteratedFDeriv ℝ n (firstMoment S) p‖ ≤ D₁ * volume.real (closedBall (0 : Space3) H) := by
  obtain ⟨H, hH, hD, hQ⟩ := aperture_eventuallyEq_compact S p
  refine ⟨H, hH, fun n D₀ D₁ h₀ h₁ => ?_⟩
  rw [(hD.iteratedFDeriv ℝ n).eq_of_nhds, (hQ.iteratedFDeriv ℝ n).eq_of_nhds]
  have hK := isCompact_closedBall (0 : Space3) H
  have hW : ContDiff ℝ n (weightIntegrand S) := weight_contDiff S n
  exact ⟨regularHeatScheduled_compactIntegral_deriv_le hK hW p h₀,
    regularHeatScheduled_compactIntegral_deriv_le hK (hW.smul contDiff_snd) p h₁⟩

end QG.Scalar.Fields
