import QG.Scalar.Geometry.Normalization.VacuumCartesianJets
import QG.Scalar.Geometry.Normalization.VacuumVerticalZeros
import QG.Scalar.Geometry.Normalization.VacuumFiberCancellation
import QG.Scalar.Geometry.Normalization.VacuumSourcePointwise
import Mathlib.MeasureTheory.Group.Integral

/-! The actual vacuum source satisfies the signed line limit on regular-zero
boxes. The derivatives in the numerator are the original spatial ones. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private vacuum_iteratedFDeriv_one_zero vacuum_iteratedFDeriv_two_zero from QG.Scalar.Geometry.Normalization.VacuumQuarticJets

private theorem vacuum_lower_line_jets {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Space3) (i : Axis) :
    (∀ k < 4, iteratedDeriv k (fun t : ℝ => h (z + t • v)) 0 = 0) ∧
    (∀ k < 3, iteratedDeriv k (fun t : ℝ => partialD h i (z + t • v)) 0 = 0) ∧
    (∀ k < 2, iteratedDeriv k (fun t : ℝ => grad2 h (z + t • v)) 0 = 0) := by
  have hG (j : Axis) : ContDiff ℝ 3 (partialD h j) := partialD_smooth hh j
  have hD (j : Axis) : ContDiff ℝ 2 (partialD (partialD h j) j) := partialD_smooth (hG j) j
  have hL : ContDiff ℝ 2 (grad2 h) := by
    unfold grad2
    exact ContDiff.sum fun j _ => hD j
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · interval_cases k
    · simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hz
    · simpa only [iteratedDeriv_affineLine hh (k := 1) (by decide), zero_smul, add_zero] using
        vacuum_iteratedFDeriv_one_zero hn hz (fun _ => v)
    · simpa only [iteratedDeriv_affineLine hh (k := 2) (by decide), zero_smul, add_zero] using
        vacuum_iteratedFDeriv_two_zero hh hn he hz (fun _ => v)
    · simpa only [iteratedDeriv_affineLine hh (k := 3) (by decide), zero_smul, add_zero] using
        vacuum_iteratedFDeriv_three_zero hh hn he hz (fun _ => v)
  · interval_cases k
    · rw [iteratedDeriv_affineLine (hG i) (k := 0) (by decide), zero_smul, add_zero,
        iteratedFDeriv_partialD_right (k := 0) (hh.of_le (by decide))]
      exact vacuum_iteratedFDeriv_one_zero hn hz _
    · rw [iteratedDeriv_affineLine (hG i) (k := 1) (by decide), zero_smul, add_zero,
        iteratedFDeriv_partialD_right (k := 1) (hh.of_le (by decide))]
      exact vacuum_iteratedFDeriv_two_zero hh hn he hz _
    · rw [iteratedDeriv_affineLine (hG i) (k := 2) (by decide), zero_smul, add_zero,
        iteratedFDeriv_partialD_right (k := 2) (hh.of_le (by decide))]
      exact vacuum_iteratedFDeriv_three_zero hh hn he hz _
  · rw [iteratedDeriv_affineLine hL (by exact_mod_cast (show k ≤ 2 by omega)), zero_smul, add_zero]
    unfold grad2
    rw [iteratedFDeriv_fun_sum_apply (fun j _ => (hD j).contDiffAt.of_le (by exact_mod_cast
      (show k ≤ 2 by omega))), sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    interval_cases k
    · rw [iteratedFDeriv_partialD_right (k := 0) ((hG j).of_le (by decide)),
        iteratedFDeriv_partialD_right (k := 1) (hh.of_le (by decide))]
      exact vacuum_iteratedFDeriv_two_zero hh hn he hz _
    · rw [iteratedFDeriv_partialD_right (k := 1) ((hG j).of_le (by decide)),
        iteratedFDeriv_partialD_right (k := 2) (hh.of_le (by decide))]
      exact vacuum_iteratedFDeriv_three_zero hh hn he hz _

/-- The spatial source tested on an affine line cancels if the line
passes through a box with uniformly positive vertical fourth derivative.
The compact support is in the prescribed vertical interval. -/
theorem tendsto_regularized_vacuum_source_affineLine {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (z v : Space3) (i : Axis) {a b c : ℝ} (hc : 0 < c)
    (h4 : ∀ t ∈ Icc a b, c ≤ iteratedFDeriv ℝ 4 h (z + t • v) (fun _ => v))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφI : tsupport φ ⊆ Icc a b)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    let u (n : ℕ) : Function3 := fun y => (h y + (r n)^4) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun n => ∫ t : ℝ, (partialD (u n) i (z + t • v) * grad2 (u n) (z + t • v)) *
      φ t) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun t => h (z + t • v)
  let g : ℝ → ℝ := fun t => partialD h i (z + t • v)
  let L : ℝ → ℝ := fun t => grad2 h (z + t • v)
  have hAff (w : Space3) (n : ℕ∞ω) : ContDiff ℝ n (fun t : ℝ => w + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hG : ContDiff ℝ 3 (partialD h i) := partialD_smooth hh i
  have hL : ContDiff ℝ 2 (grad2 h) := by
    unfold grad2
    exact ContDiff.sum fun j _ => partialD_smooth (m := 2) (partialD_smooth (m := 3) hh j) j
  have hApprox : Tendsto (fun n => ∫ t : ℝ, (r n)^4 * g t * L t * φ t /
      (√(f t + (r n)^4))^5) atTop (𝓝 0) := by
    by_cases hz : ∃ t ∈ tsupport φ, f t = 0
    swap
    · exact tendsto_quartic_source_of_positive_test_support (μ := volume) (hh.comp (hAff z 4)).continuous
        (hG.comp (hAff z 3)).continuous (hL.comp (hAff z 2)).continuous hφ hφc
        (fun t ht => lt_of_le_of_ne (hn _) (Ne.symm fun heq => hz ⟨t, ht, heq⟩)) hr hrp
    obtain ⟨t₀, ht₀, hz₀⟩ := hz
    let z₀ := z + t₀ • v
    let trans : ℝ ≃ₜ ℝ := Homeomorph.addLeft t₀
    let ψ := φ ∘ trans
    have heq (s : ℝ) : z₀ + s • v = z + (trans s) • v := by
      change z + t₀ • v + s • v = z + (t₀ + s) • v
      rw [add_smul, add_assoc]
    have hTs : tsupport ψ = trans ⁻¹' tsupport φ := by
      unfold tsupport
      rw [show Function.support ψ = trans ⁻¹' Function.support φ from rfl, trans.preimage_closure]
    have hψc : HasCompactSupport ψ := by
      unfold HasCompactSupport
      rw [hTs]
      exact trans.isCompact_preimage.mpr hφc
    have hψ0 : 0 ∈ tsupport ψ := by simpa [hTs, trans] using ht₀
    have hp : ∀ s ∈ tsupport ψ, s ≠ 0 → 0 < h (z₀ + s • v) := by
      intro s hs hsn
      rw [heq]
      refine lt_of_le_of_ne (hn _) (Ne.symm fun hh' => hsn ?_)
      have hTs' : trans s ∈ tsupport φ := by rw [hTs] at hs; exact hs
      have he := vacuum_affineLine_zero_eq hh hn he (fun q hq => hc.trans_le (h4 q (Ioo_subset_Icc_self hq)))
        (hφI hTs') (hφI ht₀) hh' hz₀
      change t₀ + s = t₀ at he
      linarith only [he]
    have h4₀ : 0 < iteratedDeriv 4 (fun s : ℝ => h (z₀ + s • v)) 0 := by
      rw [iteratedDeriv_affineLine hh (k := 4) (by decide), zero_smul, add_zero]
      exact hc.trans_le (h4 _ (hφI ht₀))
    obtain ⟨hFjet, hGjet, hLjet⟩ := vacuum_lower_line_jets hh hn he hz₀ v i
    refine (tendsto_quartic_source_of_unique_test_zero (hh.comp (hAff z₀ 4)) (hG.comp (hAff z₀ 3))
      (hL.comp (hAff z₀ 2)) (hφ.comp trans.continuous) hψc h4₀ hFjet hGjet hLjet hψ0 hp hr hrp).congr
      fun n => ?_
    simp only [heq, Function.comp_def]
    exact integral_add_left_eq_self (fun t => (r n)^4 * g t * L t * φ t /
      (√(f t + (r n)^4))^5) t₀
  dsimp only
  have ht := hApprox.const_mul ((16 : ℝ)⁻¹)
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [regularized_vacuum_source_eq_sqrt (hh.of_le (by decide)) hn he (hrp n) i]
  dsimp only [f, g, L]
  ring

end QG.Scalar.Geometry
