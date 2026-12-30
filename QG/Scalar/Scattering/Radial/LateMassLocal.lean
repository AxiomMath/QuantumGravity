import QG.Canonical.RadialForms
import QG.Scalar.Scattering.Radial.SoftRadialSource

/-! Locality of the active form on each common spatial-total fibre and
within the fixed log-mass width. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical LogMass

open private softRadialReach_shellAt from QG.Scalar.Scattering.Radial.SoftRadialSource
open private kernel_fixed_width_eq_zero from QG.Scalar.Scattering.Radial.RadialEnergyCommute

private theorem lateMassLocal_bounds {m : ℕ} {w : ℝ} {p q : Shell m}
    (h : SoftRadialReach w p q) (hw : w ≤ 1) :
    invariantMass (total p) ≤ Real.exp 1 * invariantMass (total q) ∧
    invariantMass (total q) ≤ Real.exp 1 * invariantMass (total p) := by
  obtain ⟨hp, hq, _, _, hwidth⟩ := h
  let a := invariantMass (total p)
  let b := invariantMass (total q)
  have hposA : 0 < a := hp.2
  have hposB : 0 < b := hq.2
  have habs : |Real.log (a / b)| ≤ 1 := hwidth.trans hw
  have hlog : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hposB.ne' hposA.ne', Real.log_div hposA.ne' hposB.ne']
    ring
  have hA : a / b ≤ Real.exp 1 := by
    rw [← Real.exp_log (div_pos hposA hposB), Real.exp_le_exp]
    exact (abs_le.mp habs).2
  have hB : b / a ≤ Real.exp 1 := by
    rw [← Real.exp_log (div_pos hposB hposA), Real.exp_le_exp, hlog]
    linarith only [(abs_le.mp habs).1]
  exact ⟨(div_le_iff₀ hposB).mp hA, (div_le_iff₀ hposA).mp hB⟩

private theorem lateMassLocal_transform_congr (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {n : ℕ} {p : Shell n} (hp : massShell p) {f g : Sector n}
    (h : ∀ q, SoftRadialReach w p q → f q = g q) :
    transform ϑ (some w) f p = transform ϑ (some w) g p := by
  have hIntegrand (i : Spins n) (y : ℝ) :
      radialIntegrand ϑ (some w) f p i y = radialIntegrand ϑ (some w) g p i y := by
    by_cases hy : w ≤ |logCoordinate ϑ (total p) - y|
    · simp only [radialIntegrand, kernel_fixed_width_eq_zero ϑ hw.1 hy, Complex.ofReal_zero, zero_mul]
    · have hq := softRadialReach_shellAt ϑ hp (le_of_not_ge hy)
      simp only [radialIntegrand, restWave, h _ hq]
  have hTruncated (ε : ℝ) (i : Spins n) :
      truncated ϑ (some w) ε f p i = truncated ϑ (some w) ε g p i := by
    simp only [truncated, hIntegrand]
  funext i
  simp only [transform, hTruncated]

private theorem lateMassLocal_transform_zero (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {n : ℕ} {p : Shell n} {f : Sector n} (h : ∀ q, SoftRadialReach w p q → f q = 0) :
    transform ϑ (some w) f p = 0 := by
  funext i
  by_contra hi
  obtain ⟨q, j, hj, _, hq⟩ := softRadialSource ϑ hw.1 hi
  exact hj (by simp only [h q hq, Pi.zero_apply])

private theorem lateMassLocal_columns (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {r s : ℕ} {k : Shell r} {l : Shell s} (hl : massShell l) (hc : total k = total l)
    {u u' : Sector r} {v v' : Sector s}
    (h : ∀ q, (total k).2 = (total q).2 →
      invariantMass (total k) ≤ Real.exp 1 * invariantMass (total q) →
      invariantMass (total q) ≤ Real.exp 1 * invariantMass (total k) →
      (u k ≠ 0 ∨ u' k ≠ 0) → (v q ≠ 0 ∨ v' q ≠ 0) → u k = u' k ∧ v q = v' q) :
    (u k = 0 ∧ u' k = 0) ∨
    (u k = u' k ∧ transform ϑ (some w) v l = transform ϑ (some w) v' l) ∨
    (transform ϑ (some w) v l = 0 ∧ transform ϑ (some w) v' l = 0) := by
  by_cases hu : u k ≠ 0 ∨ u' k ≠ 0
  · have hpair (q : Shell s) (hq : SoftRadialReach w l q) (hv : v q ≠ 0 ∨ v' q ≠ 0) :
        u k = u' k ∧ v q = v' q := by
      obtain ⟨hL, hR⟩ := lateMassLocal_bounds hq hw.2
      exact h q ((congrArg Prod.snd hc).trans hq.2.2.1) (hc.symm ▸ hL) (hc.symm ▸ hR) hu hv
    by_cases he : u k = u' k
    · refine Or.inr (Or.inl ⟨he, lateMassLocal_transform_congr ϑ hw hl ?_⟩)
      intro q hq
      by_cases hv : v q ≠ 0 ∨ v' q ≠ 0
      · exact (hpair q hq hv).2
      · have hzero : v q = 0 ∧ v' q = 0 := by simpa only [not_or, not_not] using hv
        rw [hzero.1, hzero.2]
    · have hzero (q : Shell s) (hq : SoftRadialReach w l q) : v q = 0 ∧ v' q = 0 := by
        have hv : ¬ (v q ≠ 0 ∨ v' q ≠ 0) := fun hn => he (hpair q hq hn).1
        simpa only [not_or, not_not] using hv
      exact Or.inr (Or.inr ⟨lateMassLocal_transform_zero ϑ hw fun q hq => (hzero q hq).1,
        lateMassLocal_transform_zero ϑ hw fun q hq => (hzero q hq).2⟩)
  · exact Or.inl (by simpa only [not_or, not_not] using hu)

/-- The active form depends only on the jointly supported inputs with equal
spatial totals and masses within a factor of `exp 1`. -/
theorem late_mass_local {c : Constants} {x : Realized c} {r s : ℕ} (p : Packets x)
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (K : KernelRS r s) {u u' : Sector r} {v v' : Sector s}
    (h : ∀ k l, (total k).2 = (total l).2 →
      invariantMass (total k) ≤ Real.exp 1 * invariantMass (total l) →
      invariantMass (total l) ≤ Real.exp 1 * invariantMass (total k) →
      (u k ≠ 0 ∨ u' k ≠ 0) → (v l ≠ 0 ∨ v' l ≠ 0) → u k = u' k ∧ v l = v' l) :
    RadialForms.active p ϑ (some w) K u v = RadialForms.active p ϑ (some w) K u' v' := by
  have hLocal : ∀ᵐ z ∂p.measure r s,
      contraction K u (transform ϑ (some w) v) z = contraction K u' (transform ϑ (some w) v') z ∧
      contraction K (transform ϑ (some w) u) v z = contraction K (transform ϑ (some w) u') v' z := by
    filter_upwards [(p.coarea r s hr hs).1] with z hz
    constructor
    · rcases lateMassLocal_columns ϑ hw hz.2.1 hz.2.2 (h z.1) with
        ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> simp [contraction, hL, hR]
    · rcases lateMassLocal_columns ϑ hw hz.1 hz.2.2.symm
        (fun k hsp hL hR hv hu => (h k z.2 hsp.symm hR hL hu hv).symm) with
        ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> simp [contraction, hL, hR]
  unfold RadialForms.active RadialForms.entry
  rw [integral_congr_ae (hLocal.mono fun _ hz => hz.1),
    integral_congr_ae (hLocal.mono fun _ hz => hz.2)]

end QG.Scalar.Scattering
