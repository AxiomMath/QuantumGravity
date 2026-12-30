import QG.Scalar.Scattering.LateTime.Groups.LateRadialLine
import QG.Scalar.Scattering.LateTime.Angles.LateIntegralJet
import QG.Scalar.Scattering.LateTime.Angles.LateRestRow

/-! The common energy and mass bounds pass through the incident shape
integral. At the band coefficients only their log jets on the closed
incident support enter the price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering.LateRadialLine
open ScalarModel Canonical.LogMass

variable {ϑ : Cutoff} {m n : ℕ} {k : Shell n} {v : Space3} {q : Shell (2+m)}
    {δ D e : ℝ} {f : ℝ → ℂ}

/-- Translate absolute physical log mass to the chart coordinate. -/
theorem rest_mul (h : LateRadialLine ϑ k v q δ D f) {g : ℝ → ℂ} {C : ℝ}
    (hc : 0 ≤ C) (hg : LateRestJet δ e C g) (he : ∀ y, f y ≠ 0 → massAt ϑ y ≤ e) :
    LateRadialLine ϑ k v q δ (2*C*D)
      (fun y => g (Real.log ϑ.massUnit + y) * f y) := by
  let z := fun y => Real.log ϑ.massUnit + y
  have hz : ContDiff ℝ 1 z := contDiff_const.add contDiff_id
  have hm : Continuous (massAt ϑ) := continuous_const.mul Real.continuous_exp
  have hs : tsupport f ⊆ massAt ϑ ⁻¹' Icc δ e :=
    closure_minimal (s := Function.support f)
      (fun y hy => ⟨(h.support y hy).2.2.1,he y hy⟩) (isClosed_Icc.preimage hm)
  have hj (y : ℝ) (hy : y ∈ tsupport f) := hg (z y) (by
    rw [show Real.exp (z y) = massAt ϑ y by
      unfold z massAt
      rw [Real.exp_add,Real.exp_log ϑ.massUnit_pos]]
    exact hs hy)
  refine h.mul_supported (g := g ∘ z)
    (fun y hy => (hj y hy).1.comp y hz.contDiffAt) hc ?_
  intro y hy
  obtain ⟨_,h₁,h₂⟩ := hj y (subset_tsupport f hy)
  refine ⟨h₁,?_⟩
  change ‖deriv (fun x => g (Real.log ϑ.massUnit + x)) y‖ ≤ C
  rw [deriv_comp_const_add]
  exact h₂

/-- Integrate a uniform box with its genuine angular row price. -/
theorem integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℝ → α → ℂ} {g : α → ℝ} (hg : Integrable g ν)
    (hm : ∀ y, AEStronglyMeasurable (F y) ν)
    (h : ∀ᵐ a ∂ν, LateRadialLine ϑ k v q δ (g a) (fun y => F y a)) :
    LateRadialLine ϑ k v q δ (∫ a, g a ∂ν) (fun y => ∫ a, F y a ∂ν) := by
  obtain ⟨hs,hb⟩ := late_integral_line hg hm (h.mono fun _ ha => ⟨ha.smooth,ha.bound⟩)
  refine ⟨hs,fun y hy => ?_,hb⟩
  by_contra hn
  apply hy
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with a ha
  exact by_contra fun hne => hn (ha.support y hne)

theorem change_active {l : ℕ} {r : Shell (2+l)}
    (h : LateRadialLine ϑ k v q δ D f)
    (hr : ∀ y, f y ≠ 0 → ∀ i, δ ≤ ‖shellAt r (massAt ϑ y) (momentumAt ϑ v y) i‖) :
    LateRadialLine ϑ k v r δ D f := by
  refine ⟨h.smooth,fun y hy => ?_,h.bound⟩
  obtain ⟨hk,hP,hm,_⟩ := h.support y hy
  exact ⟨hk,hP,hm,hr y hy⟩

end QG.Scalar.Scattering.LateRadialLine
