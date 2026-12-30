import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredLattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Uniform Schwartz sections of jointly smooth envelopes supported in
one fixed cube. The dilation and demodulation parameters stay in a
compact set even as the physical carrier tends to infinity. -/

noncomputable section
open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

set_option autoImplicit false

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem compactEnvelope_slice_iterated {F : P × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (p : P) (x : Space3) :
    iteratedFDeriv ℝ n (fun y => F (p, y)) x =
      (iteratedFDeriv ℝ n F (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P Space3) := by
  let a : P × Space3 := (p, 0)
  let L := ContinuousLinearMap.inr ℝ P Space3
  have he : (fun y => F (p, y)) = ((F ∘ (fun y => a + y)) ∘ L) := by
    funext y
    simp [a, L]
  have ht : ContDiff ℝ ∞ (F ∘ (fun y => a + y)) := hF.comp (contDiff_const.add contDiff_id)
  rw [he, L.iteratedFDeriv_comp_right ht x (by simp)]
  change (iteratedFDeriv ℝ n (fun y : P × Space3 => F (a + y)) (L x)).compContinuousLinearMap
    (fun _ => L) = _
  rw [iteratedFDeriv_comp_add_left]
  simp [a, L]

def grazingCompactEnvelope {F : P × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    {H : Set Space3} (hH : IsCompact H) (hzero : ∀ p x, x ∉ H → F (p, x) = 0)
    (p : P) : 𝓢(Space3, ℂ) :=
  (HasCompactSupport.intro hH (hzero p)).toSchwartzMap
    (hF.comp (contDiff_const.prodMk contDiff_id))

@[simp] theorem grazingCompactEnvelope_apply {F : P × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    {H : Set Space3} (hH : IsCompact H) (hzero : ∀ p x, x ∉ H → F (p, x) = 0)
    (p : P) (x : Space3) :
    grazingCompactEnvelope hF hH hzero p x = F (p, x) := rfl

theorem grazingCompactEnvelope_uniform {F : P × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    {A : Set P} (hA : IsCompact A) {H : Set Space3} (hH : IsCompact H)
    (hzero : ∀ p x, x ∉ H → F (p, x) = 0) :
    ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧ ∀ p ∈ A, ∀ i,
      schwartzSeminormFamily ℝ Space3 ℂ i (grazingCompactEnvelope hF hH hzero p) ≤ S i := by
  let D (n : ℕ) (q : P × Space3) := (iteratedFDeriv ℝ n F q).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inr ℝ P Space3)
  have hD (n : ℕ) : Continuous (D n) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ P Space3)).continuous.comp
      (hF.continuous_iteratedFDeriv (m := n) (by simp))
  have hBound (i : ℕ × ℕ) : ∃ M ≥ 0, ∀ q ∈ A ×ˢ H,
      ‖q.2‖ ^ i.1 * ‖D i.2 q‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hA.prod hH).exists_bound_of_continuousOn
      (((continuous_snd.norm.pow i.1).mul (hD i.2).norm).continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun q hq => ?_⟩
    have hqM : ‖q.2‖ ^ i.1 * ‖D i.2 q‖ ≤ M := by
      have h := hM q hq
      change ‖‖q.2‖ ^ i.1 * ‖D i.2 q‖‖ ≤ M at h
      rwa [Real.norm_of_nonneg (by positivity)] at h
    exact hqM.trans (le_max_left _ _)
  choose S hS hPt using hBound
  refine ⟨S, hS, ?_⟩
  intro p hp i
  apply SchwartzMap.seminorm_le_bound ℝ i.1 i.2 _ (hS i)
  intro x
  change ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (fun y => F (p, y)) x‖ ≤ S i
  by_cases hx : x ∈ H
  · rw [compactEnvelope_slice_iterated hF]
    exact hPt i (p, x) ⟨hp, hx⟩
  · have he : (fun y => F (p, y)) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      Filter.mem_of_superset (hH.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hzero p y hy
    have he' : (fun y => F (p, y)) =ᶠ[𝓝[univ] x] (fun _ => (0 : ℂ)) := by simpa using he
    rw [← iteratedFDerivWithin_univ, he'.iteratedFDerivWithin_eq (hzero p x hx) i.2,
      iteratedFDerivWithin_univ]
    simpa using hS i


end QG.Scalar.Laboratory.NativePilotAdmission
