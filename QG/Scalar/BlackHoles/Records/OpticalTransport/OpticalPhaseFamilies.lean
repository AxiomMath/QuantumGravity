import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalPhaseIntegration
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A common repeated integration-by-parts bound for compact families of
smooth nonstationary phases. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem optical_partial_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set P} (ho : IsOpen O) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : P × ℝ => deriv (fun x => f (p.1, x)) p.2) (O ×ˢ univ) := by
  have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := ho.prod isOpen_univ
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((0, 1) : P × ℝ)))).congr ?_
  rintro ⟨p, x⟩ hp
  have hF := (hf.differentiableOn (by simp) (p, x) hp).differentiableAt (hopen.mem_nhds hp)
  have hx : HasDerivAt (fun y : ℝ => (p, y)) ((0, 1) : P × ℝ) x :=
    (hasDerivAt_const x p).prodMk (hasDerivAt_id' x)
  exact (hF.hasFDerivAt.comp_hasDerivAt x hx).deriv

private theorem optical_phaseAmplitude_family {O : Set P} (ho : IsOpen O)
    {φ : P × ℝ → ℝ} {A : P × ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (O ×ˢ univ)) (hA : ContDiffOn ℝ ∞ A (O ×ˢ univ))
    (hne : ∀ p ∈ O, ∀ x, deriv (fun y => φ (p, y)) x ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : P × ℝ =>
      opticalPhaseAmplitude (fun x => φ (p.1, x)) (fun x => A (p.1, x)) n p.2) (O ×ˢ univ) := by
  induction n with
  | zero => exact hA
  | succ n hn =>
    have hp := (optical_partial_smooth ho hφ).inv (fun p hp => hne p.1 hp.1 p.2)
    exact optical_partial_smooth ho (hp.smul hn)

/-- One constant controls the integral throughout a compact parameter set
on which all phases are smooth and nonstationary. The order is arbitrary
and the oscillation scale may vary independently over all positive reals. -/
theorem optical_phase_family_integral_bound {O K : Set P} (ho : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {a b : ℝ} (hab : a < b) {φ : P × ℝ → ℝ} {A : P × ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (O ×ˢ univ)) (hA : ContDiffOn ℝ ∞ A (O ×ˢ univ))
    (hne : ∀ p ∈ O, ∀ x, deriv (fun y => φ (p, y)) x ≠ 0)
    (hS : ∀ p ∈ K, tsupport (fun x => A (p, x)) ⊆ Ioo a b) (n : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ k > 0, ‖∫ x in a..b, A (p, x) * cis (k * φ (p, x))‖ ≤ C / k ^ n := by
  let B := fun p : P × ℝ =>
    opticalPhaseAmplitude (fun x => φ (p.1, x)) (fun x => A (p.1, x)) n p.2
  have hB : ContDiffOn ℝ ∞ B (O ×ˢ univ) := optical_phaseAmplitude_family ho hφ hA hne n
  have hc : ContinuousOn (fun p => ‖B p‖) (K ×ˢ Icc a b) :=
    hB.continuousOn.norm.mono (Set.prod_mono hKO (subset_univ _))
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).bddAbove_image hc
  refine ⟨max C 0 * (b - a), mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hab.le),
    fun p hp k hk => ?_⟩
  have hφ' : ContDiff ℝ ∞ (fun x => φ (p, x)) := by
    apply contDiffOn_univ.mp
    exact hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨hKO hp, mem_univ _⟩)
  have hA' : ContDiff ℝ ∞ (fun x => A (p, x)) := by
    apply contDiffOn_univ.mp
    exact hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨hKO hp, mem_univ _⟩)
  apply optical_phase_integral_bound hab hk hφ' (hne p (hKO hp)) hA' (hS p hp) n
  intro x hx
  have hm : (p, x) ∈ K ×ˢ Icc a b := ⟨hp, hx⟩
  exact (hC (mem_image_of_mem _ hm)).trans (le_max_left _ _)

end QG.Scalar.Records
