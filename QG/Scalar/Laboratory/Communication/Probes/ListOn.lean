import QG.Scalar.Laboratory.Communication.Probes.ListCore
import QG.Scalar.Laboratory.Communication.Probes.ListRegion
import QG.Scalar.Laboratory.Communication.Probes.SignedCut

/-! The large-width part with all logarithms paid explicitly, on the
same signed list and spin support used for free-graph convergence. -/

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

variable (P : SignSplit a d e) (s : Spins m)

/-- Restrict the ordinary momenta before spin inclusion. This keeps the
same removal weights on the two parts of the limiting kernel. -/
theorem moderate_mem (ρ : ℝ) {Z : Shell m → ℂ}
    (h : MemLp (costly 0 (P.kernel s Z)) 2 ((dm d).prod (dm e))) :
    MemLp (costly 0 (P.kernel s ((moderate ρ m).indicator Z))) 2 ((dm d).prod (dm e)) := by
  let U : Set (Modes d × Modes e) := {p | P.collect (p.1.1,p.2.1) ∈ moderate ρ m}
  have hm : MeasurableSet U :=
    (P.collect_preserving.measurable.comp
      (measurable_fst.fst.prodMk measurable_snd.fst)) (moderate_measurable ρ m)
  have heq : costly 0 (P.kernel s ((moderate ρ m).indicator Z)) =
      U.indicator (costly 0 (P.kernel s Z)) := by
    funext p
    by_cases hp : P.collect (p.1.1,p.2.1) ∈ moderate ρ m
    · rw [Set.indicator_of_mem (show p ∈ U from hp)]
      simp [kernel, spinKernel, costly, Set.indicator, hp]
    rw [Set.indicator_of_notMem (show p ∉ U from hp)]
    simp [kernel, spinKernel, costly, Set.indicator, hp]
  rw [heq]
  exact h.indicator hm.nullMeasurableSet

private theorem moderate_point (R : Smoothing) {C : ℝ} (hC : 0 ≤ C)
    {ρ : ℝ} (hρ : 2 ≤ ρ) {Z : Shell m → ℂ} (hDom : ∀ q, ‖Z q‖ ≤ C * listEnvelope R a ρ q)
    (q : Shell m) :
    ‖(moderate ρ m).indicator Z q‖ ≤
      (C + 1) * (6 * (1 + Real.log ρ))^m * listCore R a ρ q := by
  let A := (6 * (1 + Real.log ρ))^m
  let t := ‖labSplitTimeFactor R ρ (signedFrequency a q)‖ * radialTail (ρ • signedVector a q)
  let r := ∏ i, radialTail (q i)
  have hA : 0 ≤ A := by
    have := Real.log_nonneg (by linarith : 1 ≤ ρ)
    unfold A
    positivity
  have ht : 0 ≤ t := mul_nonneg (norm_nonneg _) (radialTail_pos _).le
  have hr : 0 ≤ r := Finset.prod_nonneg fun i _ => (radialTail_pos _).le
  change _ ≤ (C+1) * A * (t * r)
  by_cases hq : q ∈ moderate ρ m
  · rw [Set.indicator_of_mem hq]
    calc
      _ ≤ C * (t * ∏ i, logTail (q i)) := hDom q
      _ ≤ C * (t * (A * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (moderate_prod hq) ht) hC
      _ = C * A * (t * r) := by ring
      _ ≤ _ := by gcongr; linarith
  rw [Set.indicator_of_notMem hq, norm_zero]
  positivity

theorem moderate_kernel (R : Smoothing) {C : ℝ} (hC : 0 ≤ C)
    {ρ : ℝ} (hρ : 2 ≤ ρ) {Z : Shell m → ℂ} (hDom : ∀ q, ‖Z q‖ ≤ C * listEnvelope R a ρ q)
    (p : Modes d × Modes e) :
    ‖P.kernel s ((moderate ρ m).indicator Z) p‖ ≤
      (C + 1) * (6 * (1 + Real.log ρ))^m * listCore R a ρ (P.collect (p.1.1,p.2.1)) := by
  exact (P.kernel_le s ((moderate ρ m).indicator Z) p).trans
    (moderate_point R hC hρ hDom (P.collect (p.1.1,p.2.1)))

end SignSplit

end QG.Scalar.Measurements.Laboratory
