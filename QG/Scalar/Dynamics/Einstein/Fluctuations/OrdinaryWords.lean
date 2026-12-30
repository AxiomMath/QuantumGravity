import QG.Scalar.Scattering.PhaseSpace.Conservation
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedGraph
import QG.Scalar.Scattering.Products.OrderedLift
import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The right hand side of the ordered fluctuation experiment. The inverse
tangent acts on the unweighted one-particle space. Its images need no
additional energy or infrared regularity to form the entire Stone word. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering InnerProductSpace Recognition

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

private theorem lift_bound (S : Sectors H) (r s n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ M : Op H, ‖orderedAct (orderedLift S r s M) n‖ ≤ C * ‖M‖ := by
  let B (k : ℕ) := ‖orderedSplit S r (k-s)‖ * ‖orderedSplit S s (k-s)‖
  refine ⟨∑ k ∈ Finset.range (n+1), B k, Finset.sum_nonneg fun _ _ => by
    unfold B
    positivity, fun M => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [orderedLift]
  split
  · let I := ContinuousLinearMap.id ℂ H.E
    have hT : ‖orderedTensorMap M I‖ ≤ ‖M‖ :=
      (orderedTensorMap_norm_le M I).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    unfold orderedBlock
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    unfold B
    rw [ContinuousLinearMap.adjoint.norm_map, mul_assoc, mul_comm _ ‖M‖]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
  · rw [norm_zero]
    unfold B
    positivity

variable {c : Constants} {x : Realized c} (w : Field x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar)

include hF in
private theorem free_stone {f : Amp} (hf : Amplitude f) :
    Stone (w.freeΦ f) (fun t => S.displacement (t • f)) := by
  have h := w.ordinary f hf
  rw [hF] at h
  exact h

include hF in
/-- A common bound at a finite occupation cutoff, including the actual
maximal graph of the ordinary Stone generator. -/
theorem ordinaryLetter (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → ∀ {v : x.H.E}, v ∈ orderedLow S n →
      ∃ y, Graph (w.freeΦ f).operator v y ∧ y ∈ orderedLow S (n+2) ∧
        ‖y‖ ≤ C * normAmp f * ‖v‖ := by
  obtain ⟨A, hA, h₁⟩ := lift_bound S 1 0 n
  obtain ⟨B, hB, h₂⟩ := lift_bound S 0 1 n
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro f hf v hv
  let p := packets x
  let X := rankOne ℂ (p.single f) S.vac
  let Y := rankOne ℂ S.vac (p.single f)
  let T := (-Complex.I) • (orderedLift S 1 0 X + (-1 : ℂ) • orderedLift S 0 1 Y)
  have hexp : OrderedExpansion S T (fun a b => -Complex.I *
      (pairAmp (configuration a) f - pairAmp f (configuration b))) := by
    have h := ((orderedLift_expansion S (r := 1) (by decide) 0 X).add
      ((orderedLift_expansion S (r := 0) (by decide) 1 Y).smul (-1))).smul (-Complex.I)
    have hb (b : realFrameSpace) :
        ⟪p.single f, orderedPower S 1 b⟫_ℂ = pairAmp f (configuration b) := by
      rw [orderedPower_single p S hF, single_inner p hf (config_valid b)]
    simpa only [X, Y, inner_right_rankOne_apply, orderedPower_zero, S.vac_unit, one_mul,
      mul_one, orderedPower_single_pair p S hF _ hf, hb, neg_one_mul, sub_eq_add_neg] using h
  refine ⟨orderedAct T n v, hexp.graph ?_ hv, hexp.act_low le_rfl hv, ?_⟩
  · intro b
    obtain ⟨y, hy, he⟩ := ordinary_graph S hf (config_valid b) (free_stone w S hF hf)
    exact ⟨y, hy, fun a => by rw [he (config_valid a), config_pair]⟩
  · apply (orderedAct T n).le_of_opNorm_le
    unfold T
    rw [orderedAct_smul, norm_smul, norm_neg, Complex.norm_I, one_mul,
      orderedAct_add, orderedAct_smul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [X, norm_rankOne, S.vac_norm, mul_one, single_norm p hf] using h₁ X
    · rw [norm_smul, norm_neg, norm_one, one_mul]
      simpa only [Y, norm_rankOne, S.vac_norm, one_mul, single_norm p hf] using h₂ Y

include hF in
/-- The ordinary word on the vacuum evaluates in every length. The same
assertion applies at each suffix, including repetitions of a mark. -/
theorem ordinaryWord (g : List Amp) (hg : ∀ f ∈ g, Amplitude f) :
    ∃ v, Targets.Evaluates (g.map fun f => (w.freeΦ f).operator) x.o v ∧
      v ∈ orderedLow S (2*g.length) := by
  induction g with
  | nil =>
    have h : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
    exact ⟨x.o, rfl, by rw [h]; exact orderedLow_vac S⟩
  | cons f g ih =>
    obtain ⟨v, hv, hl⟩ := ih fun a ha => hg a (List.mem_cons_of_mem f ha)
    obtain ⟨_, _, h⟩ := ordinaryLetter w S hF (2*g.length)
    obtain ⟨y, ⟨hd, he⟩, hy, _⟩ := h (hg f List.mem_cons_self) hl
    exact ⟨y, ⟨⟨v, hd⟩, hv, he⟩, by simpa only [List.length_cons, Nat.mul_succ] using hy⟩

include hF in
/-- The same constant works for differences on the same number interval.
It measures the difference of labels in the original amplitude norm. -/
theorem ordinaryLetterDiff (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f g : Amp}, Amplitude f → Amplitude g →
      ∀ {v y z : x.H.E}, v ∈ orderedLow S n →
      Graph (w.freeΦ f).operator v y → Graph (w.freeΦ g).operator v z →
      ‖y-z‖ ≤ C * normAmp (f-g) * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := ordinaryLetter w S hF n
  refine ⟨C, hC, ?_⟩
  intro f g hf hg v y z hv hy hz
  have hd := amplitude_sub hf hg
  obtain ⟨a, ha, _, he⟩ := h hd hv
  have hsum := ordinary_graph_add S hd hg (free_stone w S hF hd) (free_stone w S hF hg)
    (free_stone w S hF (amplitude_add hd hg)) ha hz
  rw [sub_add_cancel] at hsum
  rw [QG.Spectral.graphUnique hy hsum, add_sub_cancel_right]
  exact he

include hF in
theorem ordinaryVacuum {f : Amp} (hf : Amplitude f) :
    ∃ y, Graph (w.freeΦ f).operator x.o y ∧ ⟪x.o, y⟫_ℂ = 0 := by
  obtain ⟨y, hy, hs⟩ := ordinary_vacuum_graph S hf (free_stone w S hF hf)
  rw [show x.o = x.F.o from x.Q.vacuum, hF]
  refine ⟨y, hy, ?_⟩
  change ⟪S.expVec 0, y⟫_ℂ = 0
  simpa [pairAmp] using hs zero_amplitude

end QG.Scalar.Dynamics.Einstein
