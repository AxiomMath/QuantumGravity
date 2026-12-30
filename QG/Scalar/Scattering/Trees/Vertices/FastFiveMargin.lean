import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer

/-! A common outgoing hard margin and the vanishing marked channel on that margin. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

/-- Positive normalized outgoing energies have a common lower bound on the
compact hard set, using each outgoing configuration's own total. -/
theorem fastFive_hard_margin {P : Set (Shell 2)} {Q : Set (Shell 3)} (h : Hard P Q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ q ∈ Q, ∀ a : Fin 3,
      δ ≤ -minkowski (total q) (nullVec (q a)) / (invariantMass (total q))^2 := by
  obtain ⟨_, hQ, ε, hε, _, hHard, _⟩ := h
  by_cases hne : Q.Nonempty
  · let f (a : Fin 3) (q : Shell 3) :=
      -minkowski (total q) (nullVec (q a)) / (invariantMass (total q))^2
    have hMass (q : Shell 3) (hq : q ∈ Q) : 0 < invariantMass (total q) :=
      hε.trans_le (hHard q hq).2
    have hPos (a : Fin 3) (q : Shell 3) (hq : q ∈ Q) : 0 < f a q := by
      have hFuture : ‖(total q).2‖ < (total q).1 :=
        ordinary_total_future_of_mass_pos q (hMass q hq)
      have hLeg : 0 < ‖q a‖ := hε.trans_le ((hHard q hq).1 a)
      apply div_pos (neg_pos.mpr ?_) (sq_pos_of_pos (hMass q hq))
      change -(total q).1 * ‖q a‖ + ⟪(total q).2, q a⟫_ℝ < 0
      linarith only [mul_lt_mul_of_pos_right hFuture hLeg, real_inner_le_norm (total q).2 (q a)]
    have hCont (a : Fin 3) : ContinuousOn (f a) Q := by
      dsimp only [f]
      apply ContinuousOn.div
      · apply Continuous.continuousOn
        unfold total minkowski nullVec
        fun_prop
      · apply Continuous.continuousOn
        unfold invariantMass total minkowski nullVec
        fun_prop
      · intro q hq
        exact (sq_pos_of_pos (hMass q hq)).ne'
    have hMin (a : Fin 3) : ∃ q₀ ∈ Q, ∀ q ∈ Q, f a q₀ ≤ f a q := by
      obtain ⟨q₀, hq₀, hqmin⟩ := hQ.exists_isMinOn hne (hCont a)
      exact ⟨q₀, hq₀, fun q hq => hqmin hq⟩
    choose q₀ hq₀ hqmin using hMin
    obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_min_image (fun a => f a (q₀ a)) Finset.univ_nonempty
    refine ⟨min (1/2) (f a₀ (q₀ a₀)), lt_min (by norm_num) (hPos a₀ _ (hq₀ a₀)),
      min_le_left _ _, fun q hq a => ?_⟩
    exact (min_le_right _ _).trans ((ha₀ a (Finset.mem_univ a)).trans (hqmin a q hq))
  · refine ⟨1/2, by norm_num, le_rfl, ?_⟩
    intro q hq
    exact (hne ⟨q, hq⟩).elim

/-- With three outgoing tensor labels the original mark is excluded.
A positive outgoing energy floor excludes the added mark at small mass. -/
theorem fastFive_mark_zero_all (A : CollisionData) (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ (p : Shell 2) (q : Shell 3),
      invariantMass (total p) ∈ Set.Ioc 0 m₀ → (∀ a, δ ≤ markedRho p q a) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, j a ≠ sc) → marked A c true p q i j = 0 ∧
        ∀ original weight, weightedMark A c original weight p q i j = 0 := by
  let m₀ := min 1 δ / c.vertex
  have hv := vertex_pos c
  refine ⟨m₀, div_pos (lt_min zero_lt_one hδ) hv, ?_⟩
  intro p q hm hRho i j hTensor
  have hz : 0 ≤ markedZ c p := (mul_pos hv hm.1).le
  have hzMin : markedZ c p ≤ min 1 δ := (le_div_iff₀' hv).mp hm.2
  have hCube : markedZ c p ^ 3 ≤ 1 :=
    (pow_le_pow_left₀ hz (hzMin.trans (min_le_left _ _)) 3).trans_eq (one_pow 3)
  have hFourth : markedZ c p ^ 4 ≤ δ := by
    calc
      _ = markedZ c p * markedZ c p ^ 3 := by ring
      _ ≤ markedZ c p := mul_le_of_le_one_right hz hCube
      _ ≤ δ := hzMin.trans (min_le_right _ _)
  have hWindow (a : Fin 3) : markedWindow A c p q a = 0 := by
    by_contra hn
    exact (not_lt_of_ge (hFourth.trans (hRho a))) (markedWindow_cuts A c p q a hm.1 hn).softUpper
  have hSpecies (a : Fin 3) : ¬(allScalar i ∧ ∀ b ≠ a, j b = sc) := by
    intro ha
    obtain ⟨b, hb⟩ := exists_ne a
    exact hTensor b (ha.2 b hb)
  constructor
  · unfold marked
    refine Finset.sum_eq_zero fun a _ => ?_
    cases j a with
    | inr => rfl
    | inl x =>
      obtain ⟨u, v⟩ := x
      simp [hSpecies a, hWindow a]
  · intro original weight
    unfold weightedMark
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold markEntry
    cases j a with
    | inr => exact mul_zero _
    | inl x =>
      obtain ⟨u, v⟩ := x
      cases original <;> simp [hSpecies a, hWindow a]

end QG.Scalar.Scattering
