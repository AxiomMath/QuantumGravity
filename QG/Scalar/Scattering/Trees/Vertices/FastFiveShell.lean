import QG.Scalar.Scattering.Trees.Vertices.FastFiveInputs
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound

/-! Fast five-leg inputs on the unit-mass rest shell. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private derivativeMultiplier_ordinary_unit_norm_le from
  QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound

private theorem restPairNorm (p : Shell 2) (hp : total p = (1, 0)) (a : Fin 2) :
    ‖p a‖ = 1 / 2 := by
  have hTime : ‖p 0‖ + ‖p 1‖ = 1 := by
    simpa only [total, Fin.sum_univ_two, Prod.fst_add, nullVec, Prod.fst] using congrArg Prod.fst hp
  have hSpace : p 0 + p 1 = 0 := by
    simpa only [total, Fin.sum_univ_two, Prod.snd_add, nullVec, Prod.snd] using congrArg Prod.snd hp
  have hEqual : ‖p 0‖ = ‖p 1‖ := by rw [eq_neg_of_add_eq_zero_left hSpace, norm_neg]
  have h₀ : ‖p 0‖ = 1 / 2 := by linarith only [hTime, hEqual]
  have h₁ : ‖p 1‖ = 1 / 2 := by linarith only [hTime, hEqual]
  fin_cases a
  · exact h₀
  · exact h₁

private theorem incomingPairTotal (p : Shell 2) (q : Shell 3) (hp : total p = (1, 0))
    {a b : Fin 2} (hab : a ≠ b) :
    signedLegs p q (.inl a) + signedLegs p q (.inl b) = (1, 0) := by
  have hPair : ({a, b} : Finset (Fin 2)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hab, Fintype.card_fin]
  have hTotal : ∑ t ∈ ({a, b} : Finset (Fin 2)), nullVec (p t) = (1, 0) := by
    rw [hPair]
    exact hp
  change nullVec (p a) + nullVec (p b) = _
  rwa [Finset.sum_pair hab] at hTotal

private theorem basisModeTime (k : Space3) (t : Component) (b : Index) :
    (basisMode k t).1 0 b = 0 := by
  rcases t with ⟨a, b'⟩ | a <;> simp [basisMode, spatialPolarization, scalarMode]

private theorem nonScalarBasis (k : Space3) {t : Component} (ht : t ≠ sc) :
    (basisMode k t).2 = 0 := by
  rcases t with ⟨a, b⟩ | ⟨⟩
  · rfl
  · exact (ht rfl).elim

/-- The two incoming scalar modes and three outgoing tensor modes supply
the fast tree inputs pointwise on the unit-mass rest shell. The outgoing
energy margin is `δ`, and the incoming legs each have energy `1/2`. -/
theorem fastFiveInputs_rest {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2)
    (p : Shell 2) (q : Shell 3) (hp : total p = (1, 0)) (hq : total q = (1, 0))
    (hqδ : ∀ a, δ ≤ ‖q a‖) (i : Spins 2) (j : Spins 3)
    (hi : ∀ a, i a = sc) (hj : ∀ a, j a ≠ sc) :
    FastFiveInputs δ (signedLegs p q)
      (Sum.elim (fun a => basisMode (p a) (i a)) (fun a => basisMode (q a) (j a))) := by
  let u : PairIndex 2 3 → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun a => basisMode (q a) (j a))
  change FastFiveInputs δ (signedLegs p q) u
  have hHalf := restPairNorm p hp
  have hpNe (a : Fin 2) : p a ≠ 0 := norm_pos_iff.mp (by rw [hHalf a]; norm_num)
  have hqNe (a : Fin 3) : q a ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hqδ a))
  have hIn (a : Fin 2) : u (.inl a) = scalarMode := congrArg (basisMode (p a)) (hi a)
  have hOut (a : Fin 3) : (u (.inr a)).2 = 0 := nonScalarBasis (q a) (hj a)
  refine {
    total := by rw [signedLegs_sum_eq, hp, hq, sub_self]
    null := signedLegs_null_on_pairTriple p q
    energy := ?_
    screen := signed_basisMode_covariantScreen p q i j hpNe hqNe
    time := ?_
    metric := ?_
    scalar := ?_
    past := ?_
    product := ?_
    derivative := ?_
  }
  · intro a
    cases a with
    | inl a =>
      change |‖p a‖| ∈ Icc δ 1
      rw [abs_of_nonneg (norm_nonneg _), hHalf a]
      exact ⟨hd, by norm_num⟩
    | inr a =>
      change |-‖q a‖| ∈ Icc δ 1
      rw [abs_neg, abs_of_nonneg (norm_nonneg _)]
      exact ⟨hqδ a, ordinary_norm_le_rest_mass q hq a⟩
  · intro a b
    cases a <;> exact basisModeTime _ _ b
  · intro a b t
    cases a <;> exact basisMode_metric_norm_le _ _ b t
  · intro a
    cases a <;> exact basisMode_scalar_norm_le _ _
  · intro a ha
    cases a with
    | inl a => exact (ha (by rw [hIn a]; rfl)).elim
    | inr a => exact neg_le_neg (hqδ a)
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hab' : a ≠ b := fun he => hab (congrArg Sum.inl he)
        rw [hIn a, hIn b, squareMass, Finset.sum_pair hab, incomingPairTotal p q hp hab']
        norm_num [scalarMode, minkowski]
      | inr b =>
        rw [hOut b, mul_zero, norm_zero]
        exact abs_nonneg _
    | inr a =>
      rw [hOut a, zero_mul, norm_zero]
      exact abs_nonneg _
  · intro A b
    exact (derivativeMultiplier_ordinary_unit_norm_le p q hp hq A b).trans (by norm_num)

end QG.Scalar.Scattering
