import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetAllOrders
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

/-! A same-weight estimate for the exact ordinary rest cutoff jets. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel

open private sum_weighted_arity_majorant ordinaryDegreeBudget_weight
  norm_fixedTotalWeightCut_coord_le norm_fixedTotalWeightDecode_coord
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

/-- Literal finite-occupation sum of the differentiated ordinary Wick
arities, on the original common rest Hilbert sum. -/
def fixedTotalRestOrdinaryFiniteLogJet (A : CollisionData) (c : Constants)
    (S : Set ℕ) (N order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
    fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v x

/-- The logarithmic derivative of the literal finite cutoff jet
uses the very same count cutoff on the common unit-rest fibre. -/
theorem hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet
    (A : CollisionData) (c : Constants) (S : Set ℕ) (N order : ℕ)
    (u v : RestSum) (x : ℝ) (hR : ∀ d, A.R d ≤ Real.exp (-2)) :
    HasDerivAt (fixedTotalRestOrdinaryFiniteLogJet A c S N order u v)
      (fixedTotalRestOrdinaryFiniteLogJet A c S N (order+1) u v x) x := by
  unfold fixedTotalRestOrdinaryFiniteLogJet
  exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    hasDerivAt_fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v x (hR _)

private theorem norm_fixedTotalRestOrdinaryFiniteLogJet_weighted_le
    (A : CollisionData) (order : ℕ) (c : Constants) (S : Set ℕ) (x β : ℝ) (hβ : 0 ≤ β)
    (N M : ℕ) (u v : RestSum) (G : ℕ → ℝ) (hG : ∀ d, 0 ≤ G d) :
    let U := c.vertex * Real.exp (logMassOfLogCollision c x)
    Summable (fun d => G d * ordinaryDegreeBudget U β S d) →
    (∀ a b n : ℕ, ∀ y z : RestSum, let d := 2+a+(2+b)
      ‖fixedTotalRestOrdinaryLiftLogJet A c S a b n order y z x‖ ≤
        (G d * ordinaryDegreeBudget U 0 S d) / ((d : ℝ)+1) * ‖y (a+n)‖ * ‖z (b+n)‖) →
    ‖fixedTotalRestOrdinaryFiniteLogJet A c S N order
        (fixedTotalWeightDecode β hβ u) (fixedTotalWeightCut β hβ M v) x‖ ≤
      (∑' d, G d * ordinaryDegreeBudget U β S d) * ‖u‖ * ‖v‖ := by
  intro U hSummable hArity
  let F (d : ℕ) := G d * ordinaryDegreeBudget U β S d
  let F₀ (d : ℕ) := G d * ordinaryDegreeBudget U 0 S d
  have hU : 0 ≤ U := mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)
  have hRow (a b n : ℕ) :
      ‖fixedTotalRestOrdinaryLiftLogJet A c S a b n order
          (fixedTotalWeightDecode β hβ u) (fixedTotalWeightCut β hβ M v) x‖ ≤
        F (2+a+(2+b)) / ((2+a+(2+b) : ℕ)+1 : ℝ) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
    let d := 2+a+(2+b)
    have hr := hArity a b n (fixedTotalWeightDecode β hβ u) (fixedTotalWeightCut β hβ M v)
    change _ ≤ F₀ d / ((d : ℝ)+1) * ‖fixedTotalWeightDecode β hβ u (a+n)‖ *
      ‖fixedTotalWeightCut β hβ M v (b+n)‖ at hr
    have h₀ : 0 ≤ F₀ d / ((d : ℝ)+1) :=
      div_nonneg (mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg hU 0 S d)) (by positivity)
    have hexp : -β * ((a+n : ℕ) : ℝ) + β * ((b+n : ℕ) : ℝ) ≤ β * d := by
      dsimp only [d]
      push_cast
      nlinarith only [mul_nonneg hβ (Nat.cast_nonneg a), mul_nonneg hβ (show (0 : ℝ) ≤ 4 by norm_num)]
    refine hr.trans ?_
    rw [norm_fixedTotalWeightDecode_coord]
    calc
      _ ≤ F₀ d / ((d : ℝ)+1) * (Real.exp (-β*(a+n : ℕ)) * ‖u (a+n)‖) *
          (Real.exp (β*(b+n : ℕ)) * ‖v (b+n)‖) :=
        mul_le_mul_of_nonneg_left (norm_fixedTotalWeightCut_coord_le β hβ M _ v)
          (mul_nonneg h₀ (by positivity))
      _ = F₀ d * Real.exp (-β * ((a+n : ℕ) : ℝ) + β * ((b+n : ℕ) : ℝ)) /
          ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by rw [Real.exp_add]; ring
      _ ≤ F₀ d * Real.exp (β*d) / ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_monotone hexp)
          (mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg hU 0 S _))
      _ = _ := by rw [show F₀ d * Real.exp (β*d) = F d by
        dsimp only [F₀,F]
        rw [mul_assoc,ordinaryDegreeBudget_weight]]
  unfold fixedTotalRestOrdinaryFiniteLogJet
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => hRow a b n)))).trans ?_
  exact sum_weighted_arity_majorant N u v F
    (fun d => mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg hU β S d)) hSummable

/-- For one fixed order, the same-weight bilinear bound uses the
prescribed degree prices at every degree. Both cutoffs are uniform. -/
theorem exists_fixedTotalRestOrdinary_weightedFiniteLogJet_bound (A : CollisionData) (order : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (S : Set ℕ) (x β : ℝ) (hβ : 0 ≤ β) (N M : ℕ) (u v : RestSum),
          ‖fixedTotalRestOrdinaryFiniteLogJet A' c S N order
              (fixedTotalWeightDecode β hβ u) (fixedTotalWeightCut β hβ M v) x‖ ≤
            (∑' d, ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) β S d)
              * ‖u‖ * ‖v‖ := by
  obtain ⟨R,ha,hp,hc,hArity⟩ := exists_fixedTotalRestOrdinary_arityJet_reserve A order cap hcap
  refine ⟨R,ha,hp,hc,?_⟩
  intro A' hχ hA' c S x β hβ N M u v
  have hU : 0 ≤ c.vertex * Real.exp (logMassOfLogCollision c x) :=
    mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)
  have h := norm_fixedTotalRestOrdinaryFiniteLogJet_weighted_le A' order c S x β hβ N M u v
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at h
  exact h (summable_ordinaryDegreeBudget hU β S)
    (fun a b n y z => hArity A' hχ hA' c S a b n y z x)

/-- The same physical ceiling sequence supports the weighted cutoff
jets at every order. Each order changes only finitely many terms of
the summable degree price. -/
theorem exists_fixedTotalRestOrdinary_weightedFiniteLogJet_allOrders (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧
      (∀ d, R d ≤ cap d ∧ R d ≤ Real.exp (-2)) ∧
      ∀ order : ℕ, ∃ C : ℝ, 1 ≤ C ∧
        ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (S : Set ℕ) (x β : ℝ) (hβ : 0 ≤ β) (N M : ℕ) (u v : RestSum),
          ‖fixedTotalRestOrdinaryFiniteLogJet A' c S N order
              (fixedTotalWeightDecode β hβ u) (fixedTotalWeightCut β hβ M v) x‖ ≤
            (∑' d, (if order ≤ d then 1 else C) *
              ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) β S d)
              * ‖u‖ * ‖v‖ := by
  obtain ⟨R,ha,hp,hc,hJet⟩ := exists_fixedTotalRestOrdinary_arityJet_reserve_allOrders A cap hcap
  refine ⟨R,ha,hp,hc,?_⟩
  intro order
  obtain ⟨C,hC,hArity⟩ := hJet order
  refine ⟨C,hC,?_⟩
  intro A' hχ hA' c S x β hβ N M u v
  let U := c.vertex * Real.exp (logMassOfLogCollision c x)
  let G (d : ℕ) : ℝ := if order ≤ d then 1 else C
  have hU : 0 ≤ U := mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)
  have hG (d : ℕ) : 0 ≤ G d := by unfold G; split <;> linarith
  have hGC (d : ℕ) : G d ≤ C := by unfold G; split <;> linarith
  have hsum : Summable (fun d => G d * ordinaryDegreeBudget U β S d) :=
    ((summable_ordinaryDegreeBudget hU β S).mul_left C).of_nonneg_of_le
      (fun d => mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg hU β S d))
      (fun d => mul_le_mul_of_nonneg_right (hGC d) (ordinaryDegreeBudget_nonneg hU β S d))
  refine norm_fixedTotalRestOrdinaryFiniteLogJet_weighted_le A' order c S x β hβ N M u v
    G hG hsum (fun a b n y z => ?_)
  simpa only [G, mul_div_assoc] using hArity A' hχ hA' c S a b n y z x

end QG.Scalar.Scattering
