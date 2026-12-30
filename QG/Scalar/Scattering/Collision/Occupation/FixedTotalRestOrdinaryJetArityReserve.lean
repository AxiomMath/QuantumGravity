import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLiftLogJetBound
import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityMassBudget
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeBand

/-! A degree-summable reserve for every physical arity at a fixed
logarithmic derivative order. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel
open private normalizedOrdinaryEnvelope_mono from QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeBand

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

/-- A single antitone family of mass ceilings supplies the summable
arity price through a prescribed derivative order at each degree. -/
theorem exists_fixedTotalRestOrdinary_arityJet_reserve_through (A : CollisionData)
    (orders : ℕ → ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (x : ℝ) (order : ℕ),
          let d := 2+a+(2+b)
          order ≤ orders d → ‖fixedTotalRestOrdinaryLiftLogJet A' c S a b n order u v x‖ ≤
            ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) 0 S d /
              ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
  choose C hC hEnv using fun (a b order : ℕ) =>
    exists_norm_energyNormalizedOrdinaryDerivative_bound A (2+a) (2+b) order (by omega) (by omega)
  let K (a b : ℕ) := ∑ j ∈ Finset.range (orders (2+a+(2+b))+1), C a b j
  have hK (a b : ℕ) : 0 ≤ K a b := Finset.sum_nonneg (fun j _ => hC a b j)
  let cap' (d : ℕ) := min (Real.exp 2 * cap d) 1
  have hcap' (d : ℕ) : 0 < cap' d := lt_min (mul_pos (Real.exp_pos _) (hcap d)) zero_lt_one
  obtain ⟨Q,hQa,hQp,hQc,hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap' hcap'
  let R (d : ℕ) := Real.exp (-2) * Q d
  have hCancel : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hRc (d : ℕ) : R d ≤ cap d := by
    dsimp only [R]
    calc
      _ ≤ Real.exp (-2) * (Real.exp 2 * cap d) :=
        mul_le_mul_of_nonneg_left ((hQc d).trans (min_le_left _ _)) (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc,hCancel,one_mul]
  have hRsmall (d : ℕ) : R d ≤ Real.exp (-2) :=
    mul_le_of_le_one_right (Real.exp_nonneg _) ((hQc d).trans (min_le_right _ _))
  refine ⟨R,fun i j h => mul_le_mul_of_nonneg_left (hQa h) (Real.exp_nonneg _),
    fun d => mul_pos (Real.exp_pos _) (hQp d),hRc,?_⟩
  intro A' hχ hA' c S a b n u v x order d hOrder
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · let E := Real.exp (logMassOfLogCollision c x)
    have hE : 0 ≤ E := Real.exp_nonneg _
    obtain ⟨B,hB,hPrice,hArity⟩ := hBudget a b hd.1 c E hE
    have hCut : A'.R d ≤ Real.exp (-2) := (hA' d).trans (hRsmall d)
    have hPoint (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b))
        (hEq : total p = total q) (hPE : (total p).1 ≤ E) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        ‖energyNormalizedOrdinaryDerivative A' c d order t p q i j‖ *
          invariantMass (total p)^(a+b) ≤ B := by
      obtain ⟨hNorm,hR'⟩ := hEnv a b order A' hχ c p q i j hEq hCut t ht
      have hCK : C a b order ≤ K a b := Finset.single_le_sum
        (fun j _ => hC a b j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hOrder))
      have hNorm' := hNorm.trans (normalizedOrdinaryEnvelope_mono hCK c d (invariantMass (total p)))
      by_cases hZero : energyNormalizedOrdinaryDerivative A' c d order t p q i j = 0
      · simpa only [hZero,norm_zero,zero_mul] using hB
      obtain ⟨hm,hmR⟩ := hR' hZero
      have hmE := (mass_le_lab_energy _ (ordinary_total_future_of_mass_pos p hm)).trans hPE
      have hmul : Real.exp 2 * A'.R d ≤ Q d := by
        refine (mul_le_mul_of_nonneg_left (hA' d) (Real.exp_nonneg _)).trans_eq ?_
        dsimp only [R]
        rw [← mul_assoc,mul_comm (Real.exp (2 : ℝ)) (Real.exp (-2)),hCancel,one_mul]
      exact (mul_le_mul_of_nonneg_right hNorm' (pow_nonneg hm.le _)).trans
        (hPrice _ hm hmE (hmR.trans_le hmul))
    refine (norm_fixedTotalRestOrdinaryLiftLogJet_le A' c S a b n order u v x hd.1 hB hCut hPoint).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hArity.trans_eq ?_)
      (norm_nonneg _)) (norm_nonneg _)
    simp only [ordinaryArityBudget,ordinaryDegreeBudget,ite_eq_left hd,zero_mul,Real.exp_zero,mul_one]
    ring
  · have hd' : ¬ (5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S) := hd
    have hZero (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
        (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) :
        (∫ z, fixedTotalOrdinaryWickLogJet A' c S a b n order i j k l r (u (a+n)) (v (b+n)) x z
          ∂fixedTotalSpectatorMeasure a b n (1,0)) = 0 := by
      simp only [fixedTotalOrdinaryWickLogJet,iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision,
        ite_eq_right hd',mul_zero,zero_mul,integral_zero]
    simp only [fixedTotalRestOrdinaryLiftLogJet,hZero,Finset.sum_const_zero,mul_zero,norm_zero,
      ordinaryDegreeBudget,ite_eq_right hd,zero_div,zero_mul,le_refl]

/-- For one fixed logarithmic derivative order the summable arity
price holds at every degree, uniformly in the spectator count. -/
theorem exists_fixedTotalRestOrdinary_arityJet_reserve (A : CollisionData) (order : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (x : ℝ),
          let d := 2+a+(2+b)
          ‖fixedTotalRestOrdinaryLiftLogJet A' c S a b n order u v x‖ ≤
            ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) 0 S d /
              ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
  obtain ⟨R, hAnti, hPos, hCap, hJet⟩ :=
    exists_fixedTotalRestOrdinary_arityJet_reserve_through A (fun _ => order) cap hcap
  exact ⟨R, hAnti, hPos, hCap, fun A' hχ hA' c S a b n u v x =>
    hJet A' hχ hA' c S a b n u v x order le_rfl⟩

end QG.Scalar.Scattering
