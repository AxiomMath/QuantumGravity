import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetArityReserve
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeBound

/-! One ordinary rest realization for every fixed logarithmic order. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private theorem fixedTotalRestOrdinaryLiftLogJet_eq_zero
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n order : ℕ)
    (u v : RestSum) (x : ℝ) (hd : ¬ (5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S)) :
    fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v x = 0 := by
  simp only [fixedTotalRestOrdinaryLiftLogJet,fixedTotalOrdinaryWickLogJet,
    iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision,ite_eq_right hd,mul_zero,zero_mul,
    integral_zero,Finset.sum_const_zero]

/-- A fixed arity admits all successive jet identities on the same
small-cutoff realization. The original Wick measure and all spin slots
are held fixed throughout the logarithmic differentiation. -/
theorem hasDerivAt_fixedTotalRestOrdinaryLiftLogJet
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n order : ℕ)
    (u v : RestSum) (x : ℝ) (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2)) :
    HasDerivAt (fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v)
      (fixedTotalRestOrdinaryLiftLogJet A c S a b n (order+1) u v x) x := by
  by_cases hd : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S
  · obtain ⟨C₀,hC₀,hOrd₀⟩ := exists_ordinaryDerivative_compensated_bound A a b order hd.1
    obtain ⟨C₁,hC₁,hOrd₁⟩ := exists_ordinaryDerivative_compensated_bound A a b (order+1) hd.1
    let anchor := logMassOfLogCollision c x
    let D := Real.exp anchor
    let d := 2+a+(2+b)
    let θ := (d : ℝ)/2-9/4
    let B := max C₀ C₁ * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ
    have hD : 0 ≤ D := Real.exp_nonneg _
    have hB : 0 ≤ B := mul_nonneg
      (mul_nonneg (hC₀.trans (le_max_left _ _)) (Real.rpow_nonneg (vertex_pos c).le _))
      (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
    unfold fixedTotalRestOrdinaryLiftLogJet
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun l _ => ?_)
    apply hasDerivAt_integral_fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r
      (u (a+n)) (v (b+n)) anchor hB hR
    · intro j₀ hj₀ p q hcon hE t ht
      have hPrice {C : ℝ} (hC : C ≤ max C₀ C₁) :
          C * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ ≤ B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (vertex_pos c).le _))
          (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hj₀ :
        j₀ = order ∨ j₀ = order+1) with rfl | rfl
      · exact (hOrd₀ A rfl hR c hD p q i j hcon hE t ht).trans (hPrice (le_max_left _ _))
      · exact (hOrd₁ A rfl hR c hD p q i j hcon hE t ht).trans (hPrice (le_max_right _ _))
    · change anchor-anchor ∈ Ioo (-1 : ℝ) 1
      rw [sub_self]
      exact ⟨by norm_num, by norm_num⟩
  · have hZero j (y : ℝ) :=
      fixedTotalRestOrdinaryLiftLogJet_eq_zero A c S a b n j u v y hd
    rw [show fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v = fun _ => 0 from
      funext (hZero order), hZero (order+1) x]
    exact hasDerivAt_const x (0 : ℂ)

private theorem exists_fixedTotalRestOrdinary_arityJet_constant
    (A : CollisionData) (a b order : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → A'.R (2+a+(2+b)) ≤ Real.exp (-2) →
      ∀ (c : Constants) (S : Set ℕ) (n : ℕ) (u v : RestSum) (x : ℝ),
        let d := 2+a+(2+b)
        ‖fixedTotalRestOrdinaryLiftLogJet A' c S a b n order u v x‖ ≤
          C * (ordinaryDegreeBudget (c.vertex*Real.exp (logMassOfLogCollision c x)) 0 S d /
            ((d : ℝ)+1)) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
  let d := 2+a+(2+b)
  by_cases hd : 5 ≤ d
  · obtain ⟨L,hL,hPoint⟩ := exists_ordinaryDerivative_compensated_bound A a b order hd
    let G := ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
      (Real.sqrt ((occupationRestMeasure a univ).toReal) *
        Real.sqrt ((occupationRestMeasure b univ).toReal))
    let C := G * L * ((d : ℝ)+1) / Real.exp (-(d : ℝ)^3)
    have hC : 0 ≤ C := by dsimp only [C,G]; positivity
    refine ⟨C,hC,?_⟩
    intro A' hχ hR c S n u v x
    by_cases hdS : 5 ≤ d ∧ d ∈ S
    · let E := Real.exp (logMassOfLogCollision c x)
      let U := c.vertex*E
      let B := L * c.vertex^((d : ℝ)/2) * U^((d : ℝ)/2-9/4)
      have hE := Real.exp_pos (logMassOfLogCollision c x)
      have hU : 0 < U := mul_pos (vertex_pos c) hE
      have hB : 0 ≤ B := mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (vertex_pos c).le _))
        (Real.rpow_nonneg hU.le _)
      refine (norm_fixedTotalRestOrdinaryLiftLogJet_le A' c S a b n order u v x hd hB hR
        (fun p q i j hp hPE => hPoint A' hχ hR c hE.le p q i j hp hPE)).trans_eq ?_
      have hroot : Real.sqrt (E^d) = E^((d : ℝ)/2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hE.le]
        congr 1
        ring
      have hB' : B * Real.sqrt (E^d) = L * U^((d : ℝ)-2-1/4) := by
        rw [hroot,show (d : ℝ)-2-1/4 = (d : ℝ)/2 + ((d : ℝ)/2-9/4) by ring,
          Real.rpow_add hU,show U^((d : ℝ)/2) = c.vertex^((d : ℝ)/2) * E^((d : ℝ)/2) by
            exact Real.mul_rpow (vertex_pos c).le hE.le]
        dsimp only [B]
        ring
      change _ = C * (ordinaryDegreeBudget U 0 S d / ((d : ℝ)+1)) * ‖u (a+n)‖ * ‖v (b+n)‖
      simp only [ordinaryDegreeBudget,ite_eq_left hdS,zero_mul,Real.exp_zero,mul_one]
      calc
        _ = G * (B * Real.sqrt (E^d)) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
          dsimp only [G]
          ring
        _ = _ := by
          rw [hB']
          dsimp only [C]
          field_simp
    · have hdS' : ¬ (5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S) := hdS
      simp only [fixedTotalRestOrdinaryLiftLogJet_eq_zero A' c S a b n order u v x hdS',
        ordinaryDegreeBudget,ite_eq_right hdS',norm_zero,zero_div,mul_zero,zero_mul,le_refl]
  · refine ⟨0,le_rfl,?_⟩
    intro A' _ _ c S n u v x
    have hdS : ¬ (5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S) := fun h => hd h.1
    simp only [fixedTotalRestOrdinaryLiftLogJet_eq_zero A' c S a b n order u v x hdS,norm_zero,
      zero_mul,le_refl]

/-- One family of ordinary mass ceilings works for every logarithmic
order. Degrees at least the order keep the prescribed summable arity
price. A finite constant for the other degrees is uniform in the
occupation count, rest mass and physical constants. -/
theorem exists_fixedTotalRestOrdinary_arityJet_reserve_allOrders (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧
      (∀ d, R d ≤ cap d ∧ R d ≤ Real.exp (-2)) ∧
      ∀ order : ℕ, ∃ C : ℝ, 1 ≤ C ∧
        ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (x : ℝ),
          let d := 2+a+(2+b)
          ‖fixedTotalRestOrdinaryLiftLogJet A' c S a b n order u v x‖ ≤
            (if order ≤ d then 1 else C) *
              (ordinaryDegreeBudget (c.vertex*Real.exp (logMassOfLogCollision c x)) 0 S d /
                ((d : ℝ)+1)) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
  obtain ⟨R,hAnti,hPos,hCap,hJet⟩ := exists_fixedTotalRestOrdinary_arityJet_reserve_through A id
    (fun d => min (cap d) (Real.exp (-2))) (fun d => lt_min (hcap d) (Real.exp_pos _))
  refine ⟨R,hAnti,hPos,fun d => le_min_iff.mp (hCap d),?_⟩
  intro order
  choose L hL hArity using fun a b => exists_fixedTotalRestOrdinary_arityJet_constant A a b order
  let C := 1 + ∑ a ∈ Finset.range order, ∑ b ∈ Finset.range order, L a b
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hL a b)
  refine ⟨C,hC,?_⟩
  intro A' hχ hR c S a b n u v x d
  by_cases hd : order ≤ d
  · simpa only [ite_eq_left hd,one_mul] using hJet A' hχ hR c S a b n u v x order hd
  · have hab (v : ℕ) (hv : v ≤ d) : v ∈ Finset.range order :=
      Finset.mem_range.mpr (lt_of_le_of_lt hv (Nat.lt_of_not_ge hd))
    have ha : a ∈ Finset.range order := hab a (by dsimp only [d]; omega)
    have hb : b ∈ Finset.range order := hab b (by dsimp only [d]; omega)
    have habC : L a b ≤ C := ((Finset.single_le_sum (fun b _ => hL a b) hb).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hL a b) ha)).trans
      (le_add_of_nonneg_left zero_le_one)
    rw [ite_eq_right hd]
    refine (hArity a b A' hχ ((hR d).trans ((hCap d).trans (min_le_right _ _))) c S n u v x).trans ?_
    have hBudget : 0 ≤ ordinaryDegreeBudget (c.vertex*Real.exp (logMassOfLogCollision c x)) 0 S d :=
      ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)) 0 S d
    gcongr

end QG.Scalar.Scattering
