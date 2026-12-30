import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound

/-! Boost and mass scaling for the two-scalar to three-tensor ordinary block. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private at4_neg' gaugeTensor_neg_neg covariantScreen_sub' tree_remove_screen_gauges
  from QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
open private markedRho_rest_eq from QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound

private theorem basisModeScalar (k : Space3) (t : Component) :
    (basisMode k t).2 = if t = sc then 1 else 0 := by
  rcases t with ⟨a, b⟩ | ⟨⟩ <;> simp [sc, basisMode, scalarMode, spatialPolarization]

private theorem tensorLorentzDecompose (B : Lorentz) {k : Space3} (hk : k ≠ 0)
    {b : Component} (hb : b ≠ sc) :
    ∃ (w : Component → ℝ) (g : Index → ℂ), (∀ t, |w t| ≤ 972) ∧ w sc = 0 ∧
      (∑ t : Index, (at4 (nullVec (momentumMap B k)) t : ℂ) * g t) = 0 ∧
      lorentzMode B (basisMode k b) =
        (∑ t, w t • basisMode (momentumMap B k) t) +
          (gaugeTensor (nullVec (momentumMap B k)) g, 0) := by
  obtain ⟨w, g, hW, hG, he⟩ := lorentzMode_basisMode_decompose B hk b
  have hb' : b ≠ Sum.inr () := hb
  have hScalar : (0 : ℂ) = w sc := by
    simpa [lorentzMode, basisModeScalar, sc, hb', Prod.snd_sum, mul_ite] using congrArg Prod.snd he
  refine ⟨w, g, hW, Complex.ofReal_eq_zero.mp hScalar.symm, hG, ?_⟩
  simpa only [← Complex.coe_algebraMap, algebraMap_smul] using he

private theorem treeLorentzScalarTensor (c : Constants) (B : Lorentz)
    (pL : Shell 2) (qL : Shell 3) (i : Spins 2) (j : Spins 3)
    (hpL : ∀ a, pL a ≠ 0) (hqL : ∀ a, qL a ≠ 0) (hcon : total pL = total qL)
    (hi : ∀ a, i a = sc) (hj : ∀ a, j a ≠ sc) :
    let p := momentumMap B ∘ pL
    let q := momentumMap B ∘ qL
    (∀ X : Finset (PairIndex 2 3), 2 ≤ X.card → X.card + 2 ≤ 5 →
      squareMass (signedLegs p q) X ≠ 0) →
    ∃ w : Fin 3 → Component → ℝ, (∀ a t, |w a t| ≤ 972) ∧ (∀ a, w a sc = 0) ∧
      treeEntry c pL qL i j = ∑ j' : Spins 3,
        ((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c p q i j' := by
  intro p q hReg
  let kL := signedLegs pL qL
  let k := signedLegs p q
  let uL : PairIndex 2 3 → Mode :=
    Sum.elim (fun a => basisMode (pL a) (i a)) (fun a => basisMode (qL a) (j a))
  choose w g hw hwSc hg he using fun a : Fin 3 => tensorLorentzDecompose B (hqL a) (hj a)
  let v : PairIndex 2 3 → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun a => ∑ t, w a t • basisMode (q a) t)
  let G : PairIndex 2 3 → Index → ℂ := Sum.elim (fun _ => 0) (fun a => -g a)
  have hCov : (fun a => B.L (kL a)) = k := (ordinary_signedLegs_momentumMap B pL qL).symm
  have hG (a : PairIndex 2 3) : (∑ t : Index, (at4 (k a) t : ℂ) * G a t) = 0 := by
    cases a with
    | inl a => simp [G]
    | inr a =>
      change (∑ t : Index, (at4 (-nullVec (q a)) t : ℂ) * (-g a) t) = 0
      simpa only [q, Function.comp_apply, at4_neg', Complex.ofReal_neg, Pi.neg_apply, neg_mul_neg]
        using hg a
  have hMode (a : PairIndex 2 3) :
      lorentzMode B (uL a) = v a + (gaugeTensor (k a) (G a), 0) := by
    cases a with
    | inl a =>
      have hZero : gaugeTensor (k (.inl a)) 0 = 0 := by
        ext x y
        simp [gaugeTensor]
      change lorentzMode B (basisMode (pL a) (i a)) =
        basisMode (p a) (i a) + (gaugeTensor (k (.inl a)) 0, 0)
      rw [hZero, show ((0 : CTensor), (0 : ℂ)) = (0 : Mode) from rfl, add_zero, hi a]
      exact lorentzMode_basisMode_scalar B (pL a) ()
    | inr a =>
      change lorentzMode B (basisMode (qL a) (j a)) =
        (∑ t, w a t • basisMode (q a) t) + (gaugeTensor (-nullVec (q a)) (-g a), 0)
      rw [gaugeTensor_neg_neg]
      exact he a
  have hNull := signedLegs_null_on_pairTriple p q
  have hScreen (a : PairIndex 2 3) : CovariantScreen (k a) (v a).1 := by
    have hTransport : CovariantScreen (k a) (lorentzMode B (uL a)).1 := by
      rw [← hCov]
      exact lorentz_covariantScreen B _ (signed_basisMode_covariantScreen pL qL i j hpL hqL a)
    have hGauge := gaugeTensor_covariantScreen (k a) (hNull a) (G a) (hG a)
    have hSplit : (v a).1 = (lorentzMode B (uL a)).1 - gaugeTensor (k a) (G a) :=
      eq_sub_iff_add_eq.mpr (congrArg Prod.fst (hMode a)).symm
    rw [hSplit]
    exact covariantScreen_sub' hTransport hGauge
  have hTotal : ∑ a, k a = 0 := by
    rw [← hCov, ← map_sum B.L]
    simp only [kL, signedLegs_sum_eq, hcon, sub_self, map_zero]
  have hCard : Fintype.card (PairIndex 2 3) = 5 := by decide
  have hTree := tree_remove_screen_gauges (c := c) k (by rw [hCard]; decide)
    hNull hTotal (fun X h₂ hX => hReg X h₂ (hCard ▸ hX)) v G hScreen hG
  let scalarWeight (t : Component) : ℝ := if t = sc then 1 else 0
  have hModeSum : v = Sum.elim
      (fun a => ∑ t, scalarWeight t • basisMode (p a) t)
      (fun a => ∑ t, w a t • basisMode (q a) t) := by
    funext a
    cases a with
    | inl a =>
      change basisMode (p a) (i a) = ∑ t, scalarWeight t • basisMode (p a) t
      simp [scalarWeight, hi a]
    | inr a => rfl
  have hScalar (i' : Spins 2) : (∏ a, scalarWeight (i' a)) = if i' = i then 1 else 0 := by
    by_cases hEq : i' = i
    · simp [hEq, scalarWeight, hi]
    · have hSlot : ∃ a, i' a ≠ sc := by
        by_contra! hall
        exact hEq (funext fun a => (hall a).trans (hi a).symm)
      obtain ⟨a, ha⟩ := hSlot
      rw [ite_eq_right hEq]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)
  refine ⟨w, hw, hwSc, ?_⟩
  calc
    treeEntry c pL qL i j = tree c k (fun a => lorentzMode B (uL a)) := by
      rw [← hCov]
      exact (tree_lorentz B c kL uL).symm
    _ = tree c k (fun a => v a + (gaugeTensor (k a) (G a), 0)) := by rw [funext hMode]
    _ = tree c k v := hTree
    _ = ∑ i' : Spins 2, ∑ j' : Spins 3,
        ((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c p q i' j' *
          ((∏ a, scalarWeight (i' a) : ℝ) : ℂ) := by
      rw [hModeSum]
      exact tree_spin_expansion c p q (fun _ => scalarWeight) w
    _ = _ := by
      have hSum (i' : Spins 2) : (∑ j' : Spins 3,
          ((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c p q i' j' *
            ((∏ a, scalarWeight (i' a) : ℝ) : ℂ)) =
          if i' = i then ∑ j' : Spins 3,
            ((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c p q i j' else 0 := by
        by_cases hEq : i' = i <;> simp [hScalar, hEq]
      simp_rw [hSum]
      simp

/-- The uniform rest-frame bound for the specified spin channel supplies a
boost-independent bound on the conserving laboratory ordinary block, with
the invariant mass squared and the same lower marked-fraction margin. -/
theorem fastFive_boost_bound (c : Constants) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Shell 2) (q : Shell 3), total p = (1, 0) →
      total q = (1, 0) → (∀ a, δ ≤ ‖q a‖) →
      (∀ B : Finset (PairIndex 2 3), B.card = 2 → squareMass (signedLegs p q) B ≠ 0) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, i a = sc) → (∀ a, j a ≠ sc) →
      ‖treeEntry c p q i j‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (p : Shell 2) (q : Shell 3),
      total p = total q → (∀ a, δ ≤ markedRho p q a) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, i a = sc) → (∀ a, j a ≠ sc) →
      ‖ordinaryBlock A c p q i j‖ ≤ K * invariantMass (total p)^2 := by
  obtain ⟨C, hC, hTree⟩ := h
  let K₀ := (Fintype.card (Spins 3) : ℝ) * (972 : ℝ)^3 * C
  let K := max 1 K₀
  have hK : 0 ≤ K := hδ.le.trans (hd.trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans
    (le_max_left _ _)))
  refine ⟨K, hK, ?_⟩
  intro A p q hcon hMargin i j hi hj
  by_cases hW : ordinaryWindow A c p q = 0
  · simp only [ordinaryBlock, hW, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
    exact mul_nonneg hK (sq_nonneg _)
  let m := invariantMass (total p)
  have hm : 0 < m := ordinaryWindow_mass_pos A c (by decide) (by decide) p q hW
  have hFuture := ordinary_total_future_of_mass_pos p hm
  let B := inverseBoost (pairBoost (total p) hFuture)
  let pR := momentumMap B ∘ p
  let qR := momentumMap B ∘ q
  have hpR : total pR = (m, 0) :=
    (ordinary_total_momentumMap B p).trans (rest_totalMomentum _ hFuture)
  have hqR : total qR = (m, 0) := by
    rw [show total qR = B.L (total q) from ordinary_total_momentumMap B q, ← hcon]
    exact (ordinary_total_momentumMap B p).symm.trans hpR
  have hWR : ordinaryWindow A c pR qR ≠ 0 := by
    simpa only [pR, qR, ordinaryWindow_momentumMap] using hW
  have hReg (X : Finset (PairIndex 2 3)) (h₂ : 2 ≤ X.card) (hX : X.card + 2 ≤ 5) :
      squareMass (signedLegs pR qR) X ≠ 0 :=
    ordinaryWindow_internal_ne_zero A c pR qR hWR X h₂ hX
  let p₀ := m⁻¹ • pR
  let q₀ := m⁻¹ • qR
  have hUnit {n : ℕ} (f : Shell n) (hf : total f = (m, 0)) : total (m⁻¹ • f) = (1, 0) := by
    rw [total_smul _ (inv_nonneg.mpr hm.le), hf, Prod.smul_mk, smul_zero,
      smul_eq_mul, inv_mul_cancel₀ hm.ne']
  have hMargin₀ (a : Fin 3) : δ ≤ ‖q₀ a‖ := by
    have hRho : markedRho pR qR a = markedRho p q a := markedRho_rest_eq p q a hFuture
    have hNorm : markedRho pR qR a = ‖q₀ a‖ := by
      rw [markedRho, hpR, invariantMass_rest m hm.le]
      simp only [minkowski, nullVec, inner_zero_left, add_zero, neg_mul,
        neg_neg, q₀, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
      field_simp [hm.ne']
    rw [← hNorm, hRho]
    exact hMargin a
  have hReg₀ (X : Finset (PairIndex 2 3)) (hX : X.card = 2) :
      squareMass (signedLegs p₀ q₀) X ≠ 0 := by
    dsimp only [p₀, q₀]
    rw [signedLegs_smul _ (inv_nonneg.mpr hm.le), squareMass_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hm.ne')) (hReg X hX.ge (by omega))
  have hRest (j' : Spins 3) (hj' : ∀ a, j' a ≠ sc) :
      ‖treeEntry c pR qR i j'‖ ≤ C * m^2 := by
    have hpScale : m • p₀ = pR := by simp only [p₀, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
    have hqScale : m • q₀ = qR := by simp only [q₀, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
    rw [← hpScale, ← hqScale, treeEntry_dilate c m hm, norm_smul, Real.norm_of_nonneg (sq_nonneg m)]
    exact (mul_le_mul_of_nonneg_left
      (hTree p₀ q₀ (hUnit pR hpR) (hUnit qR hqR) hMargin₀ hReg₀ i j' hi hj') (sq_nonneg m)).trans_eq
      (mul_comm _ _)
  obtain ⟨hpn, hqn⟩ := ordinaryWindow_legs_ne_zero A c (by decide) (by decide) p q hW
  obtain ⟨w, hw, hwSc, hExpand⟩ := treeLorentzScalarTensor c B p q i j hpn hqn hcon hi hj hReg
  have hTerm (j' : Spins 3) :
      ‖((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c pR qR i j'‖ ≤ (972 : ℝ)^3 * (C * m^2) := by
    by_cases hj' : ∀ a, j' a ≠ sc
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      have hProd : (∏ a, |w a (j' a)|) ≤ (972 : ℝ)^3 := by
        calc
          _ ≤ ∏ _ : Fin 3, (972 : ℝ) := Finset.prod_le_prod₀
            (fun _ _ => abs_nonneg _) (fun a _ => hw a (j' a))
          _ = _ := by simp
      exact mul_le_mul hProd (hRest j' hj') (norm_nonneg _) (by positivity)
    · push Not at hj'
      obtain ⟨a, ha⟩ := hj'
      have hZero : (∏ b, w b (j' b)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, hwSc])
      rw [hZero, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  have hLab : ‖treeEntry c p q i j‖ ≤ K * m^2 := by
    rw [hExpand]
    calc
      _ ≤ ∑ j' : Spins 3, ‖((∏ a, w a (j' a) : ℝ) : ℂ) * treeEntry c pR qR i j'‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Spins 3, (972 : ℝ)^3 * (C * m^2) := Finset.sum_le_sum fun j' _ => hTerm j'
      _ = K₀ * m^2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K₀]; ring
      _ ≤ K * m^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg m)
  rw [ordinaryBlock, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hDen : 1 ≤ Real.sqrt ((Nat.factorial 3 : ℝ) * Nat.factorial 2) :=
    Real.one_le_sqrt.mpr (by norm_num)
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (abs_ordinaryWindow_le_one A c p q))
    (Real.sqrt_nonneg _)).trans ((div_le_self (norm_nonneg _) hDen).trans hLab)

end QG.Scalar.Scattering
