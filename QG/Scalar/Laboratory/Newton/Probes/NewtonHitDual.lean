import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLow

/-! Low-output bounds for the transported high projection and its commutator. -/

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A transported high-count projection and its commutator with the
compressed row have rapidly decaying output through any fixed count.
The input high projection can also be a self-adjoint contraction. -/
theorem newton_hit_dual {c : Constants} (D : Bool → NewtonLocalGroup c) (q k : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ (i j : Bool) {t s : ℝ},
      |t| ≤ c.hbar⁻¹ → |s| ≤ c.hbar⁻¹ →
      let A : Spectrum completedHilbert := (base c).F.number
      ∀ (F : Op completedHilbert), IsSelfAdjoint F → ‖F‖ ≤ 1 → F * A.P (Iic B) = 0 →
      ∀ N : ℕ, k+1 ≤ N → N ≤ ⌊B^5⌋₊ →
        let V := ((D i).flow t).trans ((D j).flow s)
        let P := unitaryOp V * F * unitaryOp V.symm
        let Q := A.P (Iic (N : ℝ))
        let R := A.P (Iic (k : ℝ))
        let K := Q * (D j).row N * Q
        ∀ v : completedHilbert.E,
          ‖R (P v)‖ ≤ (B^q)⁻¹ * ‖v‖ ∧ ‖R ((K*P-P*K) v)‖ ≤ (B^q)⁻¹ * ‖v‖ := by
  filter_upwards [newton_hit_low D (q+6) (k+1), eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4 * max (D false).C (D true).C)] with B tail hB hLarge
  intro i j t s ht hs A F hF hFNorm hFCut N hN hCap V P Q R K v
  let δ := (B^(q+6))⁻¹
  let M := (D j).C * ((N:ℝ)+1)
  have hB₀ := zero_lt_one.trans_le hB
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hM : 0 ≤ M := mul_nonneg (D j).nonneg (by positivity)
  have hC : 4 * (D j).C ≤ B := by
    cases j
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hLarge
    · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hLarge
  have hNReal : (N : ℝ)+1 ≤ 2*B^5 := by
    have h := (Nat.cast_le.mpr hCap : (N:ℝ) ≤ (⌊B^5⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hOne : 1 ≤ B^5 := one_le_pow₀ hB
    linarith only [h, hOne]
  have hRowBudget : 2*M ≤ B^6 := calc
    _ ≤ (4 * (D j).C) * B^5 := by
      have h := mul_le_mul_of_nonneg_left hNReal (D j).nonneg
      dsimp only [M]
      linarith only [h]
    _ ≤ B * B^5 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring
  have hRate : δ * B^6 = (B^q)⁻¹ := by
    dsimp only [δ]
    rw [pow_add]
    field_simp
  have hRateBase : δ ≤ (B^q)⁻¹ := calc
    _ ≤ δ * B^6 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hδ
    _ = _ := hRate
  have hRateRow : δ*M + δ*M ≤ (B^q)⁻¹ := calc
    _ = δ*(2*M) := by ring
    _ ≤ δ*B^6 := mul_le_mul_of_nonneg_left hRowBudget hδ
    _ = _ := hRate
  have hInv (k : Bool) (r : ℝ) (u : completedHilbert.E) :
      ((D k).flow r).symm u = (D k).flow (-r) u := by
    apply ((D k).flow r).injective
    rw [LinearIsometryEquiv.apply_symm_apply, stone_add (D k).stone, add_neg_cancel,
      stone_zero (D k).stone]
  have hPBound (u : completedHilbert.E) (hu : finiteCount (base c) (k+1) u) :
      ‖P u‖ ≤ δ * ‖u‖ := by
    have hRev : V.symm u = (D i).flow (-t) ((D j).flow (-s) u) := by
      change ((D i).flow t).symm (((D j).flow s).symm u) = _
      rw [hInv, hInv]
    have hTail : ‖V.symm u - A.P (Iic B) (V.symm u)‖ ≤ δ * ‖u‖ := by
      rw [hRev]
      exact tail j i (by simpa only [abs_neg] using hs) (by simpa only [abs_neg] using ht) u hu
    have hZero : F (A.P (Iic B) (V.symm u)) = 0 := DFunLike.congr_fun hFCut _
    change ‖V (F (V.symm u))‖ ≤ _
    rw [V.norm_map, ← sub_zero (F (V.symm u)), ← hZero, ← map_sub]
    exact ((F.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hFNorm)).trans hTail
  have hAdj (S T : Op completedHilbert) : (S*T).adjoint = T.adjoint * S.adjoint :=
    ContinuousLinearMap.adjoint_comp S T
  have hUnitaryAdj (U : Unitary completedHilbert completedHilbert) :
      (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  have hPAdj : P.adjoint = P := by
    simp only [P, hAdj, hUnitaryAdj, hF.adjoint_eq, LinearIsometryEquiv.symm_symm, mul_assoc]
  have hQAdj : Q.adjoint = Q := (A.symm _ measurableSet_Iic).adjoint_eq
  have hRAdj : R.adjoint = R := (A.symm _ measurableSet_Iic).adjoint_eq
  have hCount (k : ℕ) (u : completedHilbert.E) :
      finiteCount (base c) k (A.P (Iic (k : ℝ)) u) := by
    have h := A.inter (Iic (k : ℝ)) (Iic (k : ℝ)) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact (DFunLike.congr_fun h u).symm
  have hRCount (u : completedHilbert.E) : finiteCount (base c) k (R u) := hCount k u
  have hKAdj : K.adjoint = K := by
    apply LinearMap.IsSymmetric.clm_adjoint_eq
    intro x y
    change ⟪Q ((D j).row N (Q x)), y⟫_ℂ = ⟪x, Q ((D j).row N (Q y))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right Q ((D j).row N (Q x)) y,
      ← ContinuousLinearMap.adjoint_inner_left Q ((D j).row N (Q y)) x, hQAdj]
    exact symmetricPair (realSymmetric (D j).generator measurable_id)
      ((D j).step N (Q x) (hCount N x)).1 ((D j).step N (Q y) (hCount N y)).1
  have hKCount (u : completedHilbert.E) : finiteCount (base c) (k+1) (K (R u)) := by
    have hkN : k ≤ N := (Nat.le_succ k).trans hN
    have hQR : Q (R u) = R u := finiteCount_mono hkN (hRCount u)
    have hRow := graphUnique ((D j).step N (R u) (finiteCount_mono hkN (hRCount u))).1
      ((D j).step k (R u) (hRCount u)).1
    have hRaise : finiteCount (base c) (k+1) ((D j).row k (R u)) := (D j).raises k _ (hRCount u)
    change finiteCount (base c) (k+1) (Q ((D j).row N (Q (R u))))
    rw [hQR, hRow, show Q ((D j).row k (R u)) = _ from finiteCount_mono hN hRaise]
    exact hRaise
  have hQNorm (u : completedHilbert.E) : ‖Q u‖ ≤ ‖u‖ :=
    (fromSpectral A).toEvents.contract measurableSet_Iic u
  have hRNorm (u : completedHilbert.E) : ‖R u‖ ≤ ‖u‖ :=
    (fromSpectral A).toEvents.contract measurableSet_Iic u
  have hKNorm (u : completedHilbert.E) : ‖K u‖ ≤ M * ‖u‖ := calc
    _ ≤ ‖(D j).row N (Q u)‖ := hQNorm _
    _ ≤ M * ‖Q u‖ := ((D j).step N (Q u) (hCount N u)).2
    _ ≤ _ := mul_le_mul_of_nonneg_left (hQNorm u) hM
  have hDual (T : Op completedHilbert) {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ u, ‖T.adjoint u‖ ≤ b * ‖u‖) (u : completedHilbert.E) : ‖T u‖ ≤ b * ‖u‖ := by
    have hNorm : ‖T‖ ≤ b := by
      rw [← norm_star T, ContinuousLinearMap.star_eq_adjoint]
      exact T.adjoint.opNorm_le_bound hb h
    exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hRP (u : completedHilbert.E) : ‖R (P u)‖ ≤ δ * ‖u‖ := by
    apply hDual (R*P) hδ _ u
    intro z
    rw [hAdj, hPAdj, hRAdj]
    exact (hPBound (R z) (finiteCount_mono (Nat.le_succ k) (hRCount z))).trans
      (mul_le_mul_of_nonneg_left (hRNorm z) hδ)
  have hRKP (u : completedHilbert.E) : ‖R (K (P u))‖ ≤ (δ*M) * ‖u‖ := by
    apply hDual (R*K*P) (mul_nonneg hδ hM) _ u
    intro z
    rw [hAdj (R*K) P, hAdj R K, hPAdj, hKAdj, hRAdj]
    refine (hPBound (K (R z)) (hKCount z)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hKNorm (R z)).trans (mul_le_mul_of_nonneg_left (hRNorm z) hM)) hδ
  refine ⟨(hRP v).trans (mul_le_mul_of_nonneg_right hRateBase (norm_nonneg _)), ?_⟩
  change ‖R (K (P v) - P (K v))‖ ≤ _
  rw [map_sub]
  calc
    _ ≤ ‖R (K (P v))‖ + ‖R (P (K v))‖ := norm_sub_le _ _
    _ ≤ (δ*M) * ‖v‖ + (δ*M) * ‖v‖ := by
      refine add_le_add (hRKP v) ((hRP (K v)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hKNorm v) hδ
    _ = (δ*M + δ*M) * ‖v‖ := by rw [add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hRateRow (norm_nonneg _)

end QG.Scalar.Laboratory
