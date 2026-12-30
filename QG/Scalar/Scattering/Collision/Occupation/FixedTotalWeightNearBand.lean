import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedCountEvolution

/-! The linear one-step occupation bound gives a simple inverse-gap price
when the three diagonals are summed by the sector Cauchy–Schwarz inequality. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private def occupationNear (n m : ℕ) : Prop := n ≤ m+1 ∧ m ≤ n+1

private instance (n m : ℕ) : Decidable (occupationNear n m) := inferInstanceAs
  (Decidable (n ≤ m+1 ∧ m ≤ n+1))

private theorem sum_occupationNear_le (s t : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ s, ∑ m ∈ t, if occupationNear n m then f n else 0) ≤ 3 * ∑ n ∈ s, f n := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  calc
    _ = ((t.filter (occupationNear n)).card : ℝ) * f n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (t.filter (occupationNear n)).card ≤ 3 by
        have hsub : t.filter (occupationNear n) ⊆ Finset.Icc (n-1) (n+1) := by
          intro m hm
          obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega)) (hf n)

private theorem sum_occupationNear_mul_le (s t : Finset ℕ) (f g : ℕ → ℝ)
    {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf₂ : (∑ n ∈ s, (f n)^2) ≤ F^2) (hg₂ : (∑ m ∈ t, (g m)^2) ≤ G^2) :
    (∑ n ∈ s, ∑ m ∈ t, if occupationNear n m then f n * g m else 0) ≤ 3*F*G := by
  let L := (s.product t).filter (fun p => occupationNear p.1 p.2)
  have hleft : (∑ p ∈ L, f p.1 ^ 2) ≤ 3 * F^2 := by
    unfold L
    rw [Finset.sum_filter]
    have he := Finset.sum_product s t (fun p => if occupationNear p.1 p.2 then f p.1^2 else 0)
    exact he.trans_le ((sum_occupationNear_le s t _ (fun n => sq_nonneg (f n))).trans
      (mul_le_mul_of_nonneg_left hf₂ (by norm_num)))
  have hright : (∑ p ∈ L, g p.2 ^ 2) ≤ 3 * G^2 := by
    unfold L
    rw [Finset.sum_filter]
    have he := Finset.sum_product s t (fun p => if occupationNear p.1 p.2 then g p.2^2 else 0)
    refine he.trans_le ?_
    rw [Finset.sum_comm]
    have hsym :
        (∑ m ∈ t, ∑ n ∈ s, if occupationNear n m then g m^2 else 0) =
          ∑ m ∈ t, ∑ n ∈ s, if occupationNear m n then g m^2 else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      exact if_congr (and_comm : occupationNear n m ↔ occupationNear m n) rfl rfl
    rw [hsym]
    exact (sum_occupationNear_le t s _ (fun m => sq_nonneg (g m))).trans
      (mul_le_mul_of_nonneg_left hg₂ (by norm_num))
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ = (∑ p ∈ L, f p.1 * g p.2)^2 := by
      rw [Finset.sum_filter]
      have he := Finset.sum_product s t (fun p => if occupationNear p.1 p.2 then f p.1 * g p.2 else 0)
      exact congrArg (fun x : ℝ => x^2) he.symm
    _ ≤ (∑ p ∈ L, f p.1^2) * ∑ p ∈ L, g p.2^2 := Finset.sum_mul_sq_le_sq_mul_sq L _ _
    _ ≤ (3 * F^2) * (3 * G^2) := mul_le_mul hleft hright
      (Finset.sum_nonneg fun p _ => sq_nonneg (g p.2)) (by positivity)
    _ = _ := by ring

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

open private inner_fixedTotalWeightCut_swap norm_fixedTotalWeightCut_coord_le
  norm_fixedTotalWeightDecode_coord from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private norm_le_of_occupationCore_inner from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialSmallMassCore
open private lp_two_norm_sq summable_lp_two_sq from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights

private theorem eq_sum_single_of_fixedTotal_support (u : Fibre) (N : ℕ) (h : ∀ m > N, u m = 0) :
    u = ∑ n ∈ Finset.range (N+1), lp.single 2 n (u n) := by
  ext m
  simp only [lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m ≤ N
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))
      (fun n _ hn => lp.single_apply_ne _ _ _ hn.symm), lp.single_apply_self]
  · rw [h m (lt_of_not_ge hm)]
    exact (Finset.sum_eq_zero fun n hn => lp.single_apply_ne _ _ _ (by
      have := Finset.mem_range.mp hn
      omega)).symm

private theorem near_exp_price {a b : ℝ} (hba : b < a) (hb : 0 ≤ b) (n m : ℕ)
    (hm : m ≤ n+1) :
    Real.exp (-a*n+b*m) * ((n : ℝ)+2) ≤ Real.exp b * (2+(a-b)⁻¹) := by
  let δ := a-b
  have hδ : 0 < δ := sub_pos.mpr hba
  have hn : (n : ℝ) ≤ δ⁻¹ * Real.exp (δ*n) := by
    apply (le_inv_mul_iff₀ hδ).mpr
    linarith only [Real.add_one_le_exp (δ*n)]
  have htwo : (2 : ℝ) ≤ 2 * Real.exp (δ*n) :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))
  have he : -a * (n : ℝ) + b*m ≤ b - δ*n := by
    have hm' : (m : ℝ) ≤ n+1 := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left hm' hb
    dsimp only [δ]
    linarith only [this]
  calc
    _ ≤ Real.exp (b-δ*n) * ((n : ℝ)+2) :=
      mul_le_mul_of_nonneg_right (Real.exp_monotone he) (by positivity)
    _ ≤ Real.exp (b-δ*n) * ((2+δ⁻¹)*Real.exp (δ*n)) := by
      rw [add_mul, add_comm (2 * Real.exp _) _]
      exact mul_le_mul_of_nonneg_left (add_le_add hn htwo) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, sub_add_cancel, mul_comm]

/-- A band with shifts at most one and a linear count price is bounded from
the input weight (a) to the smaller weight (b) at a simple inverse-gap
price. The output weight cutoff is arbitrary. -/
theorem norm_fixedTotal_weighted_nearBand {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (M : ℕ) (T : Op H) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n (u : (fixedTotalOccupationHilbert n P hP).E),
      ‖T (lp.single 2 n u)‖ ≤ C * ((n : ℝ)+2) * ‖u‖)
    (hprop : ∀ n m (u : (fixedTotalOccupationHilbert n P hP).E),
      ¬ occupationNear n m → T (lp.single 2 n u) m = 0) :
    ‖(fixedTotalWeightCut b hb M).comp (T.comp (fixedTotalWeightDecode a (hb.trans hba.le)))‖ ≤
      3 * C * Real.exp b * (2 + (a-b)⁻¹) := by
  let J := fixedTotalWeightDecode (P := P) (hP := hP) a (hb.trans hba.le)
  let W := fixedTotalWeightCut (P := P) (hP := hP) b hb M
  let V := W.comp (T.comp J)
  let K := C * Real.exp b * (2+(a-b)⁻¹)
  have hK : 0 ≤ K := by dsimp only [K]; positivity [sub_pos.mpr hba]
  have hpair (u : Core) (v : Fibre) : ‖⟪v, V u.val⟫_ℂ‖ ≤ 3*K*‖u.val‖*‖v‖ := by
    let N := u.property.choose
    have hu (m : ℕ) (hm : N < m) : J u.val m = 0 := by
      change fixedTotalWeightDecode a (hb.trans hba.le) u.val m = 0
      rw [fixedTotalWeightDecode_apply, u.property.choose_spec m hm, smul_zero]
    have hv (m : ℕ) (hm : M < m) : W v m = 0 := by
      change fixedTotalWeightCut b hb M v m = 0
      rw [fixedTotalWeightCut_apply, ite_eq_right hm.not_ge]
    let s := Finset.range (N+1)
    let t := Finset.range (M+1)
    have he : ⟪v, V u.val⟫_ℂ =
        ∑ n ∈ s, ∑ m ∈ t, ⟪W v m, T (lp.single 2 n (J u.val n)) m⟫_ℂ := by
      change ⟪v, W (T (J u.val))⟫_ℂ = _
      rw [inner_fixedTotalWeightCut_swap]
      change ⟪W v, T (J u.val)⟫_ℂ = _
      conv_lhs => rw [eq_sum_single_of_fixedTotal_support (J u.val) N hu]
      simp only [map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro n hn
      conv_lhs => rw [eq_sum_single_of_fixedTotal_support (W v) M hv]
      simp only [sum_inner, lp.inner_single_left, t]
    have hentry (n m : ℕ) :
        ‖⟪W v m, T (lp.single 2 n (J u.val n)) m⟫_ℂ‖ ≤
          K * (if occupationNear n m then ‖u.val n‖ * ‖v m‖ else 0) := by
      split_ifs with hnm
      · calc
          _ ≤ ‖W v m‖ * ‖T (lp.single 2 n (J u.val n)) m‖ := norm_inner_le_norm _ _
          _ ≤ (Real.exp (b*m) * ‖v m‖) * (C * ((n : ℝ)+2) * ‖J u.val n‖) := by
            apply mul_le_mul (norm_fixedTotalWeightCut_coord_le b hb M m v) _
              (norm_nonneg _) (by positivity)
            exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (hbound n (J u.val n))
          _ = C * (Real.exp (-a*n+b*m) * ((n : ℝ)+2)) *
              (‖u.val n‖ * ‖v m‖) := by
            rw [norm_fixedTotalWeightDecode_coord, Real.exp_add]
            ring
          _ ≤ _ := by
            dsimp only [K]
            refine (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (near_exp_price hba hb n m hnm.2) hC)
              (show 0 ≤ ‖u.val n‖ * ‖v m‖ by positivity)).trans_eq ?_
            ring
      · rw [hprop n m _ hnm, inner_zero_right, norm_zero, mul_zero]
    rw [he]
    have hsumu : (∑ n ∈ s, ‖u.val n‖^2) ≤ ‖u.val‖^2 := by
      rw [lp_two_norm_sq]
      exact (summable_lp_two_sq u.val).sum_le_tsum _ fun _ _ => sq_nonneg _
    have hsumv : (∑ m ∈ t, ‖v m‖^2) ≤ ‖v‖^2 := by
      rw [lp_two_norm_sq]
      exact (summable_lp_two_sq v).sum_le_tsum _ fun _ _ => sq_nonneg _
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hentry n m))).trans ?_
    simp only [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (sum_occupationNear_mul_le s t _ _ (norm_nonneg _) (norm_nonneg _) hsumu hsumv) hK).trans_eq (by ring)
  have hB : 0 ≤ 3*K := by positivity
  have hnorm : ‖V‖ ≤ 3*K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro u
    let E := {u : Fibre | ‖V u‖ ≤ 3*K*‖u‖}
    have hclosed : IsClosed E := isClosed_le V.continuous.norm (continuous_const.mul continuous_norm)
    exact closure_minimal (fun v hv => norm_le_of_occupationCore_inner (V v)
      (mul_nonneg hB (norm_nonneg v)) (fun w => hpair ⟨v,hv⟩ w.val)) hclosed
        (dense_fixedTotalFiniteOccupations P hP u)
  exact hnorm.trans_eq (by dsimp only [K]; ring)

/-- The finite-count action's own compressions satisfy the inverse-gap
estimate with the same linear-count constant used in its realization. -/
theorem norm_fixedTotal_weighted_oneStep_compression {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (A : FiniteCount.Action H)
    (hcore : ∀ n (u : Fibre), u ∈ A.core n ↔ ∀ m > n, u m = 0)
    (hcut : ∀ N (u : Fibre), A.compression N u ∈ A.core N) (N M : ℕ) :
    ‖(fixedTotalWeightCut b hb M).comp
      ((A.compression N).comp (fixedTotalWeightDecode a (hb.trans hba.le)))‖ ≤
      3 * A.C * Real.exp b * (2 + (a-b)⁻¹) := by
  have hsingle (n : ℕ) (u : (fixedTotalOccupationHilbert n P hP).E) :
      (lp.single 2 n u : Fibre) ∈ A.core n :=
    (hcore n _).mpr fun m hm => lp.single_apply_ne _ _ _ hm.ne'
  have hup (n m : ℕ) (u : (fixedTotalOccupationHilbert n P hP).E) (hm : n+1 < m) :
      A.compression N (lp.single 2 n u) m = 0 := by
    by_cases hN : n+1 ≤ N
    · exact (hcore (n+1) _).mp (A.propagate hN (hsingle n u)) m hm
    · exact (hcore N _).mp (hcut N _) m (by omega)
  apply norm_fixedTotal_weighted_nearBand hb hba M _ A.C_pos.le
  · intro n u
    have hnorm (L : ℕ) (hL : L ≤ n+1) :
        ‖A.compression L (lp.single 2 n u)‖ ≤ A.C * ((n : ℝ)+2) * ‖u‖ := by
      have hb' : ((L : ℝ)+1) ≤ (n : ℝ)+2 := by
        exact_mod_cast (show L+1 ≤ n+2 by omega)
      have h := (A.compression L).le_opNorm (lp.single 2 n u)
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] at h
      exact h.trans (mul_le_mul_of_nonneg_right ((A.norm_le L).trans
        (mul_le_mul_of_nonneg_left hb' A.C_pos.le)) (norm_nonneg _))
    by_cases hN : n+1 ≤ N
    · rw [A.consistent hN (hsingle n u)]
      exact hnorm (n+1) le_rfl
    · exact hnorm N (Nat.le_of_lt (not_le.mp hN))
  · intro n m u hnm
    rcases not_and_or.mp hnm with h | h
    · have hn : m+1 < n := not_le.mp h
      apply ext_inner_left ℂ
      intro w
      rw [inner_zero_right]
      have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.selfAdjoint N))
        (lp.single 2 m w : Fibre) (lp.single 2 n u : Fibre)
      rw [lp.inner_single_left, lp.inner_single_right] at hs
      change ⟪A.compression N (lp.single 2 m w) n, u⟫_ℂ =
        ⟪w, A.compression N (lp.single 2 n u) m⟫_ℂ at hs
      rw [hup m n w hn, inner_zero_left] at hs
      exact hs.symm
    · exact hup n m u (not_le.mp h)

end QG.Scalar.Scattering
