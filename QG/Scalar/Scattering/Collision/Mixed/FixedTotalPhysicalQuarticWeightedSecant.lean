import QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticLogDerivative
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalActualSignedSecantLimit

/-! Uniform near-diagonal secants of the literal adjusted quartic cutoff. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint quarticRestWickCut from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private fixedTotalTrialQuarticBlock_sum from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private norm_fixedTotalWeightDecode_coord norm_fixedTotalWeightCut_coord_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Fibre →L[ℂ] Fibre
local instance : NormedSpace ℝ Op₀ := NormedSpace.restrictScalars ℝ ℂ _
local instance : ContinuousSMul ℝ Op₀ :=
  ⟨show Continuous (fun p : ℝ × Op₀ => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private def physicalQuarticLogRow (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (n : ℕ) (u v : Fibre) (x : ℝ) : ℂ :=
  let P := restTrialPoint c x
  let E := fixedTotalOccupationSumUnitary P P.property
  fixedTotalLifted (trialPrescribedBlock A c profile) P 0 0 n
    (fixedTotalOccupationSumWave (E u)) (fixedTotalOccupationSumWave (E v))

private theorem physicalQuarticLogRow_congr_left {A : CollisionData} {c : Constants}
    {profile : ℝ → ℝ} {n : ℕ} {x : ℝ} (u : Fibre) {v w : Fibre} (h : v (0+n) = w (0+n)) :
    physicalQuarticLogRow A c profile n u v x = physicalQuarticLogRow A c profile n u w x := by
  unfold physicalQuarticLogRow
  dsimp only
  apply fixedTotalLifted_congr_ae _ _ _ _ _ Filter.EventuallyEq.rfl
  simp only [fixedTotalOccupationSumWave, fixedTotalOccupationSumUnitary_apply, h]
  rfl

private theorem quarticRestWickCut_eq_sum_physicalQuarticLogRow
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (N : ℕ) (u v : Fibre) (x : ℝ) :
    quarticRestWickCut A c profile N u v x =
      ∑ n ∈ Finset.range (N+1), physicalQuarticLogRow A c profile n u v x := by
  rw [quarticRestWickCut, fixedTotalTrialQuarticBlock_sum]
  rfl

set_option maxHeartbeats 1200000 in
/-- Between two strict occupation weights the actual quartic secants
converge in operator norm, with no inverse endpoint distance in the
bound. The envelope retains the log-scale dependence and exact Wick sum. -/
theorem exists_fixedTotalPhysicalQuartic_weightedSecant_limit
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (profile : ℝ → ℝ) (hm : Measurable profile) {X B : ℝ}
    (hp : ContDiffOn ℝ 2 (fun y => profile (Real.exp y)) (Iio X)) (hB : 0 ≤ B)
    (hDeriv : ∀ j ≤ 2, ∀ x < X, ‖iteratedDeriv j (fun y => profile (Real.exp y)) x‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ (x y : ℝ), Real.exp (max x y) < a → max x y < X →
        ∀ (α β : ℝ) (hβ : 0 ≤ β) (hgap : β < α) (T : ℕ → ℝ → Op₀),
          (∀ N z (u v : Fibre), z ∈ uIcc x y →
            ⟪v,T N z u⟫_ℂ = quarticRestWickCut A c profile N
              (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) z) →
          let K := C * (Real.exp (max x y) * (1 + max |x| |y|)^8) *
            ∑' n, quarticWeightPrice (α-β) n
          ∃ U : Op₀, Tendsto (fun N => slope (T N) x y) atTop (𝓝 U) ∧
            (∀ N, ‖slope (T N) x y‖ ≤ K) ∧ ‖U‖ ≤ K := by
  obtain ⟨a₀, ha₀, hD⟩ := exists_hasDerivAt_fixedTotalPhysicalQuartic
    A c hCharge profile hm hp hB hDeriv
  have hp₁ : ContDiffOn ℝ 1 (fun y => profile (Real.exp y)) (Iio X) := hp.of_le (by norm_num)
  obtain ⟨a₁, ha₁, C, hC, hS⟩ := measuredAdjustedQuarticLogJet_spectator_bound
    A c hCharge profile 1 hp₁ hB (fun j hj => hDeriv j (hj.trans (by decide)))
  let a := min a₀ a₁
  refine ⟨a, ⟨lt_min ha₀.1 ha₁.1, (min_le_left _ _).trans ha₀.2⟩, C, hC, ?_⟩
  intro x y hxy hX α β hβ hgap T hT K
  let A₀ (u : Fibre) := fixedTotalWeightDecode α (hβ.trans hgap.le) u
  let B₀ (N : ℕ) (v : Fibre) := fixedTotalWeightCut β hβ N v
  let E₀ := fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future
  let M := C * (Real.exp (max x y) * (1 + max |x| |y|)^8)
  let F (n : ℕ) (u v : Fibre) := slope (physicalQuarticLogRow A c profile n (A₀ u) (B₀ n v)) x y
  have hCut (N n : ℕ) (hn : n ≤ N) (v : Fibre) : B₀ N v (0+n) = B₀ n v (0+n) := by
    have hN : 0+n ≤ N := (Nat.zero_add n).le.trans hn
    simp only [B₀, fixedTotalWeightCut_apply, ite_eq_left hN, ite_eq_left (Nat.zero_add n).le]
  have hPair (N : ℕ) (u v : Fibre) (z : ℝ) (hz : z ∈ uIcc x y) :
      ⟪v,T N z u⟫_ℂ = ∑ n ∈ Finset.range (N+1),
        physicalQuarticLogRow A c profile n (A₀ u) (B₀ n v) z := by
    rw [hT N z u v hz, quarticRestWickCut_eq_sum_physicalQuarticLogRow]
    exact Finset.sum_congr rfl fun n hn => physicalQuarticLogRow_congr_left (A₀ u)
      (hCut N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) v)
  have hEntries (N : ℕ) (u v : Fibre) : ⟪v,slope (T N) x y u⟫_ℂ =
      ∑ n ∈ Finset.range (N+1), F n u v := by
    simp only [slope_def_module]
    change ⟪v, ((↑((y-x)⁻¹) : ℂ) • (T N y - T N x)) u⟫_ℂ = _
    simp only [smul_apply, inner_smul_right, sub_apply, inner_sub_right,
      hPair _ _ _ _ left_mem_uIcc, hPair _ _ _ _ right_mem_uIcc, F,
      slope_def_module, Complex.real_smul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hM : 0 ≤ M := by unfold M; positivity
  refine exists_quarticWeightCount_limit (sub_pos.mpr hgap) hM F
    (fun N => slope (T N) x y) hEntries ?_
  intro n u v
  let f := physicalQuarticLogRow A c profile n (A₀ u) (B₀ n v)
  let G (z : ℝ) := fixedTotalLifted
    (pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c profile 1 X z i j p q))
    (1,0) 0 0 n (fixedTotalOccupationSumWave (E₀ (A₀ u))) (fixedTotalOccupationSumWave (E₀ (B₀ n v)))
  let W := (Fintype.card (Spins 2) : ℝ)^2 * ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2)
  have hL (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt f (G z) z :=
    hD z ((Real.exp_monotone hz.2).trans_lt (hxy.trans_le (min_le_left _ _)))
      (hz.2.trans_lt hX) n (A₀ u) (B₀ n v)
  have hEst (z : ℝ) (hz : z ∈ uIcc x y) : ‖G z‖ ≤
      W * M * ‖A₀ u n‖ * ‖B₀ n v n‖ := by
    have h := hS z ((Real.exp_monotone hz.2).trans (hxy.le.trans (min_le_right _ _)))
      (hz.2.trans_lt hX) n (E₀ (A₀ u)) (E₀ (B₀ n v))
    change ‖G z‖ ≤ W * (C * (Real.exp z * (1+|z|)^8)) *
      ‖E₀ (A₀ u) (0+n)‖ * ‖E₀ (B₀ n v) (0+n)‖ at h
    have hUnit (w : Fibre) : ‖E₀ w (0+n)‖ = ‖w n‖ := by
      simp only [E₀, fixedTotalOccupationSumUnitary_apply]
      exact ((fixedTotalOccupationUnitary (0+n) (1,0) unitOccupationTotal_future).norm_map
        (w (0+n))).trans (congrArg (fun m => ‖w m‖) (Nat.zero_add n))
    have hu := hUnit (A₀ u)
    have hv := hUnit (B₀ n v)
    rw [hu, hv] at h
    refine h.trans ?_
    have hzAbs : |z| ≤ max |x| |y| := by
      rw [abs_le]
      constructor
      · calc
          _ ≤ min x y := le_min
            ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le x))
            ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le y))
          _ ≤ z := hz.1
      · exact hz.2.trans (max_le (le_abs_self x |>.trans (le_max_left _ _))
          (le_abs_self y |>.trans (le_max_right _ _)))
    have hPow : (1+|z|)^8 ≤ (1+max |x| |y|)^8 :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right hzAbs 1) 8
    have hBudget : C * (Real.exp z * (1+|z|)^8) ≤ M :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.exp_monotone hz.2) hPow (by positivity) (Real.exp_nonneg _)) hC
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBudget (by unfold W; positivity)) (norm_nonneg _)) (norm_nonneg _)
  have hSub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hL z hz).hasDerivWithinAt) hEst (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  have hSlope : ‖F n u v‖ ≤ W * M * ‖A₀ u n‖ * ‖B₀ n v n‖ := by
    change ‖slope f x y‖ ≤ _
    by_cases hxy₀ : y = x
    · subst y
      simp only [slope_same, norm_zero]
      positivity
    · have hPos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀)
      rw [slope_def_module, norm_smul, norm_inv]
      exact (mul_le_mul_of_nonneg_left hSub (inv_nonneg.mpr hPos.le)).trans_eq
        (by rw [← mul_assoc, mul_right_comm ‖y-x‖⁻¹, inv_mul_cancel₀ hPos.ne', one_mul])
  have hA := norm_fixedTotalWeightDecode_coord α (hβ.trans hgap.le) n u
  have hB' := norm_fixedTotalWeightCut_coord_le β hβ n n v
  refine hSlope.trans ((mul_le_mul_of_nonneg_left hB' (by positivity)).trans_eq ?_)
  rw [show ‖A₀ u n‖ = _ from hA, quarticWeightPrice,
    show -(α-β)*(n : ℝ) = -α*n+β*n by ring, Real.exp_add]
  unfold W
  ring

end QG.Scalar.Scattering
