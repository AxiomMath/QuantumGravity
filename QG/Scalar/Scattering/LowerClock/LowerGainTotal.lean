import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight
import QG.Scalar.Scattering.Clustering.ClusterGraph

/-! Rapid occupation decay of the weighted total collision commutator. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical LogMass RadialGroup QG.Spectral QG.Scalar.Fields
open Canonical.LowerClock (low totalRadial totalAction)

open private rareReturn_weightCore rareReturn_collision_weight_graph rareReturn_lowCore
  rareReturn_radialCore rareReturn_total_radial_right_low rareReturn_total_radial_left_low
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight
open private rareReturn_bandSymbol_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private rareReturn_weight_commutes_cut from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOccupiedWeight
open private rareReturn_countSlice_core from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private propSlice propSlice_hasSum propSlice_idem propSlice_contract
  from QG.Scalar.Scattering.Clustering.ClusterPropagation
open private clusterGraph_slice_support from QG.Scalar.Scattering.Clustering.ClusterGraph

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}

private theorem lowerGain_total_width_exp (i : ℕ) :
    (1/2 : ℝ)^i = Real.exp (-(i : ℝ) * Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]

private theorem lowerGain_total_width_jump (i n : ℕ) :
    (1/2 : ℝ)^i * Real.exp (-|(i : ℝ)-n|) ≤
      Real.exp (-(i : ℝ)/4) * Real.exp (-(n : ℝ)/4) := by
  have hlog := mul_le_mul_of_nonneg_left
    (show (1/2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg i)
  rw [lowerGain_total_width_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hlog, neg_le_abs ((i : ℝ)-n), abs_nonneg ((i : ℝ)-n)]

private theorem lowerGain_total_summable :
    Summable (fun i : ℕ => ((i : ℝ)+1) * Real.exp (-(i : ℝ)/4)) := by
  have hq : ‖Real.exp (-(1/4 : ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    norm_num
  have he (i : ℕ) : Real.exp (-(i : ℝ)/4) = (Real.exp (-(1/4 : ℝ)))^i := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [he, add_mul, pow_one, pow_zero, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 hq)

private theorem lowerGain_total_exp_absorb (r n : ℕ) :
    ((n : ℝ)+1) * Real.exp (-(n : ℝ)/4) ≤
      ((4 : ℝ)^(r+1) * (r+1).factorial * Real.exp (1/4)) / ((n : ℝ)+1)^r := by
  let t := ((n : ℝ)+1)/4
  have hfac : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  have he := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp t (by dsimp [t]; positivity) (r+1))
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ((4 : ℝ)^(r+1) * t^(r+1)) * Real.exp (-(n : ℝ)/4) := by
      rw [← mul_pow, show (4 : ℝ)*t = (n : ℝ)+1 by dsimp [t]; ring, pow_succ]
      ring
    _ ≤ ((4 : ℝ)^(r+1) * (Real.exp t * (r+1).factorial)) * Real.exp (-(n : ℝ)/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (Real.exp_nonneg _)
    _ = (4 : ℝ)^(r+1) * (r+1).factorial * (Real.exp t * Real.exp (-(n : ℝ)/4)) := by ring
    _ = _ := by rw [← Real.exp_add, show t + -(n : ℝ)/4 = 1/4 by dsimp [t]; ring]

set_option maxHeartbeats 1500000 in
/-- On one occupation sector the exact weighted total collision commutator
decays faster than every inverse power of the occupation. -/
theorem lowerGain_total_decay (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hr : OrdinaryBandReserve p A) {B : ℝ} (hB : 0 ≤ B)
    (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    {D M : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖)
    (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u →
      let W := rareReturn_lowerWeight x B 1
      ‖W (totalAction g T B u) -
        totalAction g T B (rareReturn_weightCore (B := B) (by norm_num : (0 : ℝ) ≤ 1) u)‖ ≤
        C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖ := by
  let W := rareReturn_lowerWeight x B 1
  let Wc := rareReturn_weightCore (B := B) (x := x) zero_le_one
  let L := totalRadial T B
  let Lc := rareReturn_radialCore T B
  let P := low x B
  let Pc := rareReturn_lowCore (x := x) B
  let K₀ := lowerClock_coreK g
  let K := K₀.comp Pc
  let J := W*L - L*W
  let Jc := Wc.comp Lc - Lc.comp Wc
  have hJc (u : collisionCoreSubmodule x) : (Jc u : x.H.E) = J u := rfl
  have hP (u : collisionCoreSubmodule x) : K u = P (K₀ u) :=
    graphUnique (lowerClock_coreK_graph g (Pc u))
      (LowerClock.low_graph g B (lowerClock_coreK_graph g u))
  have hKE (u : collisionCoreSubmodule x) : boundedEnergy x B (K u) := by
    rw [hP]
    exact LowerClock.low_boundedEnergy B (K₀ u)
  have hK (n : ℕ) (u : collisionCoreSubmodule x) (hu : finiteCount x n u) :
      ‖K u‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖ := by
    refine (hprice n (Pc u) (K u) (LowerClock.low_boundedEnergy B (u : x.H.E))
      (LowerClock.low_finiteCount B hu) (lowerClock_coreK_graph g (Pc u))).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo u) (by positivity)
  have hc (u : collisionCoreSubmodule x) : W (K u) = K (Wc u) := by
    have hh := rareReturn_collision_weight_graph g zero_le_one
      (lowerClock_coreK_graph g (Pc u)) (Wc (Pc u)).property
    have he : W (Pc u) = (Pc (Wc u) : x.H.E) :=
      rareReturn_weight_commutes_cut (B := B) zero_le_one
        (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) (u : x.H.E)
    rw [he] at hh
    exact graphUnique hh (lowerClock_coreK_graph g (Pc (Wc u)))
  have htot (u : collisionCoreSubmodule x) :
      totalAction g T B u = (-(1/4 : ℂ)) • (L (K u) + K (Lc u)) := by
    have h₁ : L (K₀ u) = L (K u) := by rw [hP]; exact (rareReturn_total_radial_right_low T B _).symm
    have h₂ : Pc (Lc u) = Lc u := Subtype.ext (rareReturn_total_radial_left_low T B u)
    change (-(1/4 : ℂ)) • (L (K₀ u) + collisionColumn g L (fun _ h => LowerClock.totalRadial_core T B h) u) = _
    have he : collisionColumn g L (fun _ h => LowerClock.totalRadial_core T B h) u = K₀ (Lc u) :=
      graphUnique (collisionColumn_graph g L _ u) (lowerClock_coreK_graph g (Lc u))
    rw [he, h₁, show K (Lc u) = K₀ (Pc (Lc u)) from rfl, h₂]
  have hIdentity (u : collisionCoreSubmodule x) :
      W (totalAction g T B u) - totalAction g T B (Wc u) =
      (-(1/4 : ℂ)) • (J (K u) + K (Jc u)) := by
    rw [htot, htot, map_smul, ← smul_sub, map_add, hc (Lc u), ← hc u]
    change (-(1/4 : ℂ)) •
      (W (L (K u)) + K (Wc (Lc u)) - (L (W (K u)) + K (Lc (Wc u)))) =
      (-(1/4 : ℂ)) • ((W (L (K u)) - L (W (K u))) + K (Wc (Lc u) - Lc (Wc u)))
    rw [map_sub]
    congr 1
    abel
  let V := radialEnergyCommuteSchurBound none D 1
  have hV : 0 ≤ V := radialEnergyCommuteSchurBound_nonneg (width := none) trivial hD 1
  have hWidth (i : ℕ) (v : x.H.E) :
      ‖propSlice x i (J v)‖ ≤ V * (1/2 : ℝ)^i * ‖propSlice x i (W v)‖ :=
    rareReturn_totalRadial_weight_slices (B := B) T hscreen hD hcut zero_le_one i v
  have hWnum (i : ℕ) (v : x.H.E) : propSlice x i (W v) = W (propSlice x i v) :=
    DFunLike.congr_fun (bounded_commutes_of_events x.F.energy (propSlice x i)
      (fun _ hS => (energy_number_commute x hS (measurableSet_singleton (i : ℝ))).symm)
      (rareReturn_bandSymbol_bb B zero_le_one)).eq v
  obtain ⟨Q, hQ, hJump⟩ := exists_collision_number_jump_bound h g hr hB (θ := 1) zero_le_one
  let e (i : ℕ) := ((i : ℝ)+1) * Real.exp (-(i : ℝ)/4)
  let S := ∑' i, e i
  have hs : Summable e := lowerGain_total_summable
  have hS : 0 ≤ S := tsum_nonneg fun i => by dsimp [e]; positivity
  let CJ := V * ‖W‖ * (M+Q) * S
  let CK := V * ‖W‖ * M
  let R := (4 : ℝ)^(r+1) * (r+1).factorial * Real.exp (1/4)
  refine ⟨(CJ+CK)*R, by dsimp [CJ, CK, R]; positivity, ?_⟩
  intro n u hu _
  have huN : finiteCount x n u := by
    have hn := (rareReturn_countSlice_core n u).2
    change finiteCount x n (propSlice x n u) at hn
    rwa [hu] at hn
  have hPcNum : propSlice x n (Pc u : x.H.E) = (Pc u : x.H.E) := by
    change propSlice x n (P u) = P u
    have hMove : propSlice x n (P u) = P (propSlice x n u) :=
      DFunLike.congr_fun (energy_number_commute x
        (measurableSet_Ioo (a := (0 : ℝ)) (b := B))
        (measurableSet_singleton (n : ℝ))).symm.eq (u : x.H.E)
    rw [hMove, show propSlice x n (u : x.H.E) = u from hu]
  have hColumn (i : ℕ) :
      ‖propSlice x i (K u)‖ ≤ (M+Q) * ((i : ℝ)+1) * ((n : ℝ)+1) *
        Real.exp (-|(i : ℝ)-n|) * ‖(u : x.H.E)‖ := by
    by_cases hij : i = n
    · subst i
      refine ((propSlice_contract n (K u)).trans (hK n u huN)).trans ?_
      simp only [sub_self, abs_zero, neg_zero, Real.exp_zero, mul_one]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (n : ℝ)+1)
      exact (le_add_of_nonneg_right hQ).trans
        (le_mul_of_one_le_right (add_nonneg hM hQ) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    · let w := propSlice x i (K u)
      have hw := clusterGraph_slice_support (hKE u) i
      have htest : ⟪w, K u⟫_ℂ = ⟪w,w⟫_ℂ := by
        have hMove := ContinuousLinearMap.adjoint_inner_right (propSlice x i) w (K u)
        rw [(x.F.number.symm _ (measurableSet_singleton _)).adjoint_eq] at hMove
        rw [show propSlice x i w = w from propSlice_idem i (K u)] at hMove
        exact hMove.symm
      have hp := hJump i n hij w (Pc u) (K u) hw.1 (LowerClock.low_boundedEnergy B (u : x.H.E))
        (propSlice_idem i (K u)) hPcNum (lowerClock_coreK_graph g (Pc u))
      have hwBound : ‖w‖ ≤ Q * Real.sqrt ((i : ℝ)+1) * Real.exp (-|(i : ℝ)-n|) *
          ‖(Pc u : x.H.E)‖ := by
        rw [htest, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two, neg_one_mul] at hp
        by_cases hzero : ‖w‖ = 0
        · rw [hzero]
          positivity
        · apply le_of_mul_le_mul_right _ ((norm_nonneg _).lt_of_ne' hzero)
          convert hp using 1
          ring
      have hPc : ‖(Pc u : x.H.E)‖ ≤ ‖(u : x.H.E)‖ :=
        (fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo u
      exact hwBound.trans (by
        have hi : Real.sqrt ((i : ℝ)+1) ≤ (i : ℝ)+1 :=
          Real.sqrt_le_self_iff.mpr (Or.inr (le_add_of_nonneg_left (Nat.cast_nonneg i)))
        calc
          _ ≤ (M+Q) * ((i : ℝ)+1) * Real.exp (-|(i : ℝ)-n|) * ‖(u : x.H.E)‖ := by
            gcongr
            exact le_add_of_nonneg_left hM
          _ = (M+Q) * ((i : ℝ)+1) * 1 * Real.exp (-|(i : ℝ)-n|) * ‖(u : x.H.E)‖ := by ring
          _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hJK : ‖J (K u)‖ ≤ CJ * e n * ‖(u : x.H.E)‖ := by
    let Z := V * ‖W‖ * (M+Q) * e n * ‖(u : x.H.E)‖
    have hZ : 0 ≤ Z := by dsimp [Z, e]; positivity
    have hb (i : ℕ) : ‖propSlice x i (J (K u))‖ ≤ Z * e i := by
      refine (hWidth i (K u)).trans ?_
      rw [hWnum]
      calc
        _ ≤ V * (1/2 : ℝ)^i * (‖W‖ * ‖propSlice x i (K u)‖) :=
          mul_le_mul_of_nonneg_left (W.le_opNorm _) (by positivity)
        _ ≤ V * (1/2 : ℝ)^i * (‖W‖ * ((M+Q) * ((i : ℝ)+1) * ((n : ℝ)+1) *
            Real.exp (-|(i : ℝ)-n|) * ‖(u : x.H.E)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hColumn i) (norm_nonneg _))
            (by positivity)
        _ = (V * ‖W‖ * (M+Q) * ((i : ℝ)+1) * ((n : ℝ)+1) * ‖(u : x.H.E)‖) *
            ((1/2 : ℝ)^i * Real.exp (-|(i : ℝ)-n|)) := by ring
        _ ≤ (V * ‖W‖ * (M+Q) * ((i : ℝ)+1) * ((n : ℝ)+1) * ‖(u : x.H.E)‖) *
            (Real.exp (-(i : ℝ)/4) * Real.exp (-(n : ℝ)/4)) :=
          mul_le_mul_of_nonneg_left (lowerGain_total_width_jump i n) (by positivity)
        _ = _ := by dsimp only [Z, e]; ring
    have hsZ := hs.mul_left Z
    have hm := hsZ.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    rw [← (propSlice_hasSum (J (K u))).tsum_eq]
    refine ((norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum hb hsZ)).trans_eq ?_
    rw [tsum_mul_left]
    change Z * S = _
    dsimp only [Z, CJ]
    ring
  have hJfix : propSlice x n (J u) = J u := by
    have hz (i : ℕ) (hi : i ≠ n) : propSlice x i (J u) = 0 := by
      have hOff : propSlice x i u = 0 := by
        calc
          _ = (propSlice x i * propSlice x n) u := congrArg (propSlice x i) hu.symm
          _ = 0 := by
            rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
              disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (fun he => hi (Nat.cast_injective he)))]
            exact (lawZero x.F.number MeasurableSet.empty (u : x.H.E)).mp measure_empty
      have ht := hWidth i u
      rw [hWnum, hOff, map_zero, norm_zero, mul_zero] at ht
      exact norm_le_zero_iff.mp ht
    exact (tsum_eq_single n hz).symm.trans (propSlice_hasSum (J u)).tsum_eq
  have hKJ : ‖K (Jc u)‖ ≤ CK * e n * ‖(u : x.H.E)‖ := by
    have hN := (rareReturn_countSlice_core n (Jc u)).2
    change finiteCount x n (propSlice x n (Jc u : x.H.E)) at hN
    have he : propSlice x n (Jc u : x.H.E) = (Jc u : x.H.E) := by rw [hJc, hJfix]
    rw [he] at hN
    have hJu : ‖J u‖ ≤ V * (1/2 : ℝ)^n * (‖W‖ * ‖(u : x.H.E)‖) := by
      have hwidth := hWidth n u
      rw [hJfix, hWnum, hu] at hwidth
      exact hwidth.trans (mul_le_mul_of_nonneg_left (W.le_opNorm _) (by positivity))
    have hexp : (1/2 : ℝ)^n ≤ Real.exp (-(n : ℝ)/4) := by
      rw [lowerGain_total_width_exp, Real.exp_le_exp]
      have hlog := mul_le_mul_of_nonneg_left
        (show (1/4 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg n)
      linarith only [hlog, neg_mul (n : ℝ) (Real.log 2)]
    calc
      _ ≤ M * ((n : ℝ)+1) * ‖(Jc u : x.H.E)‖ := hK n (Jc u) hN
      _ ≤ M * ((n : ℝ)+1) * (V * (1/2 : ℝ)^n * (‖W‖ * ‖(u : x.H.E)‖)) := by
        rw [hJc]
        gcongr
      _ ≤ M * ((n : ℝ)+1) * (V * Real.exp (-(n : ℝ)/4) * (‖W‖ * ‖(u : x.H.E)‖)) := by gcongr
      _ = _ := by dsimp only [CK, e]; ring
  change ‖W (totalAction g T B u) - totalAction g T B (Wc u)‖ ≤ _
  rw [hIdentity, norm_smul]
  have hc₀ : ‖(-(1/4 : ℂ))‖ ≤ 1 := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  calc
    _ ≤ ‖J (K u)‖ + ‖K (Jc u)‖ :=
      (mul_le_mul hc₀ (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ CJ * e n * ‖(u : x.H.E)‖ + CK * e n * ‖(u : x.H.E)‖ := add_le_add hJK hKJ
    _ = (CJ+CK) * e n * ‖(u : x.H.E)‖ := by ring
    _ ≤ (CJ+CK) * (R / ((n : ℝ)+1)^r) * ‖(u : x.H.E)‖ := by
      gcongr
      exact lowerGain_total_exp_absorb r n
    _ = _ := by ring

end QG.Scalar.Scattering
