import QG.Scalar.Fields.Occupation.TripleShell
import QG.Scalar.Fields.Occupation.TripleCommute
import QG.ScalarModel.Processes
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The norm-convergent weighted triple selector on each fixed spin component of a shell. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields
open ScalarModel BH
set_option maxHeartbeats 350000

private theorem roundedEnergy_nonneg (c : Constants) {n : ℕ} (k : Shell n) :
    0 ≤ Guard.A c k := by
  refine le_trans ?_ (guardA_bounds c k).1
  apply mul_nonneg (by positivity)
  unfold sumEnergy
  exact Finset.sum_nonneg fun i _ => by unfold id frequency Constants.length; positivity

private theorem switch_sq_le_one (s : Schedule) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (s.χ j t)^2 ≤ 1 := by
  have hs := s.inactive.2.2.2.2 t ht
  calc
    _ ≤ ∑' b, (s.χ b t)^2 := hs.summable.le_tsum j (fun b _ => sq_nonneg _)
    _ = 1 - s.lowχ t ^ 2 := hs.tsum_eq
    _ ≤ 1 := sub_le_self _ (sq_nonneg _)

private def tripleWeight (s : Schedule) (w : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  w t * (s.χ j t)^2

private theorem tripleWeight_nonneg (s : Schedule) (w : ℝ → ℝ)
    (hw : ∀ t, 1 ≤ w t) (j : ℕ) (t : ℝ) : 0 ≤ tripleWeight s w j t :=
  mul_nonneg (zero_le_one.trans (hw t)) (sq_nonneg _)

private theorem tripleWeight_le (s : Schedule) (w : ℝ → ℝ) (hm : Monotone w)
    (hw : ∀ t, 1 ≤ w t) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tripleWeight s w j t ≤ w (2 * r j) := by
  by_cases hχ : s.χ j t = 0
  · simpa [tripleWeight, hχ] using zero_le_one.trans (hw (2 * r j))
  · have hs := (s.support j).2.1 (subset_closure (show t ∈ Function.support (s.χ j) from hχ))
    calc
      tripleWeight s w j t ≤ w t * 1 :=
        mul_le_mul_of_nonneg_left (switch_sq_le_one s ht j) (zero_le_one.trans (hw t))
      _ ≤ w (2 * r j) := by simpa only [mul_one] using hm hs.2

private def weightRoot (s : Schedule) (w : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (Real.sqrt (tripleWeight s w j t) : ℂ)

private theorem weightRoot_norm_le (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖weightRoot s w j t‖ ≤ Real.sqrt (w (2 * r j)) := by
  rw [weightRoot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (tripleWeight_le s w hm hw j ht)

private theorem weightRoot_memLp {n : ℕ} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) :
    MemLp (fun k : Shell n => weightRoot s w j (Guard.A c k)) ∞ volume := by
  have hχ : Measurable (s.χ j) := ((s.support j).1 0).continuous.measurable
  have h : Measurable (weightRoot s w j) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (hm.measurable.mul (hχ.pow_const 2)))
  exact memLp_top_of_bound (h.comp (measurable_guardA c n)).aestronglyMeasurable
    (Real.sqrt (w (2 * r j)))
    (ae_of_all _ fun k => weightRoot_norm_le s w hm hw j (roundedEnergy_nonneg c k))

private def weightRootOp {n : ℕ} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((weightRoot_memLp c s w hm hw j).toLp (fun k : Shell n => weightRoot s w j (Guard.A c k)))

private theorem weightRootOp_apply_ae {n : ℕ} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) (f : GuardShellL2 n) :
    (weightRootOp c s w hm hw j f : Shell n → ℂ) =ᵐ[volume]
      fun k => weightRoot s w j (Guard.A c k) * f k := by
  have h := weightRoot_memLp (n := n) c s w hm hw j
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp _) f).trans
    (h.coeFn_toLp.mono fun k hk => by simp only [ContinuousLinearMap.mul_apply', hk])

private theorem weightRootOp_norm_le {n : ℕ} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) :
    ‖weightRootOp (n := n) c s w hm hw j‖ ≤ Real.sqrt (w (2 * r j)) := by
  let h := weightRoot_memLp (n := n) c s w hm hw j
  apply (ContinuousLinearMap.le_opNorm _ (h.toLp _)).trans
  refine (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.norm_holderL_le (ContinuousLinearMap.mul ℂ ℂ)).trans
      (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)) (norm_nonneg _)).trans ?_
  rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top h.aestronglyMeasurable]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)).trans_eq
  · exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  · exact ae_of_all _ fun k => weightRoot_norm_le s w hm hw j (roundedEnergy_nonneg c k)

private theorem weightRootOp_adjoint {n : ℕ} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (hm : Monotone w) (hw : ∀ t, 1 ≤ w t) (j : ℕ) :
    (weightRootOp (n := n) c s w hm hw j).adjoint = weightRootOp c s w hm hw j := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightRootOp_apply_ae c s w hm hw j f,
    weightRootOp_apply_ae c s w hm hw j g] with k hf hg
  change ⟪(weightRootOp c s w hm hw j f) k, g k⟫_ℂ =
    ⟪f k, (weightRootOp c s w hm hw j g) k⟫_ℂ
  rw [hf, hg]
  simp [weightRoot, mul_assoc, mul_left_comm, mul_comm]

variable (n : ℕ) (c : Constants) (s : Schedule) (w : ℝ → ℝ)
  (hw : Monotone w ∧ (∀ t, 1 ≤ w t) ∧ Tendsto w atTop atTop ∧ QG.ScalarModel.subpower atTop id w 0)

/-- One weighted Haar term on the volume L² space of a fixed shell and spin component. -/
def guardWeightedTriplesTerm (j : ℕ) (l : Spins n) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  let S := weightRootOp c s w hw.1 hw.2.1 j
  S.adjoint ∘L guardTriplesHaarOp n c j l ∘L S

theorem guardWeightedTriplesTerm_norm_le (j : ℕ) (l : Spins n) :
    ‖guardWeightedTriplesTerm n c s w hw j l‖ ≤
      w (2 * r j) * (Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6 := by
  let S : GuardShellL2 n →L[ℂ] GuardShellL2 n := weightRootOp c s w hw.1 hw.2.1 j
  let T := guardTriplesHaarOp n c j l
  let _ := frameMeasure_frames.1
  have hT : ‖T‖ ≤ (Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6 :=
    guardTriplesOp_norm_le n c frameMeasure j l
  have hS : ‖S‖ ≤ Real.sqrt (w (2 * r j)) := weightRootOp_norm_le c s w hw.1 hw.2.1 j
  have hAdj : S.adjoint = S := weightRootOp_adjoint c s w hw.1 hw.2.1 j
  change ‖S.adjoint ∘L T ∘L S‖ ≤ _
  rw [hAdj]
  calc
    _ ≤ ‖S‖ * ‖T ∘L S‖ := S.opNorm_comp_le _
    _ ≤ ‖S‖ * (‖T‖ * ‖S‖) := mul_le_mul_of_nonneg_left (T.opNorm_comp_le S) (norm_nonneg _)
    _ ≤ Real.sqrt (w (2 * r j)) *
        ((Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6 * Real.sqrt (w (2 * r j))) := by gcongr
    _ = _ := by
      calc
        _ = (Real.sqrt (w (2 * r j)))^2 * ((Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6) := by ring
        _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans (hw.2.1 _)), mul_div_assoc]

theorem guardWeightedTriplesTerm_positive (j : ℕ) (l : Spins n) :
    (guardWeightedTriplesTerm n c s w hw j l).IsPositive := by
  let _ := frameMeasure_frames.1
  exact (guardTriplesOp_positive n c frameMeasure j l).adjoint_conj _

theorem guardWeightedTriplesTerm_apply_toLp_ae (j : ℕ) (l : Spins n) (v : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    (guardWeightedTriplesTerm n c s w hw j l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => (w (Guard.A c k) * (s.χ j (Guard.A c k))^2 : ℝ) *
        Guard.triples c frameMeasure j v k l := by
  let S : GuardShellL2 n →L[ℂ] GuardShellL2 n := weightRootOp c s w hw.1 hw.2.1 j
  let T := guardTriplesHaarOp n c j l
  let f := hv.toLp (fun k => v k l)
  let u : Sector n := fun k σ => weightRoot s w j (Guard.A c k) * v k σ
  have hS : (S f : Shell n → ℂ) =ᵐ[volume] fun k => u k l :=
    (weightRootOp_apply_ae c s w hw.1 hw.2.1 j f).trans
      (hv.coeFn_toLp.mono fun k hk => congrArg (weightRoot s w j (Guard.A c k) * ·) hk)
  have hu : MemLp (fun k => u k l) 2 volume := (Lp.memLp (S f)).ae_eq hS
  have hf : S f = hu.toLp (fun k => u k l) :=
    Lp.ext (hS.trans hu.coeFn_toLp.symm)
  have hAdj : S.adjoint = S := weightRootOp_adjoint c s w hw.1 hw.2.1 j
  change (S.adjoint (T (S f)) : Shell n → ℂ) =ᵐ[volume] _
  rw [hAdj, hf]
  have hT := guardTriplesHaarOp_apply_toLp_ae c j l u hu
  filter_upwards [weightRootOp_apply_ae c s w hw.1 hw.2.1 j (T (hu.toLp _)), hT] with k hs ht
  change (S (T (hu.toLp _))) k = _
  change (T (hu.toLp _)) k = Guard.triples c frameMeasure j u k l at ht
  have hc : Guard.triples c frameMeasure j u k l =
      weightRoot s w j (Guard.A c k) * Guard.triples c frameMeasure j v k l :=
    guardJointTriples_mul c s (fun data _ _ _ => weightRoot s w j data.1) frameMeasure j v k l
  rw [hs, ht, hc, ← mul_assoc, ← pow_two]
  change ((Real.sqrt (tripleWeight s w j (Guard.A c k)) : ℂ)^2) *
    Guard.triples c frameMeasure j v k l = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (tripleWeight_nonneg s w hw.2.1 j _)]
  rfl

private theorem tendsto_dyadicScale : Tendsto r atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

include hw in
theorem guardWeightedTriples_bound_summable :
    Summable (fun j => w (2 * r j) * (Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6) := by
  let N : ℝ := Fintype.card (Fin 3 ↪ Fin n)
  have hg : Summable (fun j : ℕ => (2 * N) * ((2 ^ 5 : ℝ)⁻¹)^j) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(2 ^ 5 : ℝ)⁻¹| < 1)).mul_left (2 * N)
  refine hg.of_norm_bounded_eventually_nat ?_
  have harg : Tendsto (fun j => 2 * r j) atTop atTop :=
    tendsto_dyadicScale.const_mul_atTop (by norm_num)
  filter_upwards [harg.eventually (hw.2.2.2 1 (by norm_num))] with j hj
  have hj' : w (2 * r j) ≤ 2 * r j := by
    simpa only [id_eq, zero_add, Real.rpow_one, abs_of_nonneg (zero_le_one.trans (hw.2.1 _))] using hj
  have hr : 0 < r j := by unfold r; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  change ‖w (2 * r j) * N / (r j)^6‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans (hw.2.1 _)) hN)
    (pow_nonneg hr.le _))]
  calc
    _ ≤ 2 * r j * N / (r j)^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hN) (pow_nonneg hr.le _)
    _ = (2 * N) / (r j)^5 := by field_simp [hr.ne']
    _ = _ := by
      have hp : (r j)^5 = (2^5 : ℝ)^j := by
        rw [r, ← pow_mul, ← pow_mul, Nat.mul_comm j 5]
      rw [hp, div_eq_mul_inv, inv_pow]

theorem guardWeightedTriplesTerm_norm_summable (l : Spins n) :
    Summable (fun j => ‖guardWeightedTriplesTerm n c s w hw j l‖) :=
  (guardWeightedTriples_bound_summable n w hw).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => guardWeightedTriplesTerm_norm_le n c s w hw j l)

/-- The operator-norm sum on the volume L² space of one fixed shell and spin component. -/
def guardWeightedTriplesOp (l : Spins n) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  ∑' j, guardWeightedTriplesTerm n c s w hw j l

theorem guardWeightedTriplesOp_hasSum (l : Spins n) :
    HasSum (fun j => guardWeightedTriplesTerm n c s w hw j l)
      (guardWeightedTriplesOp n c s w hw l) :=
  (guardWeightedTriplesTerm_norm_summable n c s w hw l).of_norm.hasSum

theorem guardWeightedTriplesOp_norm_le (l : Spins n) :
    ‖guardWeightedTriplesOp n c s w hw l‖ ≤
      ∑' j, w (2 * r j) * (Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6 := by
  exact (norm_tsum_le_tsum_norm (guardWeightedTriplesTerm_norm_summable n c s w hw l)).trans
    ((guardWeightedTriplesTerm_norm_summable n c s w hw l).tsum_le_tsum
      (fun j => guardWeightedTriplesTerm_norm_le n c s w hw j l)
      (guardWeightedTriples_bound_summable n w hw))

theorem guardWeightedTriplesOp_positive (l : Spins n) :
    (guardWeightedTriplesOp n c s w hw l).IsPositive := by
  let term := fun j => guardWeightedTriplesTerm n c s w hw j l
  let P := fun b => ∑ j ∈ Finset.range b, term j
  let T := guardWeightedTriplesOp n c s w hw l
  have hp (b : ℕ) : (P b).IsPositive := ContinuousLinearMap.isPositive_sum _
    (fun j _ => guardWeightedTriplesTerm_positive n c s w hw j l)
  apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
  intro f
  have hP : Tendsto P atTop (𝓝 T) := (guardWeightedTriplesOp_hasSum n c s w hw l).tendsto_sum_nat
  have he : Continuous (fun A : GuardShellL2 n →L[ℂ] GuardShellL2 n => ⟪A f, f⟫_ℂ) := by
    fun_prop
  have h := he.continuousAt.tendsto.comp hP
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  have hp' (b : ℕ) := (ContinuousLinearMap.isPositive_iff_complex (P b)).mp (hp b) f
  refine ⟨tendsto_nhds_unique ?_ h, ge_of_tendsto' hre (fun b => (hp' b).2)⟩
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).congr (fun b => (hp' b).1)

theorem guardWeightedTriplesOp_selfAdjoint (l : Spins n) :
    IsSelfAdjoint (guardWeightedTriplesOp n c s w hw l) :=
  (guardWeightedTriplesOp_positive n c s w hw l).isSelfAdjoint

private theorem switch_eventually_zero (s : Schedule) (t : ℝ) :
    ∀ᶠ j in atTop, s.χ j t = 0 := by
  filter_upwards [tendsto_dyadicScale.eventually_gt_atTop (2 * t)] with j hj
  by_contra hn
  have hs := (s.support j).2.1 (subset_closure (show t ∈ Function.support (s.χ j) from hn))
  have hlo : r j / 2 ≤ t := hs.1
  linarith

/-- For each L² representative, the shell operator is the prescribed pointwise series a.e.
The finitely many active terms may depend on the shell point. -/
theorem guardWeightedTriplesOp_hasSum_ae (l : Spins n) (v : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)),
      HasSum (fun j => (w (Guard.A c k) * (s.χ j (Guard.A c k))^2 : ℝ) *
        Guard.triples c frameMeasure j v k l)
        (guardWeightedTriplesOp n c s w hw l (hv.toLp (fun k => v k l)) k) := by
  let f := hv.toLp (fun k => v k l)
  let term := fun j => guardWeightedTriplesTerm n c s w hw j l
  let u := fun j => term j f
  let p := fun b => ∑ j ∈ Finset.range b, u j
  let T := guardWeightedTriplesOp n c s w hw l
  let g (k : Shell n) (j : ℕ) : ℂ :=
    (w (Guard.A c k) * (s.χ j (Guard.A c k))^2 : ℝ) * Guard.triples c frameMeasure j v k l
  have hp : Tendsto p atTop (𝓝 (T f)) := by
    have ht : Tendsto (fun b => ∑ j ∈ Finset.range b, term j) atTop (𝓝 T) :=
      (guardWeightedTriplesOp_hasSum n c s w hw l).tendsto_sum_nat
    simpa only [p, u, Function.comp_def, ContinuousLinearMap.apply_apply, sum_apply]
      using ((ContinuousLinearMap.apply ℂ (GuardShellL2 n) f).continuous.tendsto T).comp ht
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hpartial (b : ℕ) : (p b : Shell n → ℂ) =ᵐ[volume] fun k => ∑ j ∈ Finset.range b, g k j := by
    have he := eventuallyEq_sum (s := Finset.range b)
      (fun j _ => guardWeightedTriplesTerm_apply_toLp_ae n c s w hw j l v hv)
    exact (Lp.coeFn_finsetSum _ u).trans (he.mono fun k hk => by simpa only [g, Finset.sum_apply] using hk)
  filter_upwards [hlim, ae_all_iff.mpr hpartial] with k hk hpk
  obtain ⟨B, hB⟩ := eventually_atTop.mp (switch_eventually_zero s (Guard.A c k))
  have hsum : HasSum (g k) (∑ j ∈ Finset.range B, g k j) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    have hbj : B ≤ j := Nat.le_of_not_gt fun hlt => hj (Finset.mem_range.mpr hlt)
    simp [g, hB j hbj]
  have hco : Tendsto (fun b => ∑ j ∈ Finset.range (ns b), g k j) atTop
      (𝓝 (∑ j ∈ Finset.range B, g k j)) := hsum.tendsto_sum_nat.comp hns.tendsto_atTop
  change HasSum (g k) (T f k)
  exact (tendsto_nhds_unique hco (hk.congr fun b => hpk (ns b))) ▸ hsum

end QG.Scalar.Fields
