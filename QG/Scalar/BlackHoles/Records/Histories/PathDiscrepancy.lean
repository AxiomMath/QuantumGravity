import QG.Scalar.BlackHoles.Records.Histories.PathSums
import QG.Scalar.BlackHoles.Records.Histories.ContactMoment
import QG.Scalar.BlackHoles.Records.Histories.Events

/-! A weighted discrepancy recursion on the actual finite driven histories.
At each depth, the redundant continuations are counted with their exact
multiplicity.  The bound tracks only paths whose level remains above a floor. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

def pathMass (z : Draw t) (π : Path t) (m : ℕ) (v : ℕ → ℂ) : ℝ :=
  (pathPair t z π m v v).re

def pathLaw (π : Path t) (m : ℕ) : ℝ :=
  ∏ u : t.Port, if u.val < m then contactLaw t u (prior t π u.val) (π u).val else 1

def continuationCount (m : ℕ) : ℝ :=
  (s₀ + 1 : ℝ) ^ (t.slots * t.rounds - m)

private theorem continuationCount_pos (m : ℕ) : 0 < continuationCount t m := by
  unfold continuationCount
  positivity

private theorem continuationCount_succ (u : t.Port) :
    continuationCount t u.val = (s₀+1) * continuationCount t (u.val+1) := by
  have he : t.slots * t.rounds - u.val = t.slots * t.rounds - (u.val+1) + 1 := by
    have := u.isLt
    omega
  unfold continuationCount
  rw [he, pow_succ, mul_comm]

theorem pathMass_nonneg (z : Draw t) (π : Path t) (m : ℕ) (v : ℕ → ℂ) :
    0 ≤ pathMass t z π m v := by
  simp only [pathMass, pathPair, levelPair, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem pathLaw_full (π : Path t) :
    pathLaw t π (t.slots * t.rounds) = Driven.probability t π := by
  simp only [pathLaw, Driven.probability, Fin.isLt, ite_true]

private theorem pathLaw_succ (π : Path t) (u : t.Port) :
    pathLaw t π (u.val+1) = pathLaw t π u.val * contactLaw t u (prior t π u.val) (π u).val := by
  let c (j : t.Port) := contactLaw t j (prior t π j.val) (π j).val
  have h (j : t.Port) :
      (if j.val < u.val+1 then c j else 1) =
        (if j.val < u.val then c j else 1) * (if j = u then c u else 1) := by
    by_cases hj : j = u
    · subst j
      simp
    · have hne : j.val ≠ u.val := fun h => hj (Fin.ext h)
      simp only [ite_eq_right hj, mul_one, show j.val < u.val+1 ↔ j.val < u.val by omega]
  change (∏ j, if j.val < u.val+1 then c j else 1) =
    (∏ j, if j.val < u.val then c j else 1) * c u
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem pathLaw_shift (π : Path t) (u : t.Port) (k : Fin (s₀+1)) :
    pathLaw t (π + Pi.single u k) u.val = pathLaw t π u.val := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < u.val
  · rw [ite_eq_left hj, ite_eq_left hj, prior_single t π u k hj.le,
      Pi.add_apply, Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
  · simp [hj]

private theorem pathVector_shift (z : Draw t) (π : Path t) (u : t.Port)
    (k : Fin (s₀+1)) (v : ℕ → ℂ) :
    pathVector t z (π + Pi.single u k) u.val v = pathVector t z π u.val v := by
  refine pathVector_congr t v u.isLt.le (fun _ _ => rfl) (fun j hj => ?_)
  rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]

private theorem pathMass_sum_step (hR : 0 < R) (z : Draw t) (u : t.Port) (v : ℕ → ℂ) :
    (s₀+1 : ℝ) * (∑ π, pathMass t z π (u.val+1) v) = ∑ π, pathMass t z π u.val v := by
  have h := congrArg Complex.re (pathPair_sum_step t hR z u v v)
  simpa [pathMass, Complex.mul_re, Complex.re_sum] using h

private theorem pathMass_sum (hR : 0 < R) (z : Draw t) (v : ℕ → ℂ)
    (hv : levelPair d R s₀ v v = 1) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ π, pathMass t z π m v) = continuationCount t m := by
  induction m with
  | zero => simp [pathMass, pathPair_zero, hv, continuationCount, Driven.Path, Driven.Schedule.Port]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    apply mul_left_cancel₀ (by positivity : (s₀+1 : ℝ) ≠ 0)
    change (s₀+1 : ℝ) * (∑ π, pathMass t z π (u.val+1) v) =
      (s₀+1 : ℝ) * continuationCount t (u.val+1)
    rw [pathMass_sum_step t hR, ← continuationCount_succ, ih (Nat.le_of_succ_le hm)]

private def quantumStepProbability (z : Draw t) (u : t.Port) (s : ℕ)
    (v : ℕ → ℂ) (k : Fin (s₀+1)) : ℝ :=
  (levelPair d R (s-k.val*t.freq u) (stepVector t u z s k.val v)
    (stepVector t u z s k.val v)).re

private theorem pathMass_shift_succ (z : Draw t) (π : Path t) (u : t.Port)
    (k : Fin (s₀+1)) (v : ℕ → ℂ) :
    pathMass t z (π + Pi.single u k) (u.val+1) v =
      quantumStepProbability t z u (prior t π u.val) (pathVector t z π u.val v) (π u + k) := by
  unfold pathMass
  rw [pathPair_succ, pathVector_shift, prior_single t π u k le_rfl, Pi.add_apply, Pi.single_eq_same]
  rfl

/-- The l¹ discrepancy restricted to the levels at or above the specified floor. -/
def historyDiscrepancy (z : Draw t) (v : ℕ → ℂ) (m floor : ℕ) : ℝ :=
  (∑ π : Path t, if floor ≤ prior t π m then |pathMass t z π m v - pathLaw t π m|
    else 0) / continuationCount t m

/-- The conditional one-step discrepancies are weighted by the actual incoming masses.
This expression uses unnormalized incoming vectors, including the zero branch. -/
def historyLayerError (z : Draw t) (v : ℕ → ℂ) (u : t.Port) (floor : ℕ) : ℝ :=
  (∑ π : Path t, if floor ≤ prior t π u.val then
    ∑ k : Fin (s₀+1), |quantumStepProbability t z u (prior t π u.val) (pathVector t z π u.val v) k -
      pathMass t z π u.val v * contactLaw t u (prior t π u.val) k.val|
    else 0) / continuationCount t u.val

theorem historyDiscrepancy_nonneg (z : Draw t) (v : ℕ → ℂ) (m floor : ℕ) :
    0 ≤ historyDiscrepancy t z v m floor := by
  apply div_nonneg (Finset.sum_nonneg fun π _ => ?_) (continuationCount_pos t m).le
  split_ifs
  · exact abs_nonneg _
  · rfl

theorem historyDiscrepancy_zero (z : Draw t) (v : ℕ → ℂ)
    (hv : levelPair d R s₀ v v = 1) (floor : ℕ) : historyDiscrepancy t z v 0 floor = 0 := by
  simp [historyDiscrepancy, pathMass, pathPair_zero, hv, pathLaw]

private def historyLeafError (z : Draw t) (v : ℕ → ℂ) (floor m : ℕ) (π : Path t) :=
  if floor ≤ prior t π m then |pathMass t z π m v - pathLaw t π m| else 0

private def historyPortError (z : Draw t) (v : ℕ → ℂ) (u : t.Port) (floor : ℕ) (π : Path t) :=
  if floor ≤ prior t π u.val then
    ∑ k : Fin (s₀+1), |quantumStepProbability t z u (prior t π u.val) (pathVector t z π u.val v) k -
      pathMass t z π u.val v * contactLaw t u (prior t π u.val) k.val|
  else 0

set_option maxHeartbeats 350000 in
private theorem historyLeafError_sum (hR : 0 < R) (z : Draw t) (v : ℕ → ℂ)
    (u : t.Port) (floor : ℕ) (π : Path t) :
    (∑ k : Fin (s₀+1), historyLeafError t z v floor (u.val+1) (π+Pi.single u k)) ≤
      historyLeafError t z v floor u.val π + historyPortError t z v u floor π := by
  let c (k : Fin (s₀+1)) := contactLaw t u (prior t π u.val) k.val
  let a := pathMass t z π u.val v
  let b := pathLaw t π u.val
  let q := quantumStepProbability t z u (prior t π u.val) (pathVector t z π u.val v)
  have hmajor (k : Fin (s₀+1)) :
      historyLeafError t z v floor (u.val+1) (π+Pi.single u k) ≤
        if floor ≤ prior t π u.val then |a-b| * c (π u+k) + |q (π u+k) - a*c (π u+k)| else 0 := by
    have hp := prior_single t π u k le_rfl
    by_cases hf : floor ≤ prior t (π + Pi.single u k) (u.val+1)
    · have hfp := hf.trans ((prior_antitone t _ (Nat.le_succ u.val)).trans_eq hp)
      have hb := pathLaw_succ t (π + Pi.single u k) u
      rw [pathLaw_shift, hp, Pi.add_apply, Pi.single_eq_same] at hb
      rw [show historyLeafError t z v floor (u.val+1) (π+Pi.single u k) =
        |pathMass t z (π+Pi.single u k) (u.val+1) v - pathLaw t (π+Pi.single u k) (u.val+1)|
        from ite_eq_left hf, pathMass_shift_succ, hb, ite_eq_left hfp]
      change |q (π u+k) - b * c (π u+k)| ≤ _
      refine (abs_sub_le _ (a * c (π u+k)) _).trans_eq ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (contactLaw_nonneg t hR u _ _), add_comm]
    · simp only [historyLeafError, ite_eq_right hf]
      split_ifs
      · exact add_nonneg (mul_nonneg (abs_nonneg _) (contactLaw_nonneg t hR u _ _)) (abs_nonneg _)
      · rfl
  refine (Finset.sum_le_sum fun k _ => hmajor k).trans_eq ?_
  by_cases hf : floor ≤ prior t π u.val
  · simp only [ite_eq_left hf, historyLeafError, historyPortError]
    have hs := Equiv.sum_comp (Equiv.addLeft (π u)) (fun k => |a-b| * c k + |q k - a*c k|)
    change (∑ k : Fin (s₀+1), (|a-b| * c (π u+k) + |q (π u+k)-a*c (π u+k)|)) =
      ∑ k : Fin (s₀+1), (|a-b| * c k + |q k - a*c k|) at hs
    change (∑ k : Fin (s₀+1), (|a-b| * c (π u+k) + |q (π u+k)-a*c (π u+k)|)) =
      |a-b| + ∑ k : Fin (s₀+1), |q k - a*c k|
    rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum,
      show (∑ k, c k) = 1 from contactLaw_sum t hR u (Nat.sub_le _ _), mul_one]
  · simp [hf, historyLeafError, historyPortError]

set_option maxHeartbeats 500000 in
/-- One step of telescoping with true prefixes and numerical suffixes.
Only branches at or above the floor enter the sum. -/
theorem historyDiscrepancy_succ (hR : 0 < R) (z : Draw t) (v : ℕ → ℂ)
    (u : t.Port) (floor : ℕ) :
    historyDiscrepancy t z v (u.val+1) floor ≤
      historyDiscrepancy t z v u.val floor + historyLayerError t z v u floor := by
  have hsum (k : Fin (s₀+1)) :
      (∑ π : Path t, historyLeafError t z v floor (u.val+1) (π+Pi.single u k)) = ∑ π : Path t, historyLeafError t z v floor (u.val+1) π :=
    Equiv.sum_comp (Equiv.addRight (Pi.single u k : Path t)) _
  have he : (s₀+1 : ℝ) * (∑ π : Path t, historyLeafError t z v floor (u.val+1) π) ≤
      ∑ π : Path t, (historyLeafError t z v floor u.val π + historyPortError t z v u floor π) := calc
    _ = ∑ _ : Fin (s₀+1), ∑ π : Path t, historyLeafError t z v floor (u.val+1) π := by simp
    _ = ∑ k : Fin (s₀+1), ∑ π : Path t, historyLeafError t z v floor (u.val+1) (π+Pi.single u k) := by
      exact Finset.sum_congr rfl fun k _ => (hsum k).symm
    _ = ∑ π : Path t, ∑ k : Fin (s₀+1), historyLeafError t z v floor (u.val+1) (π+Pi.single u k) := by
      exact Finset.sum_comm (f := fun k π =>
        historyLeafError t z v floor (u.val+1) (π + Pi.single u k))
    _ ≤ _ := Finset.sum_le_sum fun π _ => historyLeafError_sum t hR z v u floor π
  change (∑ π, historyLeafError t z v floor (u.val+1) π) / continuationCount t (u.val+1) ≤
    (∑ π, historyLeafError t z v floor u.val π) / continuationCount t u.val +
      (∑ π, historyPortError t z v u floor π) / continuationCount t u.val
  rw [← add_div, ← Finset.sum_add_distrib, continuationCount_succ]
  have hp := continuationCount_pos t (u.val+1)
  apply (div_le_div_iff₀ hp (mul_pos (by positivity) hp)).2
  rw [← mul_assoc, mul_comm (∑ π, historyLeafError t z v floor (u.val+1) π) (s₀+1)]
  exact mul_le_mul_of_nonneg_right he hp.le

def realAverage {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (uniformAverage fun z => (f z : ℂ)).re

private theorem uniformAverage_ofReal {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    uniformAverage (fun z => (f z : ℂ)) = (realAverage f : ℂ) := by
  unfold realAverage uniformAverage
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem realAverage_formula {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    realAverage f = (∑ z, f z) / (Fintype.card Ω : ℝ) := by
  unfold realAverage uniformAverage
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [div_eq_inv_mul]

private theorem realAverage_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ z, f z ≤ g z) : realAverage f ≤ realAverage g := by
  simp only [realAverage_formula]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (by positivity)

private theorem realAverage_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    realAverage (fun _ : Ω => c) = c := by
  rw [realAverage_formula, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card Ω : ℝ) ≠ 0)]

private theorem realAverage_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι] (f : Ω → ι → ℝ) :
    realAverage (fun z => ∑ j, f z j) = ∑ j, realAverage (fun z => f z j) := by
  simp only [realAverage_formula, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem realAverage_mul_left {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    realAverage (fun z => c * f z) = c * realAverage f := by
  simp only [realAverage_formula, ← Finset.mul_sum, mul_div_assoc]

private theorem realAverage_div {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    realAverage (fun z => f z / c) = realAverage f / c := by
  simp only [realAverage_formula, ← Finset.sum_div, div_right_comm]

private theorem realAverage_resample_first {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Nonempty α] (u : ι) (f : (ι → α × β) → ℝ) :
    realAverage f = realAverage (fun z : ι → α × β =>
      realAverage (fun a : α => f (Function.update z u (a,(z u).2)))) := by
  unfold realAverage
  rw [uniformAverage_resample_first u]
  simp only [uniformAverage_ofReal, Complex.ofReal_re]

theorem pathLaw_nonneg (hR : 0 < R) (π : Path t) (m : ℕ) : 0 ≤ pathLaw t π m := by
  exact Finset.prod_nonneg fun u _ => by
    split_ifs
    · exact contactLaw_nonneg t hR u _ _
    · exact zero_le_one

/-- The numerical path prefixes have the same continuation multiplicities
and normalization as the quantum path prefixes. -/
theorem pathLaw_sum (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ π, pathLaw t π m) = continuationCount t m := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let v (j : ℕ) : ℂ := if j = 0 then 1 else 0
  have hv : levelPair d R s₀ v v = 1 := by
    unfold levelPair
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (dim_pos d R s₀))]
    · simp [v]
    · intro b _ hb
      simp [v, hb]
  have h (π : Path t) : realAverage (fun z => pathMass t z π m v) = pathLaw t π m := by
    have he (z : Draw t) : (pathMass t z π m v : ℂ) = pathPair t z π m v v := by
      unfold pathMass pathPair levelPair
      simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_sum]
    unfold realAverage
    simp only [he, pathPair_moment t hR π v v hm, hv, mul_one, pathLaw]
    have hf (u : t.Port) :
        (if u.val < m then (contactLaw t u (prior t π u.val) (π u).val : ℂ) else 1) =
        ((if u.val < m then contactLaw t u (prior t π u.val) (π u).val else 1 : ℝ) : ℂ) := by
      by_cases hu : u.val < m <;> simp [hu]
    simp only [hf, ← Complex.ofReal_prod, Complex.ofReal_re]
  simp_rw [← h]
  rw [← realAverage_sum]
  simp only [pathMass_sum t hR _ v hv hm, realAverage_const]

private theorem historyPortError_conditional (hR : 0 < R) (z : Draw t) (v : ℕ → ℂ)
    (u : t.Port) (floor : ℕ) (π : Path t) :
    realAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      historyPortError t (Function.update z u (a,(z u).2)) v u floor π ^ 2) ≤
      pathMass t z π u.val v ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) := by
  let s := prior t π u.val
  let w := pathVector t z π u.val v
  let m := pathMass t z π u.val v
  let Z := fun a : Fin 3 → Fin 4 → Fin t.modulus => Function.update z u (a, (z u).2)
  have hV (a) : pathVector t (Z a) π u.val v = w := by
    refine pathVector_congr t v u.isLt.le (fun j hj => ?_) (fun _ _ => rfl)
    exact Function.update_of_ne (ne_of_lt (show j < u from hj)) _ _
  change realAverage (fun a => historyPortError t (Z a) v u floor π ^ 2) ≤
    m ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ))
  by_cases hf : floor ≤ s
  · let e a (k : Fin (s₀ + 1)) :=
      quantumStepProbability t (Z a) u s w k - m * contactLaw t u s k.val
    have herr (a) : historyPortError t (Z a) v u floor π = ∑ k, |e a k| := by
      simp only [historyPortError, show floor ≤ prior t π u.val from hf, ite_true,
        pathMass, pathPair, hV]
      rfl
    have hcs (a) : (∑ k, |e a k|) ^ 2 ≤ (s₀+1 : ℝ) * ∑ k, e a k ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin (s₀+1) => (1 : ℝ)) (fun k => |e a k|)
    have hs : s ≤ s₀ := Nat.sub_le _ _
    have hvariance (k : Fin (s₀+1)) :
        realAverage (fun a => e a k ^ 2) ≤ m ^ 2 * (2 * contactLaw t u s k.val / (D d R s : ℝ)) := by
      have h := stepVector_probability_variance_unnormalized t hR u z hs k.val w
      simp only [e, quantumStepProbability, realAverage, m, pathMass, pathPair, s, w, Z]
      simpa only [mul_comm ((levelPair d R (prior t π u.val) (pathVector t z π u.val v)
        (pathVector t z π u.val v)).re)] using h
    calc
      _ = realAverage (fun a => (∑ k, |e a k|) ^ 2) := by simp only [herr]
      _ ≤ realAverage (fun a => (s₀+1 : ℝ) * ∑ k, e a k ^ 2) := realAverage_mono hcs
      _ = (s₀+1 : ℝ) * ∑ k, realAverage (fun a => e a k ^ 2) := by
        rw [realAverage_mul_left, realAverage_sum]
      _ ≤ (s₀+1 : ℝ) * ∑ k : Fin (s₀+1),
          m ^ 2 * (2 * contactLaw t u s k.val / (D d R s : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hvariance k) (by positivity)
      _ = m ^ 2 * (2 * (s₀ + 1) / (D d R s : ℝ)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_div, contactLaw_sum t hR u hs, mul_one]
        ring
      _ ≤ _ := by
        gcongr
        · exact_mod_cast (dim_pos d R floor)
        · exact_mod_cast (dimension_mono d hR hf)
  · have hz (a) : historyPortError t (Z a) v u floor π = 0 := by
      exact ite_eq_right hf
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), realAverage_formula, Finset.sum_const_zero, zero_div]
    positivity

private theorem historyPortError_nonneg (z : Draw t) (v : ℕ → ℂ) (u : t.Port)
    (floor : ℕ) (π : Path t) : 0 ≤ historyPortError t z v u floor π := by
  unfold historyPortError
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · rfl

private theorem historyPortError_zero_of_mass_zero (hR : 0 < R) (z : Draw t) (v : ℕ → ℂ)
    (u : t.Port) (floor : ℕ) (π : Path t) (hm : pathMass t z π u.val v = 0) :
    historyPortError t z v u floor π = 0 := by
  let s := prior t π u.val
  let w := pathVector t z π u.val v
  have hsum : ∑ k : Fin (s₀+1), quantumStepProbability t z u s w k = 0 := by
    have h := congrArg Complex.re (stepVector_isometry t u z hR (Nat.sub_le _ _ : s ≤ s₀) w w)
    rw [Complex.re_sum] at h
    change (∑ k, quantumStepProbability t z u s w k) = pathMass t z π u.val v at h
    exact h.trans hm
  have hq (k : Fin (s₀+1)) : 0 ≤ quantumStepProbability t z u s w k := by
    simp only [quantumStepProbability, levelPair, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hzero (k : Fin (s₀+1)) : quantumStepProbability t z u s w k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp hsum k (Finset.mem_univ k)
  unfold historyPortError
  change (if floor ≤ s then ∑ k, |quantumStepProbability t z u s w k -
    pathMass t z π u.val v * contactLaw t u s k.val| else 0) = 0
  simp [hm, hzero]

set_option maxHeartbeats 450000 in
/-- One level of the actual history tree pays only for the expected squared
one-step error. The parent probabilities and vectors are fixed when the
current port's chirps are resampled. -/
theorem historyLayerError_secondMoment (hR : 0 < R) (v : ℕ → ℂ)
    (hv : levelPair d R s₀ v v = 1) (u : t.Port) (floor : ℕ) :
    realAverage (fun z => historyLayerError t z v u floor ^ 2) ≤
      2 * (s₀ + 1) / (D d R floor : ℝ) := by
  let K := 2 * (s₀ + 1 : ℝ) / (D d R floor : ℝ)
  let N := continuationCount t u.val
  have hN : 0 < N := continuationCount_pos t u.val
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  rw [realAverage_resample_first u]
  refine (realAverage_mono (g := fun _ => K) fun z => ?_).trans_eq (realAverage_const K)
  let Z (a : Fin 3 → Fin 4 → Fin t.modulus) := Function.update z u (a,(z u).2)
  change realAverage (fun a => historyLayerError t (Z a) v u floor ^ 2) ≤ K
  let m π := pathMass t z π u.val v
  let e a π := historyPortError t (Z a) v u floor π
  have hV (a) (π : Path t) : pathVector t (Z a) π u.val v = pathVector t z π u.val v := by
    refine pathVector_congr t v u.isLt.le (fun j hj => ?_) (fun _ _ => rfl)
    exact Function.update_of_ne (ne_of_lt (show j < u from hj)) _ _
  have hm (a) (π) : pathMass t (Z a) π u.val v = m π := by
    simp only [pathMass, pathPair, hV, m]
  have hm0 (π) : 0 ≤ m π := pathMass_nonneg t z π u.val v
  have hmSum : ∑ π, m π = N := pathMass_sum t hR z v hv u.isLt.le
  have he0 (a) (π) (h : m π = 0) : e a π = 0 :=
    historyPortError_zero_of_mass_zero t hR (Z a) v u floor π ((hm a π).trans h)
  have hcs (a) : (historyLayerError t (Z a) v u floor) ^ 2 ≤
      (∑ π, e a π ^ 2 / m π) / N := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := e a) (f := m) (g := fun π => e a π ^ 2 / m π)
      (fun π _ => hm0 π) (fun π _ => div_nonneg (sq_nonneg _) (hm0 π)) (fun π _ => by
        by_cases h : m π = 0
        · rw [h, he0 a π h]
          simp
        · rw [mul_div_cancel₀ _ h])
    rw [hmSum] at h
    change ((∑ π, e a π) / N) ^ 2 ≤ _
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN) hN]
    calc
      _ ≤ (N * ∑ π, e a π ^ 2 / m π) * N := mul_le_mul_of_nonneg_right h hN.le
      _ = _ := by rw [pow_two]; ac_rfl
  have hvar (π : Path t) : realAverage (fun a => e a π ^ 2 / m π) ≤ m π * K := by
    rw [realAverage_div]
    by_cases hp : m π = 0
    · simp [hp]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hm0 π) (Ne.symm hp))).2
      exact (historyPortError_conditional t hR z v u floor π).trans_eq (by dsimp [m, K]; ring)
  calc
    _ ≤ realAverage (fun a => (∑ π, e a π ^ 2 / m π) / N) := realAverage_mono hcs
    _ = (∑ π, realAverage (fun a => e a π ^ 2 / m π)) / N := by rw [realAverage_div, realAverage_sum]
    _ ≤ (∑ π, m π * K) / N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => hvar π) hN.le
    _ = K := by rw [← Finset.sum_mul, hmSum, mul_div_cancel_left₀ _ hN.ne']

/-- The L² norm for the uniform probability measure on a finite draw space. -/
def finiteRms {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 f : EuclideanSpace ℝ Ω)‖ / Real.sqrt (Fintype.card Ω : ℝ)

theorem finiteRms_sq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    finiteRms f ^ 2 = realAverage (fun x => f x ^ 2) := by
  rw [finiteRms, realAverage_formula, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem finiteRms_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : 0 ≤ finiteRms f :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem finiteRms_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (hf : ∀ z, 0 ≤ f z) (h : ∀ z, f z ≤ g z) : finiteRms f ≤ finiteRms g := by
  apply (sq_le_sq₀ (finiteRms_nonneg f) (finiteRms_nonneg g)).1
  rw [finiteRms_sq, finiteRms_sq]
  exact realAverage_mono fun z => pow_le_pow_left₀ (hf z) (h z) _

private theorem finiteRms_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finiteRms (fun z => f z + g z) ≤ finiteRms f + finiteRms g := by
  change ‖WithLp.toLp 2 (f + g)‖ / Real.sqrt (Fintype.card Ω : ℝ) ≤ _
  rw [WithLp.toLp_add, finiteRms, finiteRms, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- The path discrepancy estimate of Volume V `sp:V:tree` on every actual prefix and any
floor. The normalized input need only have unit mass on the initial level. -/
theorem historyDiscrepancy_rms (hR : 0 < R) (v : ℕ → ℂ) (hv : levelPair d R s₀ v v = 1)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    finiteRms (fun z => historyDiscrepancy t z v m floor) ≤
      m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ)) := by
  let K := 2 * (s₀ + 1 : ℝ) / (D d R floor : ℝ)
  have hK : 0 ≤ K := by positivity
  change finiteRms (fun z => historyDiscrepancy t z v m floor) ≤ (m : ℝ) * Real.sqrt K
  induction m with
  | zero =>
    simp only [historyDiscrepancy_zero t _ v hv floor, Nat.cast_zero, zero_mul]
    change ‖WithLp.toLp 2 (0 : Draw t → ℝ)‖ / _ ≤ 0
    rw [WithLp.toLp_zero, norm_zero, zero_div]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    have hlocal : finiteRms (fun z => historyLayerError t z v u floor) ≤ Real.sqrt K := by
      apply (sq_le_sq₀ (finiteRms_nonneg _) (Real.sqrt_nonneg _)).1
      rw [finiteRms_sq, Real.sq_sqrt hK]
      exact historyLayerError_secondMoment t hR v hv u floor
    calc
      _ ≤ finiteRms (fun z => historyDiscrepancy t z v m floor + historyLayerError t z v u floor) :=
        finiteRms_mono (fun z => historyDiscrepancy_nonneg t z v (m+1) floor)
          (fun z => historyDiscrepancy_succ t hR z v u floor)
      _ ≤ finiteRms (fun z => historyDiscrepancy t z v m floor) +
          finiteRms (fun z => historyLayerError t z v u floor) := finiteRms_add _ _
      _ ≤ (m : ℝ) * Real.sqrt K + Real.sqrt K :=
        add_le_add (ih (Nat.le_of_succ_le hm)) hlocal
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- A finite design failure bound for one prefix on the canonical draw. -/
theorem historyDiscrepancy_failure (hR : 0 < R) (v : ℕ → ℂ)
    (hv : levelPair d R s₀ v v = 1) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (floor : ℕ) {η : ℝ} (hη : 0 < η) :
    probabilityOf (fun z => η ≤ historyDiscrepancy t z v m floor) ≤
      ((m : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ))) / η ^ 2 := by
  have h := probabilityOf_abs_markov (fun z => historyDiscrepancy t z v m floor) hη
  simp only [abs_of_nonneg (historyDiscrepancy_nonneg t _ v m floor)] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg η))
  rw [← realAverage_formula, ← finiteRms_sq]
  refine (pow_le_pow_left₀ (finiteRms_nonneg _) (historyDiscrepancy_rms t hR v hv hm floor) _).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- One draw controls the histories in a prescribed list of inputs, and every
prefix through the given depth, with the sum of their finite failure bounds. -/
theorem historyDiscrepancy_simultaneous (hR : 0 < R) {I : Type} [Fintype I]
    (v : I → ℕ → ℂ) (hv : ∀ i, levelPair d R s₀ (v i) (v i) = 1)
    {n : ℕ} (hn : n ≤ t.slots * t.rounds) (floor : ℕ) {η : ℝ} (hη : 0 < η) :
    1 - (Fintype.card I : ℝ) * (n+1) *
      ((n : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / η ^ 2) ≤
        probabilityOf (fun z => ∀ i : I, ∀ m : Fin (n+1),
          historyDiscrepancy t z (v i) m.val floor < η) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let K := (n : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / η ^ 2
  let good (p : I × Fin (n+1)) (z : Draw t) := historyDiscrepancy t z (v p.1) p.2.val floor < η
  have h (p : I × Fin (n+1)) : probabilityOf (fun z => ¬ good p z) ≤ K := by
    have hp : p.2.val ≤ n := Nat.le_of_lt_succ p.2.isLt
    simpa only [good, not_lt] using
      (historyDiscrepancy_failure t hR (v p.1) (hv p.1) (hp.trans hn) floor hη).trans
        (by dsimp [K]; gcongr)
  have he := probabilityOf_forall_fintype_lower (Ω := Draw t) (ι := I × Fin (n+1))
    good (fun _ => K) h (ε := (Fintype.card I : ℝ) * (n+1) * K)
    (by simp [Fintype.card_prod, Nat.cast_mul])
  simpa only [good, Prod.forall, K] using he

end QG.Scalar.Records
