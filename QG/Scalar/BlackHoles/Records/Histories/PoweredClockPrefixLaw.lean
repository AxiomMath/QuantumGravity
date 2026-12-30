import QG.Scalar.BlackHoles.Records.Histories.PoweredClockDepletion
import QG.Scalar.BlackHoles.Records.Histories.HistoryTests
import QG.Witness.MatrixDerivative

/-! Weighted prefix tests of the loaded law on a single installed draw. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace ComplexOrder Matrix

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness

section Prefix

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem pathPair_weighted_sum_step (hR : 0 < R) (z : Draw t) (u : t.Port)
    (v w : ℕ → ℂ) (g : Path t → ℂ)
    (hg : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → g π = g π') :
    (s₀ + 1 : ℂ) * (∑ π, pathPair t z π (u.val + 1) v w * g π) =
      ∑ π, pathPair t z π u.val v w * g π := by
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hprefix (k : Fin (s₀ + 1)) (π : Path t) (j : t.Port) (hj : j.val < u.val) :
      shift k π j = π j := by
    change (π + Pi.single u k : Path t) j = π j
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
  calc
    _ = ∑ _ : Fin (s₀ + 1), ∑ π, pathPair t z π (u.val + 1) v w * g π := by simp
    _ = ∑ k, ∑ π, pathPair t z (shift k π) (u.val + 1) v w * g (shift k π) :=
      Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hs : prior t π u.val ≤ s₀ := Nat.sub_le _ _
      have hstep := stepVector_isometry t u z hR hs (pathVector t z π u.val v)
        (pathVector t z π u.val w)
      rw [← Equiv.sum_comp (Equiv.addLeft (π u))] at hstep
      simp_rw [hg _ _ (hprefix _ π), ← Finset.sum_mul]
      congr 1
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hstep
      rw [pathPair_succ, pathVector_congr t v u.isLt.le (fun _ _ => rfl) (hprefix k π),
        pathVector_congr t w u.isLt.le (fun _ _ => rfl) (hprefix k π),
        show shift k π = π + Pi.single u k from rfl,
        prior_single t π u k le_rfl, Pi.add_apply, Pi.single_eq_same]
      rfl

/-- Summing a prefix test over the full coherent law is the corresponding
prefix sum divided by the exact suffix multiplicity. -/
theorem pathPair_prefix_expectation (hR : 0 < R) (z : Draw t) (v w : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (g : Path t → ℂ)
    (hg : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → g π = g π') :
    (∑ π, pathPair t z π (t.slots * t.rounds) v w * g π) =
      (∑ π, pathPair t z π m v w * g π) / (continuationCount t m : ℂ) := by
  let T (j : ℕ) := ∑ π, pathPair t z π j v w * g π
  have hcount (j : ℕ) : (continuationCount t j : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < continuationCount t j by unfold continuationCount; positivity).ne'
  have hT (j : ℕ) (hj : j ≤ t.slots * t.rounds) (hmj : m ≤ j) :
      T j / (continuationCount t j : ℂ) = T m / (continuationCount t m : ℂ) := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hmj]
    | succ j ih =>
      by_cases he : m = j + 1
      · rw [he]
      · have hmj' : m ≤ j := by omega
        let u : t.Port := ⟨j, hj⟩
        have hstep : (s₀ + 1 : ℂ) * T (j + 1) = T j :=
          pathPair_weighted_sum_step t hR z u v w g
            (fun π π' h => hg π π' fun k hk => h k (hk.trans_le hmj'))
        have hc : (continuationCount t j : ℂ) = (s₀ + 1 : ℂ) * continuationCount t (j + 1) := by
          have he' : t.slots * t.rounds - j = t.slots * t.rounds - (j + 1) + 1 := by omega
          simp only [continuationCount, he', pow_succ, Complex.ofReal_mul,
            Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_pow]
          rw [mul_comm]
        calc
          _ = T j / (continuationCount t j : ℂ) := by
            apply (div_eq_div_iff (hcount _) (hcount _)).mpr
            rw [hc, ← hstep]
            ring
          _ = _ := ih (Nat.le_of_succ_le hj) hmj'
  simpa only [T, continuationCount, Nat.sub_self, pow_zero, Complex.ofReal_one, div_one]
    using hT (t.slots * t.rounds) le_rfl hm

end Prefix

section Loaded

open Canonical.BH.Driven (Plan)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J R : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} (Q : Plan M A i h d ε C δ)

private def clockInputColumn (a : Fin Q.load.old) (i : Fin (D d R Q.start)) (ρ : ℝ) : ℂ :=
  Q.load.coeff (ket (0 : Fin 3)) a i ρ

private def pointClockDensity (ρ : ℝ) : Matrix (Fin (D d R Q.start)) (Fin (D d R Q.start)) ℂ :=
  ∑ a : Fin Q.load.old, Matrix.vecMulVec (fun i => clockInputColumn Q a i ρ)
    (fun i => conj (clockInputColumn Q a i ρ))

/-- The same bare load and dial as the clock history law, with the old
register traced out and the offset integrated before the path experiment. -/
def poweredClockDensity : Matrix (Fin (D d R Q.start)) (Fin (D d R Q.start)) ℂ :=
  matrixIntegral (dialMeasure Q.dial) (pointClockDensity Q)

private theorem pointClockDensity_trace (ρ : ℝ) : (pointClockDensity Q ρ).trace = 1 := by
  simp only [pointClockDensity, Matrix.trace_sum, Matrix.trace_vecMulVec, dotProduct,
    clockInputColumn]
  rw [load_coeff_pair]
  rw [inner_self_eq_norm_sq_to_K]
  change (↑‖ket (0 : Fin 3)‖ : ℂ) ^ 2 = 1
  have hk : ‖ket (0 : Fin 3)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  rw [hk, Complex.ofReal_one, one_pow]

private theorem clockInputColumn_norm_le (a : Fin Q.load.old) (i : Fin (D d R Q.start))
    (ρ : ℝ) : ‖clockInputColumn Q a i ρ‖ ≤ 1 := by
  have he := congrArg Complex.re (pointClockDensity_trace Q ρ)
  simp only [pointClockDensity, Matrix.trace_sum, Matrix.trace_vecMulVec, dotProduct,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Complex.one_re] at he
  have ha := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ∑ j, ‖clockInputColumn Q a j ρ‖ ^ 2)
    (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hi := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => ‖clockInputColumn Q a j ρ‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [he] at ha
  nlinarith only [hi.trans ha, norm_nonneg (clockInputColumn Q a i ρ)]

private theorem clockInputColumn_continuous (a : Fin Q.load.old) (i : Fin (D d R Q.start)) :
    Continuous (clockInputColumn Q a i) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hphase (k : Fin Q.load.rem) : Continuous fun ρ => Q.load.phaseAt ρ (ket k) := by
    simp only [Canonical.BH.Driven.Load.phaseAt, sum_apply, smul_apply]
    exact continuous_finsetSum _ fun r _ =>
      (hcis.comp (continuous_id.mul continuous_const)).smul continuous_const
  unfold clockInputColumn Canonical.BH.Driven.Load.coeff
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.inner (Q.load.W.continuous.comp (hphase k))).mul continuous_const

private theorem pointClockDensity_integrable (i j : Fin (D d R Q.start)) :
    Integrable (fun ρ => pointClockDensity Q ρ i j) (dialMeasure Q.dial) := by
  let := dialMeasure_probability Q.dial ((zero_lt_one.trans A.floor).trans_le h)
  simp only [pointClockDensity, Matrix.sum_apply, Matrix.vecMulVec_apply]
  apply integrable_finsetSum
  intro a _
  apply Integrable.of_bound (C := 1)
  · exact ((clockInputColumn_continuous Q a i).mul
      (Complex.continuous_conj.comp (clockInputColumn_continuous Q a j))).aestronglyMeasurable
  · exact ae_of_all _ fun ρ => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right (clockInputColumn_norm_le Q a i ρ) (norm_nonneg _)).trans
        (by simpa only [one_mul] using clockInputColumn_norm_le Q a j ρ)

theorem poweredClockDensity_posSemidef : (poweredClockDensity Q).PosSemidef := by
  apply positiveIntegral (pointClockDensity_integrable Q)
  intro ρ
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _

theorem poweredClockDensity_trace : (poweredClockDensity Q).trace = 1 := by
  let := dialMeasure_probability Q.dial ((zero_lt_one.trans A.floor).trans_le h)
  change (∑ i, ∫ ρ, pointClockDensity Q ρ i i ∂dialMeasure Q.dial) = _
  rw [← integral_finsetSum _ (fun i _ => pointClockDensity_integrable Q i i)]
  change (∫ ρ, (pointClockDensity Q ρ).trace ∂dialMeasure Q.dial) = _
  simp only [pointClockDensity_trace, integral_const, probReal_univ, one_smul]

private theorem pointClockMass_as_pair (r : Q.Settings) (π : Path Q.timing)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (ρ : ℝ) :
    matrixHistoryMass Q.timing r π m (pointClockDensity Q ρ) =
      (∑ a : Fin Q.load.old, pathPair Q.timing r π m
        (inputColumn (fun i => clockInputColumn Q a i ρ))
        (inputColumn (fun i => clockInputColumn Q a i ρ))).re := by
  simp only [pointClockDensity, matrixHistoryMass, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact matrixHistoryMass_pure Q.timing r π hm _

private theorem pointClockMass_integral (r : Q.Settings) (π : Path Q.timing) (m : ℕ) :
    Integrable (fun ρ => matrixHistoryMass Q.timing r π m (pointClockDensity Q ρ))
        (dialMeasure Q.dial) ∧
      (∫ ρ, matrixHistoryMass Q.timing r π m (pointClockDensity Q ρ) ∂dialMeasure Q.dial) =
        matrixHistoryMass Q.timing r π m (poweredClockDensity Q) := by
  let K := prefixMatrix Q.timing r π m
  let H (i : Fin (D d R (prior Q.timing π m))) (a b : Fin (D d R Q.start)) (ρ : ℝ) :=
    K i a * pointClockDensity Q ρ a b * Kᴴ b i
  have hH (i : Fin (D d R (prior Q.timing π m))) (a b : Fin (D d R Q.start)) :
      Integrable (H i a b) (dialMeasure Q.dial) :=
    ((pointClockDensity_integrable Q a b).const_mul _).mul_const _
  have hG (i : Fin (D d R (prior Q.timing π m))) (b : Fin (D d R Q.start)) :
      Integrable (fun ρ => ∑ a, H i a b ρ) (dialMeasure Q.dial) :=
    integrable_finsetSum _ fun a _ => hH i a b
  have hF (i : Fin (D d R (prior Q.timing π m))) :
      Integrable (fun ρ => ∑ b, ∑ a, H i a b ρ) (dialMeasure Q.dial) :=
    integrable_finsetSum _ fun b _ => hG i b
  have hsum : Integrable (fun ρ => ∑ i, ∑ b, ∑ a, H i a b ρ) (dialMeasure Q.dial) :=
    integrable_finsetSum _ fun i _ => hF i
  have hpoint (ρ : ℝ) : matrixHistoryMass Q.timing r π m (pointClockDensity Q ρ) =
      (∑ i, ∑ b, ∑ a, H i a b ρ).re := by
    simp only [matrixHistoryMass, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Finset.sum_mul, H, K]
  simp_rw [hpoint]
  refine ⟨hsum.re, ?_⟩
  change (∫ ρ, RCLike.re (∑ i, ∑ b, ∑ a, H i a b ρ) ∂dialMeasure Q.dial) = _
  rw [integral_re hsum, integral_finsetSum _ (fun i _ => hF i)]
  simp_rw [integral_finsetSum _ (fun b _ => hG _ b), integral_finsetSum _ (fun a _ => hH _ a _)]
  simp only [H, integral_mul_const, integral_const_mul, matrixHistoryMass,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, poweredClockDensity,
    matrixIntegral, Matrix.of_apply, K]
  rfl

private theorem pointClockMass_full (r : Q.Settings) (π : Path Q.timing) (ρ : ℝ) :
    matrixHistoryMass Q.timing r π (Q.timing.slots * Q.timing.rounds) (pointClockDensity Q ρ) =
      (loadedPair Q.timing Q.load r π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ).re := by
  rw [pointClockMass_as_pair Q r π le_rfl]
  congr 1
  simp only [loadedPair, amplitudes_eq_pathVector, pathPair, levelPair, endLevel, clockInputColumn]
  exact Finset.sum_comm

private theorem pointClockMass_prefix_expectation (r : Q.Settings)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (g : Path Q.timing → ℝ)
    (hg : ∀ π π' : Path Q.timing, (∀ j : Q.timing.Port, j.val < m → π j = π' j) → g π = g π')
    (ρ : ℝ) :
    (∑ π, matrixHistoryMass Q.timing r π (Q.timing.slots * Q.timing.rounds)
      (pointClockDensity Q ρ) * g π) =
      (∑ π, matrixHistoryMass Q.timing r π m (pointClockDensity Q ρ) * g π) /
        continuationCount Q.timing m := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let c (a : Fin Q.load.old) := inputColumn (fun i => clockInputColumn Q a i ρ)
  have hc (a : Fin Q.load.old) := pathPair_prefix_expectation Q.timing hR r (c a) (c a)
    hm (fun π => (g π : ℂ)) (fun π π' h => congrArg Complex.ofReal (hg π π' h))
  have he :
      (∑ π, (∑ a, pathPair Q.timing r π (Q.timing.slots * Q.timing.rounds) (c a) (c a)) *
        (g π : ℂ)) =
        (∑ π, (∑ a, pathPair Q.timing r π m (c a) (c a)) * (g π : ℂ)) /
          (continuationCount Q.timing m : ℂ) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Path Q.timing))),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => hc a
  have hr := congrArg Complex.re he
  have hreal (a : ℂ) (q : ℝ) : (a / (q : ℂ)).re = a.re / q := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  simpa only [hreal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, pointClockMass_as_pair Q r _ hm, pointClockMass_as_pair Q r _ le_rfl, c] using hr

/-- Every real test of a prefix has its exact expected value on the same
installed draw, with the actual dial-averaged density at the input. -/
theorem poweredClockPathWeight_prefix_expectation (r : Q.Settings)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (g : Path Q.timing → ℝ)
    (hg : ∀ π π' : Path Q.timing, (∀ j : Q.timing.Port, j.val < m → π j = π' j) → g π = g π') :
    (∑ π, poweredClockPathWeight Q r π * g π) =
      (∑ π, matrixHistoryMass Q.timing r π m (poweredClockDensity Q) * g π) /
        continuationCount Q.timing m := by
  let n := Q.timing.slots * Q.timing.rounds
  have hfull (π : Path Q.timing) : poweredClockPathWeight Q r π =
      matrixHistoryMass Q.timing r π n (poweredClockDensity Q) := by
    rw [← (pointClockMass_integral Q r π n).2]
    simp_rw [n, pointClockMass_full]
    change RCLike.re (∫ ρ, loadedPair Q.timing Q.load r π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ
      ∂dialMeasure Q.dial) = _
    have hI : Integrable (fun ρ => loadedPair Q.timing Q.load r π
        (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ) (dialMeasure Q.dial) := by
      let := dialMeasure_probability Q.dial ((zero_lt_one.trans A.floor).trans_le h)
      have hf : Integrable (fun ρ => matrixHistoryMass Q.timing r π n (pointClockDensity Q ρ))
          (dialMeasure Q.dial) := (pointClockMass_integral Q r π n).1
      have he (ρ : ℝ) : loadedPair Q.timing Q.load r π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ =
          (matrixHistoryMass Q.timing r π n (pointClockDensity Q ρ) : ℂ) := by
        dsimp only [n]
        rw [pointClockMass_full]
        simp only [loadedPair, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_sum]
      simp_rw [he]
      exact Complex.ofRealCLM.integrable_comp hf
    exact (integral_re hI).symm
  have hcomm (k : ℕ) : (∑ π, matrixHistoryMass Q.timing r π k (poweredClockDensity Q) * g π) =
      ∫ ρ, ∑ π, matrixHistoryMass Q.timing r π k (pointClockDensity Q ρ) * g π
        ∂dialMeasure Q.dial := by
    rw [integral_finsetSum _ (fun π _ => ((pointClockMass_integral Q r π k).1).mul_const _)]
    simp_rw [integral_mul_const, (pointClockMass_integral Q r _ k).2]
  simp_rw [hfull]
  rw [hcomm n, hcomm m]
  simp_rw [n, pointClockMass_prefix_expectation Q r hm g hg]
  exact integral_div _ _

/-- On one draw, the full prefix discrepancy controls every bounded test
measurable on that prefix. The test may be chosen after fixing the draw. -/
theorem poweredClockPathWeight_prefix_error (r : Q.Settings)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (g : Path Q.timing → ℝ)
    (hg : ∀ π π' : Path Q.timing, (∀ j : Q.timing.Port, j.val < m → π j = π' j) → g π = g π')
    {B : ℝ} (hB : ∀ π, |g π| ≤ B) :
    |(∑ π, poweredClockPathWeight Q r π * g π) -
      ∑ π, ScalarModel.BH.Driven.probability Q.timing π * g π| ≤
      B * matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q) m 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hcount : 0 < continuationCount Q.timing m := by unfold continuationCount; positivity
  rw [poweredClockPathWeight_prefix_expectation Q r hm g hg,
    fullProbability_prefix_expectation Q.timing hR hm g hg, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcount, matrixHistoryDiscrepancy, ← mul_div_assoc]
  simp only [Nat.zero_le, ite_true]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hcount.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [← sub_mul, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB π) (abs_nonneg _)

/-- The numerical-law expectation of the actual debit of a single port. -/
def classicalPowerPortPayment (l : Q.timing.Port) : ℝ :=
  ∑ π, (price Q.timing l * ((π l).val : ℝ)) * ScalarModel.BH.Driven.probability Q.timing π

/-- All signed weighted payment tests supported on an available prefix have
one cap-scaled bound. We clip the test on impossible paths before applying
prefix discrepancy. -/
theorem poweredClockPayment_weighted_error (r : Q.Settings)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (g : Q.timing.Port → ℝ)
    (hgm : ∀ l, m ≤ l.val → g l = 0) {G : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |g l| ≤ G) :
    |∑ l, g l * (clockHistoryPortPayment Q r l - classicalPowerPortPayment Q l)| ≤
      G * massLevel d R Q.start * matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q) m 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let cap := G * massLevel d R Q.start
  let F (π : Path Q.timing) := ∑ l, g l * (price Q.timing l * ((π l).val : ℝ))
  let C (π : Path Q.timing) := max (-cap) (min cap (F π))
  have hcap₀ : 0 ≤ cap := mul_nonneg hG₀ (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg d.positive.2.1.le hR.le))
  have hbound (π : Path Q.timing) (hπ : ScalarModel.BH.Driven.probability Q.timing π ≠ 0) :
      |F π| ≤ cap := by
    have hbalance := prefixPayment_balance Q.timing π hπ
      (m := Q.timing.slots * Q.timing.rounds) le_rfl
    have hm : 0 ≤ massLevel d R (prior Q.timing π (Q.timing.slots * Q.timing.rounds)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
    have htotal : ∑ l, price Q.timing l * ((π l).val : ℝ) ≤ massLevel d R Q.start := by
      simp only [prefixPayment, Fin.isLt, ite_true] at hbalance
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((?_ : _ ≤ G * ∑ l,
      price Q.timing l * ((π l).val : ℝ)).trans (mul_le_mul_of_nonneg_left htotal hG₀))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hp : 0 ≤ price Q.timing l * ((π l).val : ℝ) := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hG l) hp
  have hC (π : Path Q.timing) (hπ : ScalarModel.BH.Driven.probability Q.timing π ≠ 0) : C π = F π := by
    have hb := abs_le.mp (hbound π hπ)
    dsimp only [C]
    rw [min_eq_right hb.2, max_eq_right hb.1]
  have hCbound (π : Path Q.timing) : |C π| ≤ cap :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hCprefix (π π' : Path Q.timing) (he : ∀ j : Q.timing.Port, j.val < m → π j = π' j) :
      C π = C π' := by
    have hf : F π = F π' := Finset.sum_congr rfl fun l _ => by
      by_cases hl : l.val < m
      · rw [he l hl]
      · rw [hgm l (Nat.le_of_not_lt hl), zero_mul, zero_mul]
    simp only [C, hf]
  have hzero (π : Path Q.timing) (hπ : ScalarModel.BH.Driven.probability Q.timing π = 0) :
      poweredClockPathWeight Q r π = 0 := by
    have ha := poweredClockPathWeight_average Q π
    rw [hπ, realAverage_formula] at ha
    have hz := (div_eq_zero_iff.mp ha).resolve_right (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨r⟩).ne')
    have hr := Finset.single_le_sum (s := Finset.univ) (f := fun r => poweredClockPathWeight Q r π)
      (fun r _ => poweredClockPathWeight_nonneg Q r π) (Finset.mem_univ r)
    rw [hz] at hr
    exact le_antisymm hr (poweredClockPathWeight_nonneg Q r π)
  have hweight (π : Path Q.timing) : poweredClockPathWeight Q r π * C π =
      poweredClockPathWeight Q r π * F π := by
    by_cases hπ : ScalarModel.BH.Driven.probability Q.timing π = 0
    · rw [hzero π hπ, zero_mul, zero_mul]
    · rw [hC π hπ]
  have hprob (π : Path Q.timing) : ScalarModel.BH.Driven.probability Q.timing π * C π =
      ScalarModel.BH.Driven.probability Q.timing π * F π := by
    by_cases hπ : ScalarModel.BH.Driven.probability Q.timing π = 0
    · rw [hπ, zero_mul, zero_mul]
    · rw [hC π hπ]
  have he := poweredClockPathWeight_prefix_error Q r hm C hCprefix hCbound
  simp only [hweight, hprob] at he
  simp only [clockHistoryPortPayment_eq_path_sum, classicalPowerPortPayment, mul_sub,
    Finset.sum_sub_distrib]
  refine he.trans_eq' ?_
  simp only [F, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Path Q.timing)))]
  congr 2 <;> exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π _ => by ring

/-- The same prefix discrepancy bounds the sum of absolute port errors
with nonnegative weights, since a single test can use each error's sign. -/
theorem poweredClockPayment_abs_error (r : Q.Settings)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (k : Q.timing.Port → ℝ)
    (hkm : ∀ l, m ≤ l.val → k l = 0) {G : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |k l| ≤ G) :
    (∑ l, |clockHistoryPortPayment Q r l - classicalPowerPortPayment Q l| * |k l|) ≤
      G * massLevel d R Q.start * matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q) m 0 := by
  let D (l : Q.timing.Port) := clockHistoryPortPayment Q r l - classicalPowerPortPayment Q l
  let g (l : Q.timing.Port) := if 0 ≤ D l then |k l| else -|k l|
  have hg' (l : Q.timing.Port) : |g l| = |k l| := by
    by_cases h : 0 ≤ D l <;> simp [g, h]
  have hprod (l : Q.timing.Port) : g l * D l = |D l| * |k l| := by
    by_cases h : 0 ≤ D l
    · dsimp only [g]
      rw [ite_eq_left h, abs_of_nonneg h, mul_comm]
    · dsimp only [g]
      rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h), neg_mul, neg_mul, mul_comm |k l|]
  have he := poweredClockPayment_weighted_error Q r hm g (fun l hl => by simp [g, hkm l hl])
    hG₀ (fun l => (hg' l).trans_le (hG l))
  change |∑ l, g l * D l| ≤ _ at he
  simp_rw [hprod] at he
  rwa [abs_of_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg (D l)) (abs_nonneg (k l)))] at he

/-- All prefix tests up to the specified horizon use the same event on
installed draws. Below-floor probability is charged under the numerical law. -/
theorem poweredClockPrefix_good_probability {n : ℕ} (hn : n ≤ Q.timing.slots * Q.timing.rounds)
    (floor : ℕ) {η : ℝ} (hη : 0 < η) (b : ℕ → ℝ)
    (hb : ∀ m ≤ n, pathEventWeight Q.timing (fun π => prior Q.timing π m < floor) ≤ b m) :
    1 - (n+1) * ((n : ℝ) ^ 2 * (2 * (Q.start+1) / (D d R floor : ℝ)) / η ^ 2) ≤
      probabilityOf (fun r : Q.Settings => ∀ m, m ≤ n →
        matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q) m 0 ≤ 2 * η + 2 * b m) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have he := matrixHistoryDiscrepancy_full_simultaneous Q.timing hR (I := Unit)
    (fun _ => poweredClockDensity Q) (fun _ => poweredClockDensity_posSemidef Q)
    (fun _ => poweredClockDensity_trace Q) hn floor hη b hb
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at he
  refine he.trans ?_
  exact probabilityOf_mono (fun _ h => h ())

end Loaded

end QG.Scalar.Records
