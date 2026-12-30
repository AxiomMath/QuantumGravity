import QG.Scalar.BlackHoles.Records.Histories.HistoryParents

/-! The trace fluctuation of a finite selection of actual histories. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder ComplexStarModule Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem traceNorm_add_le {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : matrixTraceNorm (X + Y) ≤ matrixTraceNorm X + matrixTraceNorm Y := by
  obtain ⟨T, hT, h⟩ := matrixTraceNorm_exists_test (X + Y)
  rw [← h, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (matrixTraceNorm_real_pair_le X T hT) (matrixTraceNorm_real_pair_le Y T hT)

private theorem traceNorm_neg_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : matrixTraceNorm (-X) ≤ matrixTraceNorm X := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using matrixTraceNorm_smul_le (-1) X

private theorem traceNorm_conjTranspose_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : matrixTraceNorm Xᴴ ≤ matrixTraceNorm X := by
  obtain ⟨T, hT, h⟩ := matrixTraceNorm_exists_test Xᴴ
  have hT' : ‖Tᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnorm : ‖(T * Xᴴ).trace‖ = ‖(Tᴴ * X).trace‖ := by
    calc
      _ = ‖conj (T * Xᴴ).trace‖ := (Complex.norm_conj _).symm
      _ = _ := by
        change ‖star (T * Xᴴ).trace‖ = _
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [← h]
  exact (Complex.re_le_norm _).trans (hnorm.trans_le (matrixTraceNorm_abs_pair_le X Tᴴ hT'))

private theorem traceNorm_realPart_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : matrixTraceNorm (ℜ X : Matrix n n ℂ) ≤ matrixTraceNorm X := by
  rw [realPart_apply_coe, ← Complex.coe_smul, Matrix.star_eq_conjTranspose]
  refine (matrixTraceNorm_smul_le _ _).trans ?_
  rw [Complex.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  linarith [traceNorm_add_le X Xᴴ, traceNorm_conjTranspose_le X]

private theorem traceNorm_imaginaryPart_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : matrixTraceNorm (ℑ X : Matrix n n ℂ) ≤ matrixTraceNorm X := by
  rw [imaginaryPart_apply_coe, ← Complex.coe_smul, Matrix.star_eq_conjTranspose]
  refine (matrixTraceNorm_smul_le _ _).trans ?_
  rw [norm_neg, Complex.norm_I, one_mul]
  refine (matrixTraceNorm_smul_le _ _).trans ?_
  rw [Complex.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have hsub := traceNorm_add_le X (-Xᴴ)
  rw [← sub_eq_add_neg] at hsub
  linarith [traceNorm_neg_le Xᴴ, traceNorm_conjTranspose_le X]

private theorem orderedTrace_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ X = P - N ∧
      P.trace.re + N.trace.re ≤ matrixTraceNorm X := by
  let U := hX.eigenvectorUnitary
  let aut := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let p (i : n) : ℂ := (max (hX.eigenvalues i) 0 : ℝ)
  let q (i : n) : ℂ := (max (-hX.eigenvalues i) 0 : ℝ)
  let sg (i : n) : ℂ := if hX.eigenvalues i < 0 then -1 else 1
  have hx : X = aut (Matrix.diagonal fun i => (hX.eigenvalues i : ℂ)) := hX.spectral_theorem
  have htrace (A : Matrix n n ℂ) : (aut A).trace = A.trace := by
    change (((U : Matrix n n ℂ) * A) * (star U : Matrix n n ℂ)).trace = _
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hpos (v : n → ℂ) (hv : ∀ i, 0 ≤ v i) : (aut (Matrix.diagonal v)).PosSemidef := by
    change (((U : Matrix n n ℂ) * Matrix.diagonal v) * (star U : Matrix n n ℂ)).PosSemidef
    exact (Matrix.posSemidef_diagonal_iff.mpr hv).mul_mul_conjTranspose_same _
  refine ⟨aut (Matrix.diagonal p), aut (Matrix.diagonal q), hpos p (fun i => by
    simp [p, Complex.nonneg_iff]), hpos q (fun i => by simp [q, Complex.nonneg_iff]), ?_, ?_⟩
  · rw [← map_sub, Matrix.diagonal_sub, hx]
    congr 2
    funext i
    dsimp only [Pi.sub_apply, p, q]
    rw [← Complex.ofReal_sub]
    congr 1
    exact (max_zero_sub_eq_self _).symm
  · let T := aut (Matrix.diagonal sg)
    have hT : ‖T‖ ≤ 1 := by
      change ‖((U : Matrix n n ℂ) * Matrix.diagonal sg) * (star U : Matrix n n ℂ)‖ ≤ 1
      rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
        Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by unfold sg; split_ifs <;> simp
    have htest := matrixTraceNorm_real_pair_le X T hT
    have heq : (T * X).trace.re = (aut (Matrix.diagonal p)).trace.re +
        (aut (Matrix.diagonal q)).trace.re := by
      rw [hx, show T = aut (Matrix.diagonal sg) from rfl, ← map_mul, htrace, htrace, htrace,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal,
        Matrix.trace_diagonal, Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hh : hX.eigenvalues i < 0
      · simp [p, q, sg, hh, max_eq_right hh.le, max_eq_left (neg_nonneg.mpr hh.le)]
      · have hh' := le_of_not_gt hh
        simp [p, q, sg, hh, max_eq_left hh', max_eq_right (neg_nonpos.mpr hh')]
    rwa [heq] at htest

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The complex prefix trace with its numerical probability times the input
trace subtracted. -/
def historyTraceResidual (z : Draw t) (π : Path t) (m : ℕ) :
    Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ →ₗ[ℂ] ℂ where
  toFun X := (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ).trace -
    (pathLaw t π m : ℂ) * X.trace
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, mul_add]
    ring
  map_smul' a X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The normalized sum of absolute complex trace residuals above a floor. -/
def historyTraceDiscrepancy (z : Draw t) (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (m floor : ℕ) : ℝ :=
  (∑ π : Path t, if floor ≤ prior t π m then ‖historyTraceResidual t z π m X‖ else 0) /
    continuationCount t m

private theorem historyTraceDiscrepancy_nonneg (z : Draw t)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (m floor : ℕ) :
    0 ≤ historyTraceDiscrepancy t z X m floor := by
  unfold historyTraceDiscrepancy continuationCount
  positivity

private theorem historyTraceDiscrepancy_smul (z : Draw t)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (m floor : ℕ) (a : ℂ) :
    historyTraceDiscrepancy t z (a • X) m floor = ‖a‖ * historyTraceDiscrepancy t z X m floor := by
  unfold historyTraceDiscrepancy
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (· / continuationCount t m)
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> simp [map_smul, smul_eq_mul]

private theorem historyTraceDiscrepancy_add_le (z : Draw t)
    (X Y : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (m floor : ℕ) :
    historyTraceDiscrepancy t z (X + Y) m floor ≤
      historyTraceDiscrepancy t z X m floor + historyTraceDiscrepancy t z Y m floor := by
  unfold historyTraceDiscrepancy
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_)
    (by unfold continuationCount; positivity)
  by_cases h : floor ≤ prior t π m
  · simpa only [ite_eq_left h, map_add] using
      norm_add_le (historyTraceResidual t z π m X) (historyTraceResidual t z π m Y)
  · simp [h]

private theorem traceFiniteRms_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finiteRms (fun z => f z + g z) ≤ finiteRms f + finiteRms g := by
  change ‖WithLp.toLp 2 (f + g)‖ / Real.sqrt (Fintype.card Ω : ℝ) ≤ _
  rw [WithLp.toLp_add, finiteRms, finiteRms, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

private theorem traceFiniteRms_mul {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    finiteRms (fun z => a * f z) = a * finiteRms f := by
  change finiteRms (a • f) = _
  rw [finiteRms, finiteRms, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ha, mul_div_assoc]

private theorem finiteRms_historyTraceDiscrepancy_psd (hR : 0 < R)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : X.PosSemidef)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    finiteRms (fun z => historyTraceDiscrepancy t z X m floor) ≤
      X.trace.re * (m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ))) := by
  let a := X.trace.re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have ht : X.trace = (a : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  by_cases hzero : a = 0
  · have hXzero : X = 0 := hX.trace_eq_zero_iff.mp (by rw [ht, hzero, Complex.ofReal_zero])
    simp only [hXzero, historyTraceDiscrepancy, map_zero, norm_zero, ite_self,
      Finset.sum_const_zero, zero_div, Matrix.trace_zero, Complex.zero_re, zero_mul]
    change finiteRms (0 : Draw t → ℝ) ≤ 0
    simp [finiteRms]
  let ρ := (↑(a⁻¹) : ℂ) • X
  have hρ : ρ.PosSemidef := hX.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr ha, by simp⟩)
  have htρ : ρ.trace = 1 := by
    simp [ρ, Matrix.trace_smul, ht, Complex.ofReal_ne_zero.mpr hzero]
  have hd (z : Draw t) (π : Path t) :
      ‖historyTraceResidual t z π m ρ‖ = |matrixHistoryMass t z π m ρ - pathLaw t π m| := by
    let B := prefixMatrix t z π m
    have hB := (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same B).trace_nonneg).2
    have hBtrace : (B * ρ * Bᴴ).trace = (matrixHistoryMass t z π m ρ : ℂ) :=
      Complex.ext rfl hB.symm
    change ‖(B * ρ * Bᴴ).trace - (pathLaw t π m : ℂ) * ρ.trace‖ = _
    rw [htρ, mul_one, hBtrace, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hXρ : X = (a : ℂ) • ρ := by
    dsimp only [ρ]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hzero, Complex.ofReal_one, one_smul]
  have hf (z : Draw t) : historyTraceDiscrepancy t z X m floor =
      a * matrixHistoryDiscrepancy t z ρ m floor := by
    conv_lhs => rw [hXρ, historyTraceDiscrepancy_smul, Complex.norm_of_nonneg ha]
    simp [historyTraceDiscrepancy, matrixHistoryDiscrepancy, hd]
  simp_rw [hf, traceFiniteRms_mul _ ha]
  exact mul_le_mul_of_nonneg_left (matrixHistoryDiscrepancy_rms t hR ρ hρ htρ hm floor) ha

private theorem finiteRms_historyTraceDiscrepancy_add_le
    (X Y : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (m floor : ℕ) :
    finiteRms (fun z => historyTraceDiscrepancy t z (X + Y) m floor) ≤
      finiteRms (fun z => historyTraceDiscrepancy t z X m floor) +
        finiteRms (fun z => historyTraceDiscrepancy t z Y m floor) :=
  (finiteRms_mono (fun z => historyTraceDiscrepancy_nonneg t z (X + Y) m floor)
    (fun z => historyTraceDiscrepancy_add_le t z X Y m floor)).trans (traceFiniteRms_add _ _)

private theorem finiteRms_historyTraceDiscrepancy_hermitian (hR : 0 < R)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : X.IsHermitian)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    finiteRms (fun z => historyTraceDiscrepancy t z X m floor) ≤
      matrixTraceNorm X * (m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ))) := by
  obtain ⟨P, N, hP, hN, heq, htrace⟩ := orderedTrace_decomposition X hX
  have hPN := finiteRms_historyTraceDiscrepancy_add_le t P ((-1 : ℂ) • N) m floor
  simp only [neg_one_smul, ← sub_eq_add_neg, ← heq] at hPN
  have hn (z : Draw t) : historyTraceDiscrepancy t z (-N) m floor =
      historyTraceDiscrepancy t z N m floor := by
    rw [← neg_one_smul ℂ N, historyTraceDiscrepancy_smul, norm_neg, norm_one, one_mul]
  simp_rw [hn] at hPN
  refine hPN.trans ((add_le_add (finiteRms_historyTraceDiscrepancy_psd t hR P hP hm floor)
    (finiteRms_historyTraceDiscrepancy_psd t hR N hN hm floor)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right htrace (by positivity)

/-- Complex input version of the finite prefix trace discrepancy. For traceless
input the subtracted numerical term vanishes. -/
theorem finiteRms_historyTraceDiscrepancy (hR : 0 < R)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    finiteRms (fun z => historyTraceDiscrepancy t z X m floor) ≤
      2 * matrixTraceNorm X * (m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ))) := by
  have hA : (ℜ X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ).IsHermitian := (ℜ X).2
  have hB : (ℑ X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ).IsHermitian := (ℑ X).2
  have h := finiteRms_historyTraceDiscrepancy_add_le t (ℜ X) (Complex.I • (ℑ X : Matrix _ _ ℂ)) m floor
  simp only [realPart_add_I_smul_imaginaryPart, historyTraceDiscrepancy_smul, Complex.norm_I, one_mul] at h
  refine h.trans ((add_le_add (finiteRms_historyTraceDiscrepancy_hermitian t hR _ hA hm floor)
    (finiteRms_historyTraceDiscrepancy_hermitian t hR _ hB hm floor)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [traceNorm_realPart_le X, traceNorm_imaginaryPart_le X])
    (by positivity)

/-- A fixed suffix allows at most one selected full path per prefix. Averaging
over all unused continuations bounds the raw selected sum of any nonnegative
function that depends only on the prefix. -/
theorem history_sum_le_normalized_of_fixed_suffix (S : Finset (Path t)) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (f : Path t → ℝ) (hf : ∀ π, 0 ≤ f π)
    (hprefix : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → f π = f π') :
    ∑ π ∈ S, f π ≤ (∑ π : Path t, f π) / continuationCount t m := by
  let tailEquiv : {j : t.Port // m ≤ j.val} ≃ Fin (t.slots * t.rounds - m) :=
    { toFun j := ⟨j.val.val - m, by have := j.val.isLt; have := j.property; omega⟩
      invFun j := ⟨⟨m + j.val, by have := j.isLt; omega⟩, by simp⟩
      left_inv := fun j => Subtype.ext (Fin.ext (by have := j.property; dsimp; omega))
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  let cut := Equiv.piEquivPiSubtypeProd (fun j : t.Port => m ≤ j.val) (fun _ => Fin (s₀ + 1))
  let past (π : Path t) := (cut π).2
  let g (b : {j : t.Port // ¬ m ≤ j.val} → Fin (s₀ + 1)) := f (cut.symm ((cut τ).1, b))
  have hpast (π : Path t) : f π = g (past π) := by
    apply hprefix
    intro j hj
    simp [past, cut, Nat.not_le.mpr hj]
  have hinj : Set.InjOn past (↑S : Set (Path t)) := by
    intro π hπ π' hπ' h
    apply cut.injective
    refine Prod.ext ?_ h
    funext j
    exact (hS π hπ j.val j.property).trans (hS π' hπ' j.val j.property).symm
  have hcard : (Fintype.card ({j : t.Port // m ≤ j.val} → Fin (s₀ + 1)) : ℝ) =
      continuationCount t m := by
    rw [Fintype.card_fun, Fintype.card_congr tailEquiv]
    simp [continuationCount]
  have hfull : (∑ π : Path t, f π) = continuationCount t m * ∑ b, g b := by
    rw [← cut.symm.sum_comp f, Fintype.sum_prod_type]
    have hstep (a : {j : t.Port // m ≤ j.val} → Fin (s₀ + 1))
        (b : {j : t.Port // ¬ m ≤ j.val} → Fin (s₀ + 1)) : f (cut.symm (a, b)) = g b := by
      rw [hpast]
      simp [past]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hn : 0 < continuationCount t m := by unfold continuationCount; positivity
  rw [hfull, mul_div_cancel_left₀ _ hn.ne']
  calc
    _ = ∑ b ∈ S.image past, g b := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun π _ => hpast π
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf _

/-- The reached level is fixed by the occupations strictly before the depth. -/
theorem prior_eq_of_prefix_agrees {π π' : Path t} {m : ℕ}
    (h : ∀ j : t.Port, j.val < m → π j = π' j) : prior t π m = prior t π' m := by
  unfold prior
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · simp only [ite_eq_left hj, h j hj]
  · simp [hj]

private theorem pathLaw_eq_of_prefix_agrees {π π' : Path t} {m : ℕ}
    (h : ∀ j : t.Port, j.val < m → π j = π' j) : pathLaw t π m = pathLaw t π' m := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · have hp := prior_eq_of_prefix_agrees t (fun i hi => h i (hi.trans hj))
    simp only [ite_eq_left hj, hp, h j hj]
  · simp [hj]

private theorem historyPrefixAtLevel_eq_of_prefix_agrees (z : Draw t) {π π' : Path t} {m e : ℕ}
    (hm : m ≤ t.slots * t.rounds) (h : ∀ j : t.Port, j.val < m → π j = π' j)
    (hπ : prior t π m = e) (hπ' : prior t π' m = e) :
    historyPrefixAtLevel t z π m hπ = historyPrefixAtLevel t z π' m hπ' := by
  ext b a
  exact congrFun (pathVector_congr t (fun i => if i = a.val then 1 else 0) hm
    (fun _ _ => rfl) h) b.val

/-- A propagated term at a fixed level is unchanged when the full path is
changed only at or after the specified depth. -/
theorem selectedHistoryTerm_eq_of_prefix_agrees (z : Draw t) {π π' : Path t} {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (h : ∀ j : t.Port, j.val < m → π j = π' j) (e : ℕ)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    selectedHistoryTerm t z π m e X = selectedHistoryTerm t z π' m e X := by
  have hp := prior_eq_of_prefix_agrees t h
  by_cases hπ : prior t π m = e
  · have hπ' := hp.symm.trans hπ
    simp only [selectedHistoryTerm, dite_eq_left hπ, dite_eq_left hπ',
      historyPrefixAtLevel_eq_of_prefix_agrees t z hm h hπ hπ']
  · have hπ' : prior t π' m ≠ e := fun he => hπ (hp.trans he)
    simp only [selectedHistoryTerm, dite_eq_right hπ, dite_eq_right hπ']

/-- Restricting the propagated matrix to its actual reached level preserves its trace. -/
theorem selectedHistoryTerm_trace_eq (z : Draw t) (π : Path t) (m : ℕ)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    (selectedHistoryTerm t z π m (prior t π m) X).trace =
      (prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ).trace := by
  simp only [selectedHistoryTerm]
  rfl

private theorem historyTraceResidual_eq_of_prefix_agrees (z : Draw t) {π π' : Path t} {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (h : ∀ j : t.Port, j.val < m → π j = π' j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    historyTraceResidual t z π m X = historyTraceResidual t z π' m X := by
  have ht := congrArg Matrix.trace (selectedHistoryTerm_eq_of_prefix_agrees t z hm h (prior t π m) X)
  rw [selectedHistoryTerm_trace_eq] at ht
  have hp := prior_eq_of_prefix_agrees t h
  rw [show (selectedHistoryTerm t z π' m (prior t π m) X).trace =
      (selectedHistoryTerm t z π' m (prior t π' m) X).trace by rw [hp],
    selectedHistoryTerm_trace_eq] at ht
  change _ - (pathLaw t π m : ℂ) * X.trace = _ - (pathLaw t π' m : ℂ) * X.trace
  rw [ht, pathLaw_eq_of_prefix_agrees t h]

/-- At a fixed end above the floor, the raw trace for a traceless input is
bounded by the normalized residual discrepancy when the selection fixes a suffix. -/
theorem selectedHistoryMatrix_trace_le_of_fixed_suffix (z : Draw t) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e floor : ℕ} (he : floor ≤ e) (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hX : X.trace = 0) :
    ‖(selectedHistoryMatrix t z S m e (fun _ => X)).trace‖ ≤
      historyTraceDiscrepancy t z X m floor := by
  let f (π : Path t) : ℝ := if floor ≤ prior t π m then ‖historyTraceResidual t z π m X‖ else 0
  have hf (π : Path t) : 0 ≤ f π := by unfold f; positivity
  have hprefix (π π' : Path t) (h : ∀ j : t.Port, j.val < m → π j = π' j) : f π = f π' := by
    simp only [f, prior_eq_of_prefix_agrees t h, historyTraceResidual_eq_of_prefix_agrees t z hm h X]
  have hsum := history_sum_le_normalized_of_fixed_suffix t S hm τ hS f hf hprefix
  refine le_trans ?_ hsum
  rw [selectedHistoryMatrix, Matrix.trace_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  by_cases hπ : prior t π m = e
  · have hfloor : floor ≤ prior t π m := hπ.symm ▸ he
    simp only [f, ite_eq_left hfloor]
    rw [← hπ, selectedHistoryTerm_trace_eq]
    change _ ≤ ‖(prefixMatrix t z π m * X * (prefixMatrix t z π m)ᴴ).trace -
      (pathLaw t π m : ℂ) * X.trace‖
    simp [hX]
  · simp only [selectedHistoryTerm, dite_eq_right hπ, Matrix.trace_zero, norm_zero]
    exact hf π

/-- The finite-design L² trace bound for arbitrary traceless complex input on
a fixed-suffix selection at a prescribed end at or above the floor. -/
theorem finiteRms_selectedHistoryMatrix_trace_of_fixed_suffix (hR : 0 < R) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e floor : ℕ} (he : floor ≤ e) (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hX : X.trace = 0) :
    finiteRms (fun z => ‖(selectedHistoryMatrix t z S m e (fun _ => X)).trace‖) ≤
      2 * matrixTraceNorm X * (m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ))) :=
  (finiteRms_mono (fun _ => norm_nonneg _) (fun z =>
    selectedHistoryMatrix_trace_le_of_fixed_suffix t z S hm τ hS he X hX)).trans
      (finiteRms_historyTraceDiscrepancy t hR X hm floor)

end QG.Scalar.Records
