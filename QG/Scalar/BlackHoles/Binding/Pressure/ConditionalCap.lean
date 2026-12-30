import QG.Scalar.BlackHoles.Binding.Pressure.GeometricRanks
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The conditional Schmidt cutoff from Volume V, `sp:V:condcap`. The covariance-to-Schmidt
comparison and the measurable choice of the field are supplied by the physical application.
-/

noncomputable section
open scoped Classical InnerProductSpace ENNReal
open Set

namespace QG.Scalar.Binding
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

variable {Ω : Type} {X Y Z : Hilbert}

section Weights

/-- The full Schmidt law, including the independent residual index. -/
def conditionalSchmidtWeight {n : ℕ} (q : Fin n → ℝ) (residual : Ω → ℝ)
    (z : (Fin n → ℕ) × Ω) : ℝ :=
  geometricProductWeight q z.1 * residual z.2

/-- Keep a coefficient exactly when the full Schmidt weight is at most the cap. -/
def retainedSchmidtWeight (p : Ω → ℝ) (cap : ℝ) : Ω → ℝ :=
  Set.indicator {i | p i ≤ cap} p

/-- The discarded part includes only weights strictly above the cap. -/
def discardedSchmidtWeight (p : Ω → ℝ) (cap : ℝ) : Ω → ℝ :=
  Set.indicator {i | cap < p i} p

private theorem geom_nonneg {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (k : Fin n → ℕ) :
    0 ≤ geometricProductWeight q k :=
  Finset.prod_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hq i).2.le) (pow_nonneg (hq i).1 _)

private theorem geom_eq_exp {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {k : Fin n → ℕ} (hk : 0 < geometricProductWeight q k) :
    geometricProductWeight q k = Real.exp (-geometricProductInformation q k) := by
  rw [geometricProductInformation, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  have hn : 0 ≤ geometricOccupationWeight (q i) (k i) :=
    mul_nonneg (sub_nonneg.mpr (hq i).2.le) (pow_nonneg (hq i).1 _)
  have hp := lt_of_le_of_ne hn (fun h => hk.ne' (Finset.prod_eq_zero hi h.symm))
  simp [geometricInformation, Real.exp_log hp]

theorem conditionalSchmidtWeight_nonneg {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {residual : Ω → ℝ} (hr : ∀ i, 0 ≤ residual i) (z) :
    0 ≤ conditionalSchmidtWeight q residual z :=
  mul_nonneg (geom_nonneg hq z.1) (hr z.2)

/-- Normalization of the full law does not restrict the residual probability. -/
theorem conditionalSchmidtWeight_hasSum {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {residual : Ω → ℝ} (hr : ∀ i, 0 ≤ residual i)
    (hrSum : HasSum residual 1) : HasSum (conditionalSchmidtWeight q residual) 1 := by
  have hqSum := hasSum_geometricProductWeight hq
  change HasSum (fun z : (Fin n → ℕ) × Ω => geometricProductWeight q z.1 * residual z.2) 1
  simpa only [mul_one] using hqSum.mul hrSum
    (hqSum.summable.mul_of_nonneg hrSum.summable (geom_nonneg hq) hr)

private theorem indicator_mass_bounds (s : Set Ω) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Ω) :
    0 ≤ s.indicator p i ∧ s.indicator p i ≤ p i := by
  by_cases hi : i ∈ s <;> simp [hi, hp]

private theorem indicator_mass_summable (s : Set Ω) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : Summable (s.indicator p) :=
  Summable.of_nonneg_of_le (fun i => (indicator_mass_bounds s hp i).1)
    (fun i => (indicator_mass_bounds s hp i).2) hs

/-- An oversized full Schmidt weight forces a lower-tail event on the selected
geometric modes. Summing over the independent residual index costs a factor of one. -/
theorem discardedSchmidtWeight_le_tail {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {residual : Ω → ℝ} (hr : ∀ i, 0 ≤ residual i)
    (hrSum : HasSum residual 1) {level tailLevel : ℝ} (hlevel : level ≤ tailLevel) :
    (∑' z, discardedSchmidtWeight (conditionalSchmidtWeight q residual) (Real.exp (-level)) z) ≤
      geometricLowerTail q tailLevel := by
  let p := conditionalSchmidtWeight q residual
  let bad (k : Fin n → ℕ) :=
    Set.indicator {k | geometricProductInformation q k ≤ tailLevel} (geometricProductWeight q) k
  have hb (k) : 0 ≤ bad k := (indicator_mass_bounds _ (geom_nonneg hq) k).1
  have hbSum : Summable bad := indicator_mass_summable _ (geom_nonneg hq)
    (hasSum_geometricProductWeight hq).summable
  have hprod := hbSum.hasSum.mul hrSum (hbSum.mul_of_nonneg hrSum.summable hb hr)
  have hpoint (z : (Fin n → ℕ) × Ω) :
      discardedSchmidtWeight p (Real.exp (-level)) z ≤ bad z.1 * residual z.2 := by
    by_cases hz : Real.exp (-level) < p z
    · rw [discardedSchmidtWeight, Set.indicator_of_mem (show z ∈ {i | Real.exp (-level) < p i} from hz)]
      have h₁ : residual z.2 ≤ 1 := by
        rw [← hrSum.tsum_eq]
        exact hrSum.summable.le_tsum _ (fun i _ => hr i)
      have hw := mul_le_of_le_one_right (geom_nonneg hq z.1) h₁
      have hbig : Real.exp (-level) < geometricProductWeight q z.1 := hz.trans_le hw
      have hp := (Real.exp_pos _).trans hbig
      rw [geom_eq_exp hq hp, Real.exp_lt_exp] at hbig
      have hinfo : geometricProductInformation q z.1 ≤ tailLevel := by linarith
      rw [show bad z.1 = geometricProductWeight q z.1 from Set.indicator_of_mem (show z.1 ∈ {k | geometricProductInformation q k ≤ tailLevel} from hinfo) _]
      rfl
    · rw [discardedSchmidtWeight, Set.indicator_of_notMem
        (show z ∉ {i | Real.exp (-level) < p i} from hz)]
      exact mul_nonneg (hb _) (hr _)
  have hd : Summable (discardedSchmidtWeight p (Real.exp (-level))) :=
    indicator_mass_summable _ (conditionalSchmidtWeight_nonneg hq hr)
      (conditionalSchmidtWeight_hasSum hq hr hrSum).summable
  refine (hd.tsum_le_tsum hpoint hprod.summable).trans_eq (hprod.tsum_eq.trans ?_)
  rw [mul_one]
  unfold geometricLowerTail
  apply tsum_congr
  intro k
  by_cases hk : geometricProductInformation q k ≤ tailLevel <;> simp [bad, hk]

/-- The loss bound uses only uniform estimates on the list length and its entropy
deficit, at the fixed positive slack in the conditional pressure argument. -/
theorem conditionalSchmidtWeight_cutoff_loss {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {residual : Ω → ℝ} (hr : ∀ i, 0 ≤ residual i)
    (hrSum : HasSum residual 1) {C R s η : ℝ} (hC : 0 < C) (hR : 0 < R) (hη : 0 < η)
    (hCount : (n : ℝ) ≤ C * R ^ 2)
    (hEntropy : s - η * R ^ 2 / 2 ≤ geometricProductEntropy q) :
    (∑' z, discardedSchmidtWeight (conditionalSchmidtWeight q residual)
      (Real.exp (-s + η * R ^ 2)) z) ≤ Real.exp (-(η ^ 2 * R ^ 2) / (32 * C)) := by
  let d := η * R ^ 2 / 4
  let u := η / (4 * C)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlevel : s - η * R ^ 2 ≤ geometricProductEntropy q - d := by
    dsimp only [d] at *
    linarith
  have ht := (discardedSchmidtWeight_le_tail hq hr hrSum hlevel).trans
    (geometricProduct_chernoff hq hu)
  have hquad : (n : ℝ) * u ^ 2 / 2 - u * d ≤ -(η ^ 2 * R ^ 2) / (32 * C) := by
    calc
      _ ≤ C * R ^ 2 * u ^ 2 / 2 - u * d := by gcongr
      _ = _ := by unfold d u; field_simp [hC.ne']; ring
  rw [show -s + η * R ^ 2 = -(s - η * R ^ 2) by ring]
  exact ht.trans (Real.exp_le_exp.mpr hquad)

end Weights


section SchmidtSeries

variable {e : Ω → X.E} {f : Ω → Y.E}

/-- The Schmidt vector with the given weights in the supplied two orthonormal families. -/
def schmidtWeightVector (J : Split X Y Z) (e : Ω → X.E) (f : Ω → Y.E)
    (p : Ω → ℝ) : Z.E :=
  ∑' i, (Real.sqrt (p i) : ℂ) • J.pair (e i) (f i)

private def schmidtAxis (J : Split X Y Z) (he : Orthonormal ℂ e) (i : Ω) : Iso Y Z where
  toLinearMap := (pairWith (swapLegs J) (e i)).toLinearMap
  norm_map' y := by
    change ‖J.pair (e i) y‖ = ‖y‖
    rw [pairNorm, he.1 i, one_mul]

private theorem schmidtAxis_orthogonal (J : Split X Y Z) (he : Orthonormal ℂ e) :
    OrthogonalFamily ℂ (fun _ : Ω => Y.E) (schmidtAxis J he) := by
  intro i j hij x y
  change ⟪J.pair (e i) x, J.pair (e j) y⟫_ℂ = 0
  rw [J.inner, he.2 hij, zero_mul]

private def schmidtCoordinates (f : Ω → Y.E) (hf : Orthonormal ℂ f) (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : Idle Y Ω :=
  ⟨fun i => (Real.sqrt (p i) : ℂ) • f i,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
      have h (i) : ‖(Real.sqrt (p i) : ℂ) • f i‖ ^ 2 = p i := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hf.1 i,
          mul_one, Real.sq_sqrt (hp i)]
      convert hs using 1
      funext i
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h i)⟩

private theorem schmidtCoordinates_norm (f : Ω → Y.E) (hf : Orthonormal ℂ f) (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (i : Ω) :
    ‖schmidtCoordinates f hf p hp hs i‖ ^ 2 = p i := by
  change ‖(Real.sqrt (p i) : ℂ) • f i‖ ^ 2 = p i
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hf.1 i,
    mul_one, Real.sq_sqrt (hp i)]

private theorem schmidt_axis_apply (J : Split X Y Z) (he : Orthonormal ℂ e)
    (i : Ω) (c : ℂ) (y : Y.E) :
    schmidtAxis J he i (c • y) = c • J.pair (e i) y :=
  (schmidtAxis J he i).map_smul c y

private theorem schmidtWeightVector_isometry (J : Split X Y Z) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    (schmidtAxis_orthogonal J he).linearIsometry (schmidtCoordinates f hf p hp hs) =
      schmidtWeightVector J e f p := by
  unfold schmidtWeightVector
  rw [OrthogonalFamily.linearIsometry_apply]
  exact tsum_congr fun i => schmidt_axis_apply J he i _ _

/-- The orthogonal Schmidt series converges in the whole split carrier. -/
theorem schmidtWeightVector_hasSum (J : Split X Y Z) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    HasSum (fun i => (Real.sqrt (p i) : ℂ) • J.pair (e i) (f i)) (schmidtWeightVector J e f p) := by
  rw [← schmidtWeightVector_isometry J he hf hp hs]
  exact ((schmidtAxis_orthogonal J he).hasSum_linearIsometry
    (schmidtCoordinates f hf p hp hs)).congr_fun fun i => (schmidt_axis_apply J he i _ _).symm

/-- The squared norm is the total weight by orthogonality of the Schmidt columns. -/
theorem schmidtWeightVector_norm_sq (J : Split X Y Z) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    ‖schmidtWeightVector J e f p‖ ^ 2 = ∑' i, p i := by
  rw [← schmidtWeightVector_isometry J he hf hp hs, LinearIsometry.norm_map]
  exact ((idleSquare (schmidtCoordinates f hf p hp hs)).congr_fun
    (fun i => (schmidtCoordinates_norm f hf p hp hs i).symm)).tsum_eq.symm

/-- The marginal on the second leg is the convergent direct series of the weighted
diagonal readings. Orthogonality on the first leg removes all off-diagonal terms. -/
theorem schmidtWeightVector_right_hasSum (J : Split X Y Z) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (T : Op Y) :
    HasSum (fun i => (p i : ℂ) * ev (f i) T)
      (ev (schmidtWeightVector J e f p) (J.right.pull T)) := by
  let c := schmidtCoordinates f hf p hp hs
  let A := (schmidtAxis_orthogonal J he).linearIsometry
  have hinter : J.right.pull T (A c) = A (amplify Ω T c) := by
    have h₁ := ((schmidtAxis_orthogonal J he).hasSum_linearIsometry c).mapL (J.right.pull T)
    have h₂ := (schmidtAxis_orthogonal J he).hasSum_linearIsometry (amplify Ω T c)
    refine (h₁.congr_fun fun i => ?_).unique h₂
    change J.pair (e i) (T (c i)) = J.right.pull T (J.pair (e i) (c i))
    exact (J.second T (e i) (c i)).symm
  rw [← schmidtWeightVector_isometry J he hf hp hs]
  change HasSum _ ⟪A c, J.right.pull T (A c)⟫_ℂ
  rw [hinter, A.inner_map_map]
  refine (lp.hasSum_inner (𝕜 := ℂ) c (amplify Ω T c)).congr_fun fun i => ?_
  symm
  change ⟪(Real.sqrt (p i) : ℂ) • f i, T ((Real.sqrt (p i) : ℂ) • f i)⟫_ℂ = _
  rw [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

private theorem retained_mass_bounds {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (cap : ℝ) (i : Ω) :
    0 ≤ retainedSchmidtWeight p cap i ∧ retainedSchmidtWeight p cap i ≤ p i :=
  indicator_mass_bounds _ hp i

theorem retainedSchmidtWeight_le_cap {p : Ω → ℝ} {cap : ℝ} (hcap : 0 ≤ cap) (i : Ω) :
    retainedSchmidtWeight p cap i ≤ cap := by
  by_cases h : p i ≤ cap <;> simp [retainedSchmidtWeight, h, hcap]

/-- Erasing the oversized coefficients removes exactly their squared norm.
The retained vector is subnormalized when the original weights sum to one. -/
theorem schmidtWeightVector_cutoff (J : Split X Y Z) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (cap : ℝ) :
    ‖schmidtWeightVector J e f (retainedSchmidtWeight p cap)‖ ^ 2 ≤ 1 ∧
      ‖schmidtWeightVector J e f p -
        schmidtWeightVector J e f (retainedSchmidtWeight p cap)‖ ^ 2 =
          ∑' i, discardedSchmidtWeight p cap i := by
  let w := retainedSchmidtWeight p cap
  let d := discardedSchmidtWeight p cap
  have hw₀ (i) : 0 ≤ w i := (retained_mass_bounds hp cap i).1
  have hd₀ (i) : 0 ≤ d i := (indicator_mass_bounds _ hp i).1
  have hw : Summable w := indicator_mass_summable _ hp hs.summable
  have hd : Summable d := indicator_mass_summable _ hp hs.summable
  have hsplit : schmidtWeightVector J e f w + schmidtWeightVector J e f d =
      schmidtWeightVector J e f p := by
    apply ((schmidtWeightVector_hasSum J he hf hw₀ hw).add
      (schmidtWeightVector_hasSum J he hf hd₀ hd)).unique
    apply (schmidtWeightVector_hasSum J he hf hp hs.summable).congr_fun
    intro i
    by_cases hi : p i ≤ cap
    · simp [w, d, retainedSchmidtWeight, discardedSchmidtWeight, hi, not_lt_of_ge hi]
    · simp [w, d, retainedSchmidtWeight, discardedSchmidtWeight, hi, lt_of_not_ge hi]
  have hloss : schmidtWeightVector J e f p - schmidtWeightVector J e f w =
      schmidtWeightVector J e f d := by rw [← hsplit]; abel
  constructor
  · rw [schmidtWeightVector_norm_sq J he hf hw₀ hw, ← hs.tsum_eq]
    exact hw.tsum_le_tsum (fun i => (retained_mass_bounds hp cap i).2) hs.summable
  · rw [hloss, schmidtWeightVector_norm_sq J he hf hd₀ hd]

end SchmidtSeries


section Marginal

variable {f : Ω → Y.E}

/-- The unnormalized density operator obtained from the weighted Schmidt family. -/
def schmidtMarginal (f : Ω → Y.E) (p : Ω → ℝ) : Op Y :=
  ∑' i, (p i : ℂ) • outer (f i) (f i)

private theorem schmidtMarginal_summable (hf : Orthonormal ℂ f)
    {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    Summable (fun i => (p i : ℂ) • outer (f i) (f i)) := by
  apply Summable.of_norm
  have he (i) : ‖(p i : ℂ) • outer (f i) (f i)‖ = p i := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i), outer,
      InnerProductSpace.norm_rankOne, hf.1 i, one_mul, mul_one]
  simpa only [he] using hs

/-- Every vector sees the sum of the retained eigenvalues times its squared Schmidt
coordinates. The family can be incomplete in the ambient space. -/
theorem schmidtMarginal_diagonal (hf : Orthonormal ℂ f)
    {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (x : Y.E) :
    ev x (schmidtMarginal f p) = ((∑' i, p i * ‖⟪f i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  let entry := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ Y.E x)
  change entry (∑' i, (p i : ℂ) • outer (f i) (f i)) = _
  rw [entry.map_tsum (schmidtMarginal_summable hf hp hs), Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  change ⟪x, ((p i : ℂ) • outer (f i) (f i)) x⟫_ℂ = _
  rw [smul_apply, inner_smul_right, outer, diagonalSquares, Complex.ofReal_mul]

private theorem schmidt_form_le (hf : Orthonormal ℂ f)
    {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) {cap : ℝ} (hcap : 0 ≤ cap) (hbound : ∀ i, p i ≤ cap)
    (x : Y.E) : (∑' i, p i * ‖⟪f i, x⟫_ℂ‖ ^ 2) ≤ cap * ‖x‖ ^ 2 := by
  have hs := (hf.inner_products_summable x).mul_left cap
  have hle (i) : p i * ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ cap * ‖⟪f i, x⟫_ℂ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (sq_nonneg _)) hle hs
  refine (hsum.tsum_le_tsum hle hs).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hf.tsum_inner_products_le x) hcap

/-- A uniform cap on the retained weights is a positive-operator cap on the whole
second leg, including its orthogonal complement. -/
theorem schmidtMarginal_order (hf : Orthonormal ℂ f) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) {cap : ℝ} (hcap : 0 ≤ cap)
    (hbound : ∀ i, p i ≤ cap) :
    0 ≤ schmidtMarginal f p ∧ schmidtMarginal f p ≤ (cap : ℂ) • (1 : Op Y) := by
  let D := schmidtMarginal f p
  have hdiag (x : Y.E) :
      ⟪D x, x⟫_ℂ = ((∑' i, p i * ‖⟪f i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← ev, schmidtMarginal_diagonal hf hp hs, Complex.conj_ofReal]
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    apply (ContinuousLinearMap.isPositive_iff_complex D).mpr
    intro x
    change ((⟪D x, x⟫_ℂ).re : ℂ) = ⟪D x, x⟫_ℂ ∧ 0 ≤ (⟪D x, x⟫_ℂ).re
    rw [hdiag, Complex.ofReal_re]
    exact ⟨rfl, tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))⟩
  · rw [ContinuousLinearMap.le_def]
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro x
    let A : Op Y := (cap : ℂ) • 1 - D
    change ((⟪A x, x⟫_ℂ).re : ℂ) = ⟪A x, x⟫_ℂ ∧ 0 ≤ (⟪A x, x⟫_ℂ).re
    have he : ⟪A x, x⟫_ℂ =
        ((cap * ‖x‖ ^ 2 - ∑' i, p i * ‖⟪f i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [A]
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, hdiag, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    rw [he, Complex.ofReal_re]
    exact ⟨rfl, sub_nonneg.mpr (schmidt_form_le hf hp hcap hbound x)⟩

theorem schmidtMarginal_norm_le (hf : Orthonormal ℂ f) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) {cap : ℝ} (hcap : 0 ≤ cap)
    (hbound : ∀ i, p i ≤ cap) : ‖schmidtMarginal f p‖ ≤ cap := by
  obtain ⟨hpos, hle⟩ := schmidtMarginal_order hf hp hs hcap hbound
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hcap hpos).2
  have he : algebraMap ℝ (Op Y) cap = (cap : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rwa [he]

/-- The direct-series operator is the actual right marginal, tested by any vector
in the ambient second leg. -/
theorem schmidtWeightVector_rankOne_read {e : Ω → X.E} (J : Split X Y Z)
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (x : Y.E) :
    ev (schmidtWeightVector J e f p) (J.right.pull (outer x x)) =
      ev x (schmidtMarginal f p) := by
  rw [← (schmidtWeightVector_right_hasSum J he hf hp hs (outer x x)).tsum_eq,
    schmidtMarginal_diagonal hf hp hs, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [ev, outer, diagonalSquares, norm_inner_symm, Complex.ofReal_mul]

/-- A positive effect with finite diagonal trace on the selected family has reading
at most the weight cap times that trace. No assertion about an infinite trace is needed. -/
theorem schmidtWeightVector_effect_le {e : Ω → X.E} (J : Split X Y Z)
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) {cap : ℝ} (hbound : ∀ i, p i ≤ cap) (T : Op Y) (hT : 0 ≤ T)
    (htrace : Summable (fun i => (ev (f i) T).re)) :
    (ev (schmidtWeightVector J e f p) (J.right.pull T)).re ≤ cap * ∑' i, (ev (f i) T).re := by
  have hnonneg (i) : 0 ≤ (ev (f i) T).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right (f i)
  have hread := Complex.hasSum_re (schmidtWeightVector_right_hasSum J he hf hp hs T)
  simp only [Complex.re_ofReal_mul] at hread
  rw [← hread.tsum_eq, ← tsum_mul_left]
  exact hread.summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (hbound i) (hnonneg i))
    (htrace.mul_left cap)

end Marginal

section Conditional

variable {n : ℕ} {q : Fin n → ℝ} {residual : Ω → ℝ}

/-- Pointwise conditional pressure cap. The input is the common finite geometric list
with its independent residual law, realized in the supplied Schmidt families on a full split. -/
theorem conditionalSchmidt_cap (J : Split X Y Z)
    (e : (Fin n → ℕ) × Ω → X.E) (f : (Fin n → ℕ) × Ω → Y.E)
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (hr : ∀ i, 0 ≤ residual i) (hrSum : HasSum residual 1)
    {C R s η : ℝ} (hC : 0 < C) (hR : 0 < R) (hη : 0 < η)
    (hCount : (n : ℝ) ≤ C * R ^ 2)
    (hEntropy : s - η * R ^ 2 / 2 ≤ geometricProductEntropy q) :
    let p := conditionalSchmidtWeight q residual
    let cap := Real.exp (-s + η * R ^ 2)
    let kept := retainedSchmidtWeight p cap
    let vc := schmidtWeightVector J e f kept
    let D := schmidtMarginal f kept
    ‖vc‖ ^ 2 ≤ 1 ∧
      ‖schmidtWeightVector J e f p - vc‖ ^ 2 ≤ Real.exp (-(η ^ 2 * R ^ 2) / (32 * C)) ∧
      ‖D‖ ≤ cap ∧ (0 ≤ D ∧ D ≤ (cap : ℂ) • (1 : Op Y)) ∧
      ∀ x : Y.E, ev vc (J.right.pull (outer x x)) = ev x D := by
  dsimp only
  let p := conditionalSchmidtWeight q residual
  let cap := Real.exp (-s + η * R ^ 2)
  let kept := retainedSchmidtWeight p cap
  have hp := conditionalSchmidtWeight_nonneg hq hr
  have hsum := conditionalSchmidtWeight_hasSum hq hr hrSum
  have hkeep₀ (i) : 0 ≤ kept i := (retained_mass_bounds hp cap i).1
  have hkeep : Summable kept := indicator_mass_summable _ hp hsum.summable
  have hcap : 0 ≤ cap := Real.exp_nonneg _
  have hbound (i) : kept i ≤ cap := retainedSchmidtWeight_le_cap hcap i
  have hcut := schmidtWeightVector_cutoff J he hf hp hsum cap
  refine ⟨hcut.1, hcut.2.trans_le
    (conditionalSchmidtWeight_cutoff_loss hq hr hrSum hC hR hη hCount hEntropy),
    schmidtMarginal_norm_le hf hkeep₀ hkeep hcap hbound,
    schmidtMarginal_order hf hkeep₀ hkeep hcap hbound, ?_⟩
  exact schmidtWeightVector_rankOne_read J he hf hkeep₀ hkeep

end Conditional

end QG.Scalar.Binding
