import QG.ScalarModel.Communication
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFlagEntropy
import QG.Scalar.BlackHoles.Records.Memory.ProductEntropy

/-! The canonical relative information of a finite extraction. -/

noncomputable section
open InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace ComplexOrder ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

variable {H : Hilbert}

private abbrev ActiveColumn (ρ : State H) := {i : ℕ // ρ.vec i ≠ 0}

private def unitColumn (ρ : State H) (i : ActiveColumn ρ) : H.E :=
  NormedSpace.normalize (ρ.vec i)

private theorem unitColumn_orthonormal {ρ r : State H} (hr : Diagonalizes ρ r) :
    Orthonormal ℂ (unitColumn r) := by
  refine ⟨fun i => NormedSpace.norm_normalize i.property, fun i j hij => ?_⟩
  have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  simp only [unitColumn, NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, hr.2 _ _ hne, mul_zero]

private theorem scale_unitColumn (r : State H) (i : ActiveColumn r) :
    (‖r.vec i‖ : ℂ) • unitColumn r i = r.vec i := by
  rw [Complex.coe_smul, unitColumn, NormedSpace.norm_smul_normalize]

private theorem tsum_active {ρ : State H} [Fintype (ActiveColumn ρ)]
    {M : Type} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (f : ℕ → M) (hf : ∀ i, ρ.vec i = 0 → f i = 0) :
    (∑' i, f i) = ∑ i : ActiveColumn ρ, f i := by
  apply HasSum.tsum_eq
  apply (Subtype.val_injective (p := fun i => ρ.vec i ≠ 0)).hasSum_iff ?_ |>.mp
  · exact hasSum_fintype _
  · intro i hi
    apply hf
    by_contra hn
    exact hi ⟨⟨i, hn⟩, rfl⟩

private theorem read_active {ρ r : State H} [Fintype (ActiveColumn r)]
    (hr : Diagonalizes ρ r) (B : Op H) :
    ρ.read B = ∑ i : ActiveColumn r, (wt r i : ℂ) * ⟪unitColumn r i, B (unitColumn r i)⟫_ℂ := by
  rw [hr.1, Density.read, tsum_active (ρ := r) _ (fun i hi => by simp [hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← scale_unitColumn r i]
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, wt, pow_two]

private theorem densityOperator_same_read {ρ r : State H} (h : SameState ρ r) :
    densityOperator ρ = densityOperator r := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [densityOperator_entry, densityOperator_entry, h]

private theorem densityOperator_apply_trace (r : State H) (x : H.E) :
    densityOperator r x = ∑' j, ⟪r.vec j, x⟫_ℂ • r.vec j := by
  let evx : Op H →L[ℂ] H.E := ContinuousLinearMap.apply ℂ H.E x
  have hs : Summable (fun j => rankOne ℂ (r.vec j) (r.vec j)) := by
    apply Summable.of_norm
    simpa only [norm_rankOne, ← pow_two] using r.trace_one.summable
  change evx (∑' j, rankOne ℂ (r.vec j) (r.vec j)) = _
  rw [evx.map_tsum hs]
  exact tsum_congr fun j => rankOne_apply (r.vec j) (r.vec j) x

private theorem densityOperator_vec {ρ r : State H} (hr : Diagonalizes ρ r) (i : ℕ) :
    densityOperator ρ (r.vec i) = (wt r i : ℂ) • r.vec i := by
  rw [densityOperator_same_read hr.1, densityOperator_apply_trace, tsum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, wt, Complex.ofReal_pow]
  · intro j hji
    rw [hr.2 j i hji, zero_smul]

private theorem densityOperator_unitColumn {ρ r : State H} (hr : Diagonalizes ρ r)
    (i : ActiveColumn r) :
    densityOperator ρ (unitColumn r i) = (wt r i : ℂ) • unitColumn r i := by
  simp only [unitColumn, NormedSpace.normalize, ← Complex.coe_smul, map_smul,
    densityOperator_vec hr]
  exact smul_comm _ _ _

private theorem densityOperator_annihilates {ρ r : State H} (hr : Diagonalizes ρ r)
    (x : H.E) (hx : ∀ i, ⟪r.vec i, x⟫_ℂ = 0) : densityOperator ρ x = 0 := by
  rw [densityOperator_same_read hr.1, densityOperator_apply_trace]
  simp only [hx, zero_smul, tsum_zero]

private def basisOperator {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H.E)
    (f : ι → ℝ) : Op H :=
  ∑ j, (f j : ℂ) • outer (b j) (b j)

private theorem basisOperator_coord {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.E) (f : ι → ℝ) (x : H.E) (i : ι) :
    ⟪b i, basisOperator b f x⟫_ℂ = (f i : ℂ) * ⟪b i, x⟫_ℂ := by
  simpa only [basisOperator, sum_apply, smul_apply, outer, rankOne_apply, smul_smul] using
    b.orthonormal.inner_right_fintype (fun j => (f j : ℂ) * ⟪b j, x⟫_ℂ) i

private theorem basisOperator_apply_basis {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.E) (f : ι → ℝ) (i : ι) :
    basisOperator b f (b i) = (f i : ℂ) • b i := by
  apply b.repr.injective
  ext j
  simp only [b.repr_apply_apply, basisOperator_coord, inner_smul_right]
  by_cases h : j = i
  · subst j
    rfl
  · rw [b.inner_eq_zero h, mul_zero, mul_zero]

private theorem densityOperator_eq_basisOperator {ι : Type} [Fintype ι]
    (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (h : ∀ B : Op H, ρ.read B = ∑ j, (p j : ℂ) * ⟪b j, B (b j)⟫_ℂ) :
    densityOperator ρ = basisOperator b p := by
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  change densityOperator ρ (b j) = basisOperator b p (b j)
  exact (densityOperator_apply_of_spectral_read ρ b p h j).trans (basisOperator_apply_basis b p j).symm

private theorem coord_eq_zero_of_eigenvalue_ne {ι : Type} [Fintype ι]
    {ρ : State H} (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (h : ∀ B : Op H, ρ.read B = ∑ j, (p j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    {x : H.E} {t : ℝ} (ht : densityOperator ρ x = (t : ℂ) • x) (j : ι) (hj : p j ≠ t) :
    ⟪b j, x⟫_ℂ = 0 := by
  have he := congrArg (fun y => ⟪b j, y⟫_ℂ) ht
  rw [densityOperator_eq_basisOperator ρ b p h, basisOperator_coord, inner_smul_right] at he
  exact (mul_eq_zero.mp (show ((p j : ℂ) - (t : ℂ)) * ⟪b j, x⟫_ℂ = 0 by
    rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hj))

private theorem basisOperator_on_eigen {ι : Type} [Fintype ι]
    {ρ : State H} (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (h : ∀ B : Op H, ρ.read B = ∑ j, (p j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    {x : H.E} {t : ℝ} (ht : densityOperator ρ x = (t : ℂ) • x) (g : ℝ → ℝ) :
    basisOperator b (g ∘ p) x = (g t : ℂ) • x := by
  apply b.repr.injective
  ext j
  simp only [b.repr_apply_apply, basisOperator_coord, inner_smul_right, Function.comp_apply]
  by_cases hq : p j = t
  · rw [hq]
  · rw [coord_eq_zero_of_eigenvalue_ne b p h ht j hq, mul_zero, mul_zero]

private theorem read_basisOperator_re {ι : Type} [Fintype ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (f : ι → ℝ) :
    (ρ.read (basisOperator b f)).re = ∑ j, f j * basisProb ρ b j := by
  change (readFunctional ρ (∑ j, (f j : ℂ) • outer (b j) (b j))).re = _
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

private theorem entropy_eq_spectral_sum {ι : Type} [Fintype ι] [FiniteDimensional ℂ H.E]
    (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    (h : ∀ B : Op H, ρ.read B = ∑ j, (p j : ℂ) * ⟪b j, B (b j)⟫_ℂ) :
    entropy ρ = ∑ j, entropyWeight (p j) := by
  let e := Fintype.equivFin ι
  have he := entropy_spectral ρ (b.reindex e) (p ∘ e.symm) (fun j => hp (e.symm j))
    ((e.symm.sum_comp p).trans hp₁) (fun B => by
      simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using
        (h B).trans (e.symm.sum_comp (fun j => (p j : ℂ) * ⟪b j, B (b j)⟫_ℂ)).symm)
  exact (entropyRead_unique (finiteEntropy ρ) he).trans (e.symm.sum_comp (entropyWeight ∘ p))

private theorem entropy_eq_active_sum {ρ r : State H} [FiniteDimensional ℂ H.E]
    [Fintype (ActiveColumn r)] (hr : Diagonalizes ρ r) :
    entropy ρ = ∑ i : ActiveColumn r, entropyWeight (wt r i) := by
  obtain ⟨b,p,hp,hp₁,h⟩ := finiteSpectral ρ
  let B := basisOperator b (Real.log ∘ p)
  have hA (i : ActiveColumn r) : B (unitColumn r i) =
      (Real.log (wt r i) : ℂ) • unitColumn r i :=
    basisOperator_on_eigen b p h (densityOperator_unitColumn hr i) Real.log
  have hleft : -(ρ.read B).re = entropy ρ := by
    rw [entropy_eq_spectral_sum ρ b p hp hp₁ h]
    change -(ρ.read (basisOperator b (Real.log ∘ p))).re = _
    rw [read_basisOperator_re]
    simp only [Function.comp_apply, basisProb_of_read ρ b p h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold entropyWeight; ring
  have hright : -(ρ.read B).re = ∑ i : ActiveColumn r, entropyWeight (wt r i) := by
    rw [read_active hr B, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, inner_smul_right, inner_self_eq_norm_sq_to_K, (unitColumn_orthonormal hr).1,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold entropyWeight
    ring
  exact hleft.symm.trans hright


private theorem basisProb_zero_coord {ρ r : State H} (hr : Diagonalizes ρ r)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H.E) (j : ι)
    (hz : basisProb ρ b j = 0) (i : ℕ) : ⟪b j, r.vec i⟫_ℂ = 0 := by
  have hsum : (∑' k, ‖⟪b j, r.vec k⟫_ℂ‖ ^ 2) = 0 := by
    rw [basisProb, hr.1, Density.read] at hz
    simpa only [outer, diagonalSquares, ← Complex.ofReal_tsum, Complex.ofReal_re] using hz
  have hle := (rowSquares r.trace_one.summable (b j)).le_tsum i (fun k _ => sq_nonneg _)
  rw [hsum] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪b j, r.vec i⟫_ℂ])

private theorem supported_inner_eq_zero {ι : Type} [Fintype ι] {σ : State H}
    (b : OrthonormalBasis ι ℂ H.E) (q : ι → ℝ)
    (hσ : ∀ B : Op H, σ.read B = ∑ j, (q j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    {x z : H.E} (hx : ∀ j, q j = 0 → ⟪b j,x⟫_ℂ = 0)
    (hz : densityOperator σ z = 0) : ⟪x,z⟫_ℂ = 0 := by
  have hz' : densityOperator σ z = ((0 : ℝ) : ℂ) • z := by simpa using hz
  conv_lhs => rw [← b.sum_repr' z]
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : q j = 0
  · rw [← inner_conj_symm x (b j), hx j hj, map_zero, mul_zero]
  · rw [coord_eq_zero_of_eigenvalue_ne b q hσ hz' j hj, zero_mul]

private theorem crossWeight_right_active (r s : State H) (i : ℕ) (j : ActiveColumn s) :
    crossWeight r s i j = ‖⟪unitColumn s j, r.vec i⟫_ℂ‖ ^ 2 := by
  have he : ‖⟪s.vec j, r.vec i⟫_ℂ‖ ^ 2 =
      ‖s.vec j‖ ^ 2 * ‖⟪unitColumn s j, r.vec i⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [← scale_unitColumn s j]
    rw [inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  rw [crossWeight, norm_inner_symm, he, mul_comm, wt, mul_div_cancel_right₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr j.property)

set_option maxHeartbeats 500000 in
private theorem finite_column_log_and_mass {ι : Type} [Fintype ι] {σ r s : State H}
    [Fintype (ActiveColumn s)] (hs : Diagonalizes σ s)
    (b : OrthonormalBasis ι ℂ H.E) (q : ι → ℝ)
    (hσ : ∀ B : Op H, σ.read B = ∑ j, (q j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    (i : ℕ) (hx : ∀ j, q j = 0 → ⟪b j,r.vec i⟫_ℂ = 0) :
    (∑ j : ActiveColumn s, crossWeight r s i j) = wt r i ∧
      (⟪r.vec i, basisOperator b (Real.log ∘ q) (r.vec i)⟫_ℂ).re =
        ∑ j : ActiveColumn s, crossWeight r s i j * Real.log (wt s j) := by
  let x := r.vec i
  let v := unitColumn s
  let z : H.E := ∑ j : ActiveColumn s, ⟪v j,x⟫_ℂ • v j
  have hz (j : ActiveColumn s) : ⟪v j,z⟫_ℂ = ⟪v j,x⟫_ℂ :=
    (unitColumn_orthonormal hs).inner_right_fintype (fun j => ⟪v j,x⟫_ℂ) j
  have hres : densityOperator σ (x-z) = 0 := by
    apply densityOperator_annihilates hs
    intro j
    by_cases hj : s.vec j = 0
    · simp [hj]
    · let k : ActiveColumn s := ⟨j,hj⟩
      have he : s.vec j = (‖s.vec k‖ : ℂ) • v k := (scale_unitColumn s k).symm
      rw [he, inner_smul_left, inner_sub_right, hz k, sub_self, mul_zero]
  have hxres := supported_inner_eq_zero b q hσ hx hres
  rw [inner_sub_right, sub_eq_zero] at hxres
  have hweight (j : ActiveColumn s) :
      ⟪x, ⟪v j,x⟫_ℂ • v j⟫_ℂ = (crossWeight r s i j : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm x (v j), Complex.mul_conj',
      crossWeight_right_active, Complex.ofReal_pow]
  constructor
  · have hsum : ⟪x,z⟫_ℂ = ((∑ j : ActiveColumn s, crossWeight r s i j : ℝ) : ℂ) := by
      simp only [z, inner_sum, hweight, Complex.ofReal_sum]
    exact Complex.ofReal_injective <| hsum.symm.trans <| hxres.symm.trans <| by
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_pow, x, wt]
  · let L := basisOperator b (Real.log ∘ q)
    change (⟪x,L x⟫_ℂ).re = _
    have he : L x = L z := by
      have he' : densityOperator σ (x-z) = ((0 : ℝ) : ℂ) • (x-z) := by simpa using hres
      have hL := basisOperator_on_eigen b q hσ he' Real.log
      change L (x-z) = _ at hL
      simpa only [map_sub, Real.log_zero, Complex.ofReal_zero, zero_smul, sub_eq_zero] using hL
    have hspec (j : ActiveColumn s) : L (v j) = (Real.log (wt s j) : ℂ) • v j :=
      basisOperator_on_eigen b q hσ (densityOperator_unitColumn hs j) Real.log
    rw [he]
    change (⟪x, L (∑ j : ActiveColumn s, ⟪v j,x⟫_ℂ • v j)⟫_ℂ).re = _
    rw [map_sum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hspec, smul_comm, inner_smul_right, hweight, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]

private theorem ofReal_sum_sub_parts {ι : Type} [Fintype ι] (D : ι → ℝ) :
    (∑ j, ENNReal.ofReal (D j)) - (∑ j, ENNReal.ofReal (-D j)) = ENNReal.ofReal (∑ j, D j) := by
  let P (j : ι) := max (D j) 0
  let N (j : ι) := max (-D j) 0
  have hp (j : ι) : 0 ≤ P j := le_max_right _ _
  have hn (j : ι) : 0 ≤ N j := le_max_right _ _
  have hd (j : ι) : P j - N j = D j := by
    rcases le_total 0 (D j) with h | h
    · simp [P, N, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [P, N, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hpos (j : ι) : ENNReal.ofReal (D j) = ENNReal.ofReal (P j) := by
    rcases le_total 0 (D j) with h | h
    · simp [P, max_eq_left h]
    · simp [P, max_eq_right h, ENNReal.ofReal_eq_zero.mpr h]
  have hneg (j : ι) : ENNReal.ofReal (-D j) = ENNReal.ofReal (N j) := by
    rcases le_total 0 (-D j) with h | h
    · simp [N, max_eq_left h]
    · simp [N, max_eq_right h, ENNReal.ofReal_eq_zero.mpr h]
  simp only [hpos, hneg]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j),
    ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun j _ => hn j),
    ← Finset.sum_sub_distrib]
  simp only [hd]

set_option maxHeartbeats 700000 in
private theorem finite_diagonalRelative_eq {ι : Type} [Fintype ι] [FiniteDimensional ℂ H.E]
    (ρ σ r s : State H) (hr : Diagonalizes ρ r) (hs : Diagonalizes σ s)
    (b : OrthonormalBasis ι ℂ H.E) (q : ι → ℝ)
    (hq : ∀ B : Op H, σ.read B = ∑ j, (q j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    (hzero : ∀ j, q j = 0 → basisProb ρ b j = 0) :
    diagonalRelative r s =
      ENNReal.ofReal (-(∑ j, basisProb ρ b j * Real.log (q j)) - entropy ρ) := by
  let : Finite (ActiveColumn r) := (unitColumn_orthonormal hr).linearIndependent.finite
  let : Fintype (ActiveColumn r) := Fintype.ofFinite _
  let : Finite (ActiveColumn s) := (unitColumn_orthonormal hs).linearIndependent.finite
  let : Fintype (ActiveColumn s) := Fintype.ofFinite _
  let D (i j : ℕ) := crossWeight r s i j * (Real.log (wt r i) - Real.log (wt s j))
  have hcol i := finite_column_log_and_mass hs b q hq i
    (fun j hj => basisProb_zero_coord hr b j (hzero j hj) i)
  have hcont : contained r s := by
    intro i
    rw [tsum_active (ρ := s) (crossWeight r s i) (fun j hj => by simp [crossWeight, hj])]
    exact (hcol i).1
  have hrestrict (f : ℝ → ℝ≥0∞) (hf : f 0 = 0) :
      (∑' z : ℕ × ℕ, f (D z.1 z.2)) =
        ∑ ij : ActiveColumn r × ActiveColumn s, f (D ij.1 ij.2) := by
    rw [ENNReal.tsum_prod', Fintype.sum_prod_type]
    rw [tsum_active (ρ := r) (fun i => ∑' j, f (D i j)) (fun i hi => by
      simp [D, crossWeight, hi, hf])]
    exact Finset.sum_congr rfl fun i _ =>
      tsum_active (ρ := s) (fun j => f (D i j)) (fun j hj => by simp [D, crossWeight, hj, hf])
  have hlogRead : (ρ.read (basisOperator b (Real.log ∘ q))).re =
      ∑ i : ActiveColumn r, ∑ j : ActiveColumn s, crossWeight r s i j * Real.log (wt s j) := by
    rw [hr.1, Density.read, tsum_active (ρ := r) _
      (fun i hi => by simp [hi]), Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => (hcol i).2
  have hD : (∑ ij : ActiveColumn r × ActiveColumn s, D ij.1 ij.2) =
      -(∑ j, basisProb ρ b j * Real.log (q j)) - entropy ρ := by
    rw [Fintype.sum_prod_type, entropy_eq_active_sum hr]
    have hsplit (i : ActiveColumn r) :
        (∑ j : ActiveColumn s, D i j) =
          -entropyWeight (wt r i) -
            ∑ j : ActiveColumn s, crossWeight r s i j * Real.log (wt s j) := by
      simp only [D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hcol i).1,
        entropyWeight, neg_mul, neg_neg]
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hlogRead]
    rw [read_basisOperator_re]
    simp only [Function.comp_apply]
    have hswap : (∑ j, Real.log (q j) * basisProb ρ b j) =
        ∑ j, basisProb ρ b j * Real.log (q j) :=
      Finset.sum_congr rfl fun j _ => mul_comm (Real.log (q j)) (basisProb ρ b j)
    simp only [hswap, sub_eq_add_neg, add_comm]
  rw [diagonalRelative, ite_eq_left hcont]
  change (∑' z : ℕ × ℕ, ENNReal.ofReal (D z.1 z.2)) -
    (∑' z : ℕ × ℕ, ENNReal.ofReal (-D z.1 z.2)) = _
  rw [hrestrict ENNReal.ofReal ENNReal.ofReal_zero,
    hrestrict (fun d => ENNReal.ofReal (-d)) (by simp), ofReal_sum_sub_parts, hD]

/-- Canonical finite relative information in any supplied spectral basis of the comparison.
The support condition uses the actual input readings on the zero-weight basis projections. -/
theorem finite_relative_eq_of_spectral_read {ι : Type} [Fintype ι] [FiniteDimensional ℂ H.E]
    (ρ σ : State H) (b : OrthonormalBasis ι ℂ H.E) (q : ι → ℝ)
    (hq : ∀ B : Op H, σ.read B = ∑ j, (q j : ℂ) * ⟪b j, B (b j)⟫_ℂ)
    (hzero : ∀ j, q j = 0 → basisProb ρ b j = 0) :
    relative ρ σ = ENNReal.ofReal (-(∑ j, basisProb ρ b j * Real.log (q j)) - entropy ρ) := by
  unfold relative
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun s =>
      (finite_diagonalRelative_eq ρ σ r.val s.val r.property s.property b q hq hzero).le
  · obtain ⟨r,hr⟩ := finiteDiagonalizes ρ
    obtain ⟨s,hs⟩ := finiteDiagonalizes σ
    rw [← finite_diagonalRelative_eq ρ σ r s hr hs b q hq hzero]
    exact le_iSup_of_le (⟨r, hr⟩ : {t // Diagonalizes ρ t})
      (le_iSup (fun t : {t // Diagonalizes σ t} => diagonalRelative r t.val) ⟨s, hs⟩)


-- Expand an arbitrary bounded test in rank-one units as in Records/ProductEntropy.
private theorem read_of_basis_entries {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ i j, ρ.read (outer (b i) (b j)) = if i = j then (p i : ℂ) else 0)
    (T : Op H) : ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  have hexpand : T = ∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ • outer (b i) (b j) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      T x = T (∑ j, ⟪b j, x⟫_ℂ • b j) := by rw [b.sum_repr']
      _ = ∑ j, ⟪b j, x⟫_ℂ • T (b j) := by simp only [map_sum, map_smul]
      _ = _ := by
        simp only [sum_apply, smul_apply, outer, rankOne_apply, smul_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← b.sum_repr' (T (b j)), Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  change readFunctional ρ T = _
  conv_lhs => rw [hexpand]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ * ρ.read (outer (b i) (b j))) = _
  simp only [hr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem read_outer_of_spectral {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) (i j : ι) :
    ρ.read (outer (b i) (b j)) = if i = j then (p i : ℂ) else 0 := by
  rw [hr, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [outer, rankOne_apply]
    · simp [outer, rankOne_apply, b.inner_eq_ite, h, Ne.symm h]
  · intro k _ hk
    simp only [outer, rankOne_apply, inner_smul_right, b.inner_eq_zero hk, mul_zero]
  · simp

private theorem entropy_same_read {ρ σ : State H} [FiniteDimensional ℂ H.E] (h : SameState ρ σ) :
    entropy ρ = entropy σ := by
  obtain ⟨b,p,hp,hp₁,hr⟩ := finiteSpectral σ
  rw [entropy_eq_spectral_sum σ b p hp hp₁ hr]
  exact entropy_eq_spectral_sum ρ b p hp hp₁ (fun B => (h B).trans (hr B))

section Split

variable {A R E : Hilbert} [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ R.E]

set_option maxHeartbeats 800000 in
/-- Relative information of the actual product of the actual marginals on a finite split. -/
theorem finite_relative_product_marginals (Y : Split A R E) (τ σ : State E)
    (a : State A) (b : State R) (ha : Reduced Y.left.pull τ a) (hb : Reduced Y.right.pull τ b)
    (hprod : productState Y a b σ) :
    relative τ σ = ENNReal.ofReal (splitEntropyInformation Y τ) := by
  obtain ⟨u,p,hp,hp₁,hu⟩ := finiteSpectral a
  obtain ⟨v,q,hq,hq₁,hv⟩ := finiteSpectral b
  let β := productBasis Y u v
  let : FiniteDimensional ℂ E.E := β.toBasis.finiteDimensional_of_finite
  let f (ij : Fin (Module.finrank ℂ A.E) × Fin (Module.finrank ℂ R.E)) := p ij.1 * q ij.2
  let g := basisProb τ β
  have hread : ∀ T : Op E, σ.read T = ∑ ij, (f ij : ℂ) * ⟪β ij, T (β ij)⟫_ℂ := by
    apply read_of_basis_entries σ β f
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [β, productBasis_apply, split_outer_product]
    rw [hprod, read_outer_of_spectral a u p hu, read_outer_of_spectral b v q hv]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [Prod.ext_iff, hik, hjl, f, Complex.ofReal_mul]
  have hl (i) : ∑ j, g (i,j) = p i :=
    (productBasis_prob_left Y u v ha i).trans (basisProb_of_read a u p hu i)
  have hr (j) : ∑ i, g (i,j) = q j :=
    (productBasis_prob_right Y u v hb j).trans (basisProb_of_read b v q hv j)
  have hzl (i j) (hi : p i = 0) : g (i,j) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun j' _ => basisProb_nonneg τ β (i,j'))
      (Finset.mem_univ j)).trans_eq ((hl i).trans hi)) (basisProb_nonneg τ β (i,j))
  have hzr (i j) (hj : q j = 0) : g (i,j) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun i' _ => basisProb_nonneg τ β (i',j))
      (Finset.mem_univ i)).trans_eq ((hr j).trans hj)) (basisProb_nonneg τ β (i,j))
  have hzero (ij) (h : f ij = 0) : g ij = 0 := by
    rcases mul_eq_zero.mp h with hi | hj
    · exact hzl _ _ hi
    · exact hzr _ _ hj
  have hlog (ij) : g ij * Real.log (f ij) =
      g ij * Real.log (p ij.1) + g ij * Real.log (q ij.2) := by
    by_cases hi : p ij.1 = 0
    · simp only [hzl _ _ hi, zero_mul, add_zero]
    by_cases hj : q ij.2 = 0
    · simp only [hzr _ _ hj, zero_mul, add_zero]
    change g ij * Real.log (p ij.1 * q ij.2) = _
    rw [Real.log_mul hi hj, mul_add]
  have hlogs : (∑ ij, g ij * Real.log (f ij)) =
      (∑ i, p i * Real.log (p i)) + ∑ j, q j * Real.log (q j) := by
    simp only [hlog, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.sum_mul, hl]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by simp only [← Finset.sum_mul, hr]
  have hsameA : SameState a (channelState Y.left τ).choose :=
    fun B => (ha B).trans ((channelState Y.left τ).choose_spec B)
  have hsameR : SameState b (channelState Y.right τ).choose :=
    fun B => (hb B).trans ((channelState Y.right τ).choose_spec B)
  rw [finite_relative_eq_of_spectral_read τ σ β f hread hzero]
  change ENNReal.ofReal (-(∑ ij, g ij * Real.log (f ij)) - entropy τ) =
    ENNReal.ofReal (entropy (channelState Y.left τ).choose +
      entropy (channelState Y.right τ).choose - entropy τ)
  rw [hlogs, ← entropy_same_read hsameA, ← entropy_same_read hsameR,
    entropy_eq_spectral_sum a u p hp hp₁ hu, entropy_eq_spectral_sum b v q hq hq₁ hv]
  simp only [entropyWeight, neg_mul, Finset.sum_neg_distrib, neg_add]

/-- The finite dyad-flag entropy expression gives exactly the original canonical
quantum information value, for every admissible marginal and product witness. -/
theorem quantumInfo_iff_splitEntropyInformation (Y : Split A R E) (τ : State E) (I : ℝ≥0∞) :
    Comm.quantumInfo Y τ I ↔ I = ENNReal.ofReal (splitEntropyInformation Y τ) := by
  constructor
  · rintro ⟨a,b,σ,ha,hb,hprod,hI⟩
    exact hI.symm.trans (finite_relative_product_marginals Y τ σ a b ha hb hprod)
  · intro hI
    obtain ⟨a,ha⟩ := channelState Y.left τ
    obtain ⟨b,hb⟩ := channelState Y.right τ
    obtain ⟨σ,hprod⟩ := independentState Y a b
    refine ⟨a,b,σ,fun B => (ha B).symm,fun B => (hb B).symm,hprod,?_⟩
    rw [hI]
    exact finite_relative_product_marginals Y τ σ a b
      (fun B => (ha B).symm) (fun B => (hb B).symm) hprod

end Split
end QG.Scalar.Laboratory
