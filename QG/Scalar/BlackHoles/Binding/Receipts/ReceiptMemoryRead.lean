import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import QG.Spectral.SumGraph

/-! The lower-edge occupation bill on the actual memory of the ordinary receipt. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptMemoryRead

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.ExchangeAdmission (finishNorm finishIso finishIso_apply)
open QG.Scalar.Binding.ReceiptFreeCharge (coordinates coordinates_pair)
open private swapBasis swap_diagonal swap_price_nonnegative jointEnergy cut_snd stateLaw_of_cut jointEnergy_bounded attach bounded_const_apply
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private pureMean from QG.Canonical.BlackHoles.ExchangeAdmission

section Occupation

variable {d : ℕ}

private def occupationWeight (z : Fin d → ℂ) (n : Fin d → ℕ) : ℝ :=
  ∏ i, ‖z i‖ ^ (2 * n i) / (n i).factorial

private theorem occupationWeight_eq (z : Fin d → ℂ) (n : Fin d → ℕ) :
    occupationWeight z n = ‖∏ i, z i ^ n i / (Real.sqrt (n i).factorial : ℂ)‖ ^ 2 := by
  rw [norm_prod, ← Finset.prod_pow]
  unfold occupationWeight
  apply Finset.prod_congr rfl
  intro i _
  simp only [norm_div, norm_pow, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm 2]

private def raise (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  Function.update n i (n i + 1)

private theorem raise_injective (i : Fin d) : Function.Injective (raise i) := by
  intro n m h
  funext j
  by_cases hj : j = i
  · subst j
    have hi := congrFun h i
    simpa only [raise, Function.update_self, Nat.add_right_cancel_iff] using hi
  · have hj' := congrFun h j
    simpa only [raise, Function.update_of_ne hj] using hj'

private theorem positive_in_range_raise (i : Fin d) (n : Fin d → ℕ) (h : n i ≠ 0) :
    n ∈ range (raise i) := by
  refine ⟨Function.update n i (n i - 1), funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp [raise, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
  · simp [raise, Function.update_of_ne hj]

private theorem weighted_raise (z : Fin d → ℂ) (i : Fin d) (n : Fin d → ℕ) :
    ((raise i n i : ℕ) : ℝ) * occupationWeight z (raise i n) =
      ‖z i‖ ^ 2 * occupationWeight z n := by
  have h := Finset.mem_univ i
  unfold occupationWeight
  rw [← Finset.mul_prod_erase Finset.univ _ h, ← Finset.mul_prod_erase Finset.univ _ h]
  have hprod :
      (∏ j ∈ Finset.univ.erase i, ‖z j‖ ^ (2 * raise i n j) / (raise i n j).factorial) =
        ∏ j ∈ Finset.univ.erase i, ‖z j‖ ^ (2 * n j) / (n j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [raise, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  simp only [raise, Function.update_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.mul_add, pow_add, mul_one]
  have hfac : (0 : ℝ) < (n i).factorial := by positivity
  have hn : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
  field_simp

private theorem occupation_firstMoment (z : Fin d → ℂ) {M : ℝ}
    (h : HasSum (occupationWeight z) M) (i : Fin d) :
    HasSum (fun n : Fin d → ℕ => (n i : ℝ) * occupationWeight z n) (‖z i‖ ^ 2 * M) := by
  refine ((raise_injective i).hasSum_iff ?_).mp ?_
  · intro n hn
    have hz : n i = 0 := by by_contra hi; exact hn (positive_in_range_raise i n hi)
    simp [hz]
  · exact (h.mul_left (‖z i‖ ^ 2)).congr_fun (fun n => weighted_raise z i n)

end Occupation

section Receipt

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {L : Catch s R T a₁ a₂} {H : Harmonics}

/-- The lower-edge energy of one quantum at the given receipt address. -/
def unitPrice (L : Catch s R T a₁ a₂) (c : Constants) (i : Fin L.count) : ℝ :=
  c.mass * (s.edges (L.address i).1).A / R

/-- The memory price of a normalized coherent vector. -/
def coherentPrice (L : Catch s R T a₁ a₂) (c : Constants) (z : Fin L.count → ℂ) : ℝ :=
  ∑ i, unitPrice L c i * ‖z i‖ ^ 2

private theorem occupation_price_eq (n : Fin L.count → ℕ) :
    c.mass * L.charge n = ∑ i, unitPrice L c i * (n i : ℝ) := by
  simp only [Catch.charge, unitPrice, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable (W : Swap x H L)

private theorem swapBasis_apply (n : Fin L.count → ℕ) : swapBasis W n = W.basis n := by
  unfold swapBasis
  rw [HilbertBasis.coe_mk]

/-- The original occupation series gives the exact unnormalized coherent memory moment. -/
theorem coherent_occupationPrice (z : Fin L.count → ℂ) :
    HasSum (fun n : Fin L.count → ℕ => (c.mass * L.charge n) * ‖⟪W.basis n, W.mem z⟫_ℂ‖ ^ 2)
      (‖W.mem z‖ ^ 2 * coherentPrice L c z) := by
  have h : HasSum (occupationWeight z) (‖W.mem z‖ ^ 2) :=
    (basisSquares (swapBasis W) (W.mem z)).congr_fun (fun n => by
      rw [swapBasis_apply, W.coherent, occupationWeight_eq])
  have hi (i : Fin L.count) := (occupation_firstMoment z h i).mul_left (unitPrice L c i)
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
  convert hs using 1
  · funext n
    rw [occupation_price_eq, Finset.sum_mul, W.coherent, ← occupationWeight_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [coherentPrice, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The memory energy measured on the original joint carrier. -/
def resolution : Spectrum W.kit.H :=
  (marginal (jointEnergy W.kit.split (swapBasis W) x.D.energy (fun n => c.mass * L.charge n))
    measurable_snd).spectral

/-- The residual field vector in each of the actual memory occupation sectors. -/
def column (v : W.kit.H.E) (n : Fin L.count → ℕ) : x.H.E :=
  coordinates W.kit.split (swapBasis W) v n

theorem resolution_pull {D : Set ℝ} (hD : MeasurableSet D) :
    (resolution W).P D = W.kit.split.right.pull (W.kit.A.P D) :=
  cut_snd W.kit.split (swapBasis W) x.D.energy _ (swap_diagonal W) hD

/-- The actual memory law on any joint vector, including entangled vectors
and repeated occupation prices. -/
theorem resolution_law (v : W.kit.H.E) :
    (resolution W).law v = Measure.sum (fun n : Fin L.count → ℕ =>
      ENNReal.ofReal (‖column W v n‖ ^ 2) • Measure.dirac (c.mass * L.charge n)) := by
  refine directSumLaw (U := coordinates W.kit.split (swapBasis W)) ?_ v
  intro D hD y n
  change column W ((resolution W).P D y) n = _
  rw [← boundedInd _ hD]
  unfold resolution
  rw [marginalBounded _ _ (indBB hD)]
  unfold column
  rw [jointEnergy_bounded _ _ _ _ (QG.Boson.bb_comp (indBB hD) measurable_snd)]
  change x.D.energy.bounded (fun _ => ind D (c.mass * L.charge n)) _ = _
  rw [bounded_const_apply]
  by_cases hn : c.mass * L.charge n ∈ D <;> simp [ind, hn]

/-- The extended positive quadratic form of the memory energy on the joint carrier. -/
def priceForm (v : W.kit.H.E) : ℝ≥0∞ :=
  ∑' n : Fin L.count → ℕ, ENNReal.ofReal ((c.mass * L.charge n) * ‖column W v n‖ ^ 2)

theorem priceForm_lintegral (v : W.kit.H.E) :
    priceForm W v = ∫⁻ e, ENNReal.ofReal e ∂(resolution W).law v := by
  rw [resolution_law, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- Pull the actual memory quadratic form back through the ordinary receipt. -/
def ordinaryPrice (v : x.H.E) : ℝ≥0∞ := priceForm W (W.finish false v)

/-- The occupation form agrees with the normal-state memory mean on every
unit input, even when the mean is infinite. -/
theorem ordinaryPrice_mean (v : x.H.E) (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish false v) τ) :
    τ.mean W.kit.A = ordinaryPrice W v := by
  have hr : Reduced W.kit.split.right.pull (Density.pure _ hτ.1) τ :=
    fun B => (hτ.2 B).trans (pureRead _ _ _).symm
  rw [ordinaryPrice, priceForm_lintegral, ← pureMean _ _ hτ.1, trueMean, trueMean,
    stateLaw_of_cut hr (resolution_pull W)]

private theorem mem_vacuum : W.mem 0 = W.basis 0 := by
  let b := swapBasis W
  apply b.repr.injective
  apply lp.ext
  funext n
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change ⟪swapBasis W n, W.mem 0⟫_ℂ = ⟪swapBasis W n, W.basis 0⟫_ℂ
  rw [swapBasis_apply, W.coherent, W.unit]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn]
    have h : ∃ i, n i ≠ 0 := by by_contra! he; exact hn (funext he)
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

/-- The coherent occupation moment on a simple tensor uses its full vector norm. -/
theorem priceForm_pair_coherent (u : x.H.E) (z : Fin L.count → ℂ) :
    priceForm W (W.kit.split.pair u (W.mem z)) =
      ENNReal.ofReal (‖W.kit.split.pair u (W.mem z)‖ ^ 2 * coherentPrice L c z) := by
  have hm := coherent_occupationPrice W z
  have hs : HasSum (fun n : Fin L.count → ℕ =>
      (c.mass * L.charge n) * ‖column W (W.kit.split.pair u (W.mem z)) n‖ ^ 2)
      (‖W.kit.split.pair u (W.mem z)‖ ^ 2 * coherentPrice L c z) := by
    convert hm.mul_left (‖u‖ ^ 2) using 1
    · funext n
      rw [column, coordinates_pair, swapBasis_apply, norm_smul, mul_pow]
      ring
    · rw [pairNorm, mul_pow]
      ring
  rw [priceForm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (swap_price_nonnegative W n) (sq_nonneg _)) hs.summable, hs.tsum_eq]

private theorem finish_coherent {f : Amp} (hf : Amplitude f) :
    let z := fun i => pairAmp (L.packet c H i) f
    let r := f + ∑ i, (-(z i)) • L.packet c H i
    W.finish false (x.J (x.F.expVec f)) =
      W.kit.split.pair (x.J (x.F.expVec r)) (W.mem z) := by
  dsimp only
  change W.W (W.kit.split.pair (x.J (x.F.expVec f)) (W.basis 0)) = _
  rw [← mem_vacuum W]
  simpa only [Pi.zero_apply, zero_sub] using W.exchange f hf 0

/-- The exact ordinary memory price on every scalar multiple of a field
coherent vector, including the normalization of that vector. -/
theorem ordinaryPrice_coherent {f : Amp} (hf : Amplitude f) (k : ℂ) :
    ordinaryPrice W (k • x.J (x.F.expVec f)) =
      ENNReal.ofReal (‖k • x.J (x.F.expVec f)‖ ^ 2 *
        coherentPrice L c (fun i => pairAmp (L.packet c H i) f)) := by
  let z := fun i => pairAmp (L.packet c H i) f
  let r := f + ∑ i, (-(z i)) • L.packet c H i
  have hW : W.finish false (x.J (x.F.expVec f)) =
      W.kit.split.pair (x.J (x.F.expVec r)) (W.mem z) := finish_coherent W hf
  have hscaled : W.finish false (k • x.J (x.F.expVec f)) =
      W.kit.split.pair (k • x.J (x.F.expVec r)) (W.mem z) := by
    rw [← finishIso_apply, map_smul, finishIso_apply, hW]
    exact ((pairWith W.kit.split (W.mem z)).map_smul k (x.J (x.F.expVec r))).symm
  rw [ordinaryPrice, hscaled, priceForm_pair_coherent, ← hscaled, finishNorm]

/-- On a normalized coherent input the observed ordinary memory price is
the lower-edge weighted squared packet amplitude. -/
theorem ordinary_coherent_mean {f : Amp} (hf : Amplitude f) (k : ℂ) (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish false (k • x.J (x.F.expVec f))) τ) :
    τ.mean W.kit.A = ENNReal.ofReal
      (coherentPrice L c (fun i => pairAmp (L.packet c H i) f)) := by
  have hn := hτ.1
  rw [finishNorm] at hn
  rw [ordinaryPrice_mean W _ τ hτ, ordinaryPrice_coherent W hf k, hn, one_pow, one_mul]

/-- One linear occupation column of the actual ordinary output. -/
def ordinaryColumn (n : Fin L.count → ℕ) : x.H.E →ₗ[ℂ] x.H.E :=
  (lp.evalₗ (𝕜 := ℂ) (fun _ : Fin L.count → ℕ => x.H.E) 2 n).comp
    ((coordinates W.kit.split (swapBasis W)).toLinearEquiv.toLinearMap.comp
      (finishIso W false).toLinearMap)

theorem ordinaryColumn_apply (n : Fin L.count → ℕ) (v : x.H.E) :
    ordinaryColumn W n v = column W (W.finish false v) n := by
  rw [← finishIso_apply]
  rfl

theorem ordinaryPrice_occupation (v : x.H.E) :
    ordinaryPrice W v = ∑' n : Fin L.count → ℕ,
      ENNReal.ofReal ((c.mass * L.charge n) * ‖ordinaryColumn W n v‖ ^ 2) := by
  simp only [ordinaryColumn_apply, ordinaryPrice, priceForm]

theorem ordinaryColumn_coherent {f : Amp} (hf : Amplitude f) (n : Fin L.count → ℕ) :
    let z := fun i => pairAmp (L.packet c H i) f
    let r := f + ∑ i, (-(z i)) • L.packet c H i
    ordinaryColumn W n (x.J (x.F.expVec f)) =
      (∏ i, z i ^ n i / Real.sqrt (n i).factorial) • x.J (x.F.expVec r) := by
  rw [ordinaryColumn_apply, finish_coherent W hf, column, coordinates_pair, swapBasis_apply, W.coherent]

/-- The pulled-back form is homogeneous on the full input carrier. -/
theorem ordinaryPrice_smul (k : ℂ) (v : x.H.E) :
    ordinaryPrice W (k • v) = ENNReal.ofReal (‖k‖ ^ 2) * ordinaryPrice W v := by
  simp only [ordinaryPrice_occupation, map_smul, norm_smul, mul_pow, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

/-- The pulled-back form satisfies the parallelogram identity on the full
input carrier, interpreted in the extended nonnegative reals. -/
theorem ordinaryPrice_parallelogram (u v : x.H.E) :
    ordinaryPrice W (u + v) + ordinaryPrice W (u - v) =
      2 * (ordinaryPrice W u + ordinaryPrice W v) := by
  simp only [ordinaryPrice_occupation, two_mul, ← ENNReal.tsum_add, map_add, map_sub]
  apply tsum_congr
  intro n
  have hp := swap_price_nonnegative W n
  simp only [← ENNReal.ofReal_add (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hp (sq_nonneg _))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [← mul_add, parallelogram_law_with_norm ℂ]
  ring

/-- The vectors of finite ordinary memory price form a complex subspace. -/
def finitePriceDomain : Submodule ℂ x.H.E where
  carrier := {v | ordinaryPrice W v ≠ ⊤}
  zero_mem' := by
    change ordinaryPrice W 0 ≠ ⊤
    have he := ordinaryPrice_smul W 0 (0 : x.H.E)
    simp only [zero_smul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, zero_mul] at he
    rw [he]
    exact ENNReal.zero_ne_top
  add_mem' := by
    intro u v hu hv
    change ordinaryPrice W u ≠ ⊤ at hu
    change ordinaryPrice W v ≠ ⊤ at hv
    change ordinaryPrice W (u + v) ≠ ⊤
    have hsum : 2 * (ordinaryPrice W u + ordinaryPrice W v) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hu, hv⟩)
    apply ne_top_of_le_ne_top hsum
    rw [← ordinaryPrice_parallelogram]
    exact le_self_add
  smul_mem' := by
    intro k v hv
    change ordinaryPrice W v ≠ ⊤ at hv
    change ordinaryPrice W (k • v) ≠ ⊤
    rw [ordinaryPrice_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv

/-- All finite linear combinations of valid field coherent columns have
finite ordinary receipt memory price. -/
theorem coherentSpan_le_finitePriceDomain :
    Submodule.span ℂ (range (fun f : {f : Amp // Amplitude f} => x.J (x.F.expVec f.1))) ≤
      finitePriceDomain W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  change ordinaryPrice W (x.J (x.F.expVec f.1)) ≠ ⊤
  rw [← one_smul ℂ (x.J (x.F.expVec f.1)), ordinaryPrice_coherent W f.2 1]
  exact ENNReal.ofReal_ne_top

end Receipt

end QG.Scalar.Binding.ReceiptMemoryRead
