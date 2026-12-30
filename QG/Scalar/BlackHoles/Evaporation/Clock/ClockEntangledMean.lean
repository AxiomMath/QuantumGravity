import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPathMean
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactPathCross

/-! The mixer estimate with the incident body basis coherently entangled
with the old and clock fibres. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Matrix

namespace QG.Scalar.Evaporation.ClockEntangledMean

open QG.Scalar.Microscopic StrictMixerPath

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
  {dim : Level → ℕ} {start finish : Level}
  (A : ∀ s t, Edge s t → Matrix (Fin (dim t)) (Fin (dim s)) ℂ)
  {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Fintype ι] in
/-- A fixed vector of clock errors for each path, indexed by the original
body basis. Acting with the path amplitude retains all coherences. -/
def column (p : ι → StrictMixerPath Edge start finish) (e : ι → Fin (dim start) → E)
    (i : ι) (U : MixerTuple dim) : PiLp 2 (fun _ : Fin (dim finish) => E) :=
  WithLp.toLp 2 fun k => ∑ a, amplitude A (p i) U k a • e i a

omit [Fintype ι] in
theorem column_continuous (p : ι → StrictMixerPath Edge start finish)
    (e : ι → Fin (dim start) → E) (i : ι) : Continuous (column A p e i) := by
  unfold column
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  exact continuous_finsetSum _ fun a _ =>
    (((continuous_apply a).comp (continuous_apply k)).comp
      (continuous_amplitude A (p i))).smul continuous_const

omit [Fintype ι] in
theorem column_cross_inner (p : ι → StrictMixerPath Edge start finish)
    (e f : ι → Fin (dim start) → E) (i j : ι) (U : MixerTuple dim) :
    ⟪column A p f j U, column A p e i U⟫_ℂ =
      Matrix.trace (amplitude A (p i) U *
        (Matrix.of fun a b => ⟪f j b, e i a⟫_ℂ) * (amplitude A (p j) U)ᴴ) := by
  simp only [PiLp.inner_apply, column, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [starRingEnd_apply]; ring

omit [Fintype ι] in
theorem column_inner (p : ι → StrictMixerPath Edge start finish)
    (e : ι → Fin (dim start) → E) (i j : ι) (U : MixerTuple dim) :
    ⟪column A p e j U, column A p e i U⟫_ℂ =
      Matrix.trace (amplitude A (p i) U *
        (Matrix.of fun a b => ⟪e j b, e i a⟫_ℂ) * (amplitude A (p j) U)ᴴ) :=
  column_cross_inner A p e e i j U

variable [Fintype Level]

/-- The mixed Haar mean retains the entire fixed spectator pairing.
The same contact matrices apply to both entries, including off-diagonal
input coefficients. -/
theorem integral_coherent_pair (p : ι → StrictMixerPath Edge start finish)
    (hp : Function.Injective p)
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (e f : ι → Fin (dim start) → E) :
    (∫ U, ⟪∑ j, column A p f j U, ∑ i, column A p e i U⟫_ℂ ∂mixerTupleHaar dim) =
      ∑ i, numericalWeight A (p i) * ∑ a, ⟪f i a, e i a⟫_ℂ := by
  let ν := mixerTupleHaar dim
  have hi (i j : ι) : Integrable (fun U => ⟪column A p f j U, column A p e i U⟫_ℂ) ν :=
    ((column_continuous A p f j).inner (column_continuous A p e i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [inner_sum, sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp_rw [column_cross_inner]
  rw [Finset.sum_eq_single i]
  · rw [integral_trace]
    rfl
  · intro j _ hji
    exact integral_cross_eq_zero A horth _ _ (fun h => hji (hp h.symm)) _
  · simp

/-- Exact diagonal mean on a finite path list, including arbitrary fixed
entanglement of the incident basis with the old and clock variables. -/
theorem integral_coherent_loss (p : ι → StrictMixerPath Edge start finish)
    (hp : Function.Injective p)
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (e : ι → Fin (dim start) → E) :
    (∫ U, ‖∑ i, column A p e i U‖ ^ 2 ∂mixerTupleHaar dim) =
      ∑ i, (numericalWeight A (p i)).re * ∑ a, ‖e i a‖ ^ 2 := by
  have hi : Integrable (fun U => ⟪∑ i, column A p e i U, ∑ i, column A p e i U⟫_ℂ)
      (mixerTupleHaar dim) := by
    have hc : Continuous (fun U => ∑ i, column A p e i U) :=
      continuous_finsetSum _ fun i _ => column_continuous A p e i
    exact (hc.inner hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm :
      (∫ U, ‖∑ i, column A p e i U‖ ^ 2 ∂mixerTupleHaar dim) =
        ∫ U, RCLike.re ⟪∑ i, column A p e i U, ∑ i, column A p e i U⟫_ℂ ∂mixerTupleHaar dim :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => norm_sq_eq_re_inner (𝕜 := ℂ) _)
  rw [hnorm, integral_re hi, integral_coherent_pair A p hp horth e e]
  change Complex.re (∑ i, numericalWeight A (p i) * ∑ a, ⟪e i a, e i a⟫_ℂ) = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiag : (∑ a, ⟪e i a, e i a⟫_ℂ) = ((∑ a, ‖e i a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_pow]
    rfl
  rw [hdiag]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

section Physical

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

/-- Instantiate the cross-trace cancellation with the canonical
unmixed contact at the literal receiving addresses. This comparison is
formed before a stationary mixer has been chosen. -/
theorem integral_contact_loss {s : IdleLaw.Setting} {d : Mesh s}
    (D : Allocation d) (F : Barrier) {cap : ℕ} {u v : Fin (cap + 1)}
    (p : ι → StrictMixerPath ContactPathWord u v) (hp : Function.Injective p)
    (e : ι → Fin (dimension d u.val) → E) :
    (∫ U, ‖∑ i, column (contactPathMatrix D F) p e i U‖ ^ 2
      ∂mixerTupleHaar (fun z : Fin (cap + 1) => dimension d z.val)) =
        ∑ i, (numericalWeight (contactPathMatrix D F) (p i)).re * ∑ a, ‖e i a‖ ^ 2 :=
  integral_coherent_loss (contactPathMatrix D F) p hp (contactPathMatrix_crossTrace_zero D F) e

/-- The finite grid in the common stationary selection may omit levels.
Use the original word and its debit to determine the receiving level. -/
def GridWord {J : Finset ℕ} (u v : J) :=
  {a : IdleLaw.Word // index a ≤ u.val ∧ u.val - index a = v.val}

/-- The physical contact on the literal finite grid used for selection. -/
def gridContact {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)
    {J : Finset ℕ} (u v : J) (a : GridWord u v) :
    Matrix (Fin (dimension d v.val)) (Fin (dimension d u.val)) ℂ :=
  Matrix.of fun k r => IdleLaw.amplitude D F u.val r.val (v.val, k.val, a.val)

theorem gridContact_crossTrace_zero {s : IdleLaw.Setting} {d : Mesh s}
    (D : Allocation d) (F : Barrier) {J : Finset ℕ} (u v : J)
    (a b : GridWord u v) (hab : a ≠ b) :
    Matrix.trace ((gridContact D F u v b)ᴴ * gridContact D F u v a) = 0 := by
  have ha := a.property
  have hb := b.property
  have hdebit : index b.val = index a.val := by omega
  have hword : b.val ≠ a.val := fun h => hab (Subtype.ext h.symm)
  have h := common_target_trace_zero D F (m := u.val) hdebit hword
  rw [hb.2] at h
  exact h

/-- The exact mean on the finite levels quantified by
`exists_commonStationaryWalk`, with that theorem's mixer measure. -/
theorem integral_gridContact_loss {s : IdleLaw.Setting} {d : Mesh s}
    (D : Allocation d) (F : Barrier) {J : Finset ℕ} {u v : J}
    (p : ι → StrictMixerPath GridWord u v) (hp : Function.Injective p)
    (e : ι → Fin (dimension d u.val) → E) :
    (∫ U, ‖∑ i, column (gridContact D F) p e i U‖ ^ 2
      ∂mixerTupleHaar (fun z : J => dimension d z.val)) =
        ∑ i, (numericalWeight (gridContact D F) (p i)).re * ∑ a, ‖e i a‖ ^ 2 :=
  integral_coherent_loss (gridContact D F) p hp (gridContact_crossTrace_zero D F) e

end Physical

end QG.Scalar.Evaporation.ClockEntangledMean
