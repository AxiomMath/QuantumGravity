import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitPlacedBudget

/-! One L² budget on the actual continued and recoil-transformed columns. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed Live fieldContinued)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalVisitContinuationBudget

open private continuation_norm_sq slotEquiv from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private Joint ContinuedSquare continuedMap transformMap from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : Opening B s}

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private theorem nested_norm_sq {ι κ Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (S : ι → Finset κ) (W : ι → κ → Lp x.H.E 2 μ) :
    (∑ i, ∑ a ∈ S i, ‖W i a‖ ^ 2) = ∫ q, ∑ i, ∑ a ∈ S i, ‖W i a q‖ ^ 2 ∂μ := by
  have hi (i : ι) (a : κ) := (Lp.memLp (W i a)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => hi i a))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun a _ => hi i a)]
    exact Finset.sum_congr rfl fun a _ => continuation_norm_sq (W i a)

/-- Integration in Haar and laboratory recoil volume preserves the
placed visit estimate. The precut and old-column Gram pay the remaining
input norm with the exact fixed-sign factor. -/
theorem continued_sum_sq_le (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (v : x.H.E) (e : PartnerFrame.Signs)
    (S : Fin 2 → Finset (ℕ × ℕ)) (D : Fin 3 → Finset (Option ℕ))
    (h : ∀ z : Slot, MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 e z q.2) 2
      ((A.table.atKey key).frame.μ.prod (volume : Measure Four))) :
    (∑ i : Fin 2, ∑ a ∈ S i, ‖(h (.resident i a.1 a.2)).toLp _‖ ^ 2) +
      (∑ i : Fin 3, ∑ a ∈ D i, ‖(h (.departed i a)).toLp _‖ ^ 2) ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  let P := A.table.atKey key
  let μ := P.frame.μ.prod (volume : Measure Four)
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let W (z : Slot) : Lp x.H.E 2 μ := (h z).toLp _
  let old (j : Fin P.orient) := G.precut.apply (G.old j v)
  let oldSq (q : Four) := ∑ j, ‖old j q‖ ^ 2
  have hi (z : Slot) := (Lp.memLp (W z)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hr : Integrable (fun q => ∑ i : Fin 2, ∑ a ∈ S i, ‖W (.resident i a.1 a.2) q‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hi _
  have hd : Integrable (fun q => ∑ i : Fin 3, ∑ a ∈ D i, ‖W (.departed i a) q‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hi _
  have ho : Integrable oldSq (volume : Measure Four) :=
    integrable_finsetSum _ fun j _ => (Lp.memLp (old j)).integrable_norm_pow (by decide)
  have hp : Integrable (fun q : Mat3 × Four => oldSq q.2) μ :=
    measurePreserving_snd.integrable_comp_of_integrable ho
  change (∑ i : Fin 2, ∑ a ∈ S i, ‖W (.resident i a.1 a.2)‖ ^ 2) +
    (∑ i : Fin 3, ∑ a ∈ D i, ‖W (.departed i a)‖ ^ 2) ≤ _
  rw [nested_norm_sq S (fun i a => W (.resident i a.1 a.2)),
    nested_norm_sq D (fun i a => W (.departed i a)), ← integral_add hr hd]
  calc
    _ ≤ ∫ q : Mat3 × Four, (1 / 4 : ℝ) * oldSq q.2 ∂μ := by
      apply integral_mono_ae (hr.add hd) (hp.const_mul _)
      let : Countable Slot := Countable.of_equiv _ slotEquiv
      have hW : ∀ᵐ q ∂μ, ∀ z : Slot, W z q = fieldContinued G v q.1 e z q.2 :=
        ae_all_iff.mpr fun z => (h z).coeFn_toLp
      filter_upwards [hW, (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Four))).ae
        P.frame.uniform.2.1] with q hw hg
      have heq (z : Slot) : W z q = fieldContinued G v q.1 e z q.2 := hw z
      change (∑ i : Fin 2, ∑ a ∈ S i, ‖W (.resident i a.1 a.2) q‖ ^ 2) +
        (∑ i : Fin 3, ∑ a ∈ D i, ‖W (.departed i a) q‖ ^ 2) ≤ _
      simp_rw [heq]
      exact PhysicalVisitPlacedBudget.stationary_field_budget A key G v hg e q.2 S D
    _ = (1 / 4 : ℝ) * ∑ j, ‖old j‖ ^ 2 := by
      rw [integral_const_mul, integral_prod _ hp]
      simp only [integral_const, probReal_univ, one_smul, oldSq]
      rw [integral_finsetSum _ (fun j _ => (Lp.memLp (old j)).integrable_norm_pow (by decide))]
      exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun j _ => (continuation_norm_sq _).symm)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (G.precut.apply_norm _) 2).trans
        (G.switch v)

/-- The joint recoil Fourier transform has the exact input norm. -/
theorem transform_norm (G : Feed p P) (U : Joint P) : ‖transformMap G U‖ = ‖U‖ := by
  let : IsSeparable (volume : Measure Four) := isSeparable_of_sigmaFinite _
  let T := QG.Scalar.Records.RotorFubini.productFubini (V := x.H.E) P.frame.μ (volume : Measure Four)
  let L := G.recoil.fourier.toLinearIsometry.toContinuousLinearMap
  let V := L.compLpL 2 P.frame.μ (T U)
  change ‖T.symm V‖ = ‖U‖
  rw [T.symm.norm_map, ← T.norm_map U]
  have h : ∀ᵐ g ∂P.frame.μ, ‖V g‖ = ‖T U g‖ := by
    filter_upwards [L.coeFn_compLpL (T U)] with g hg
    change V g = L (T U g) at hg
    rw [hg]
    exact G.recoil.fourier.norm_map _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable V)
    (Lp.aestronglyMeasurable (T U)) h]

end QG.Scalar.Microscopic.PhysicalVisitContinuationBudget
