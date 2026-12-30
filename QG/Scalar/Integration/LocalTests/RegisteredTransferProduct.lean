import QG.Scalar.Integration.LocalTests.RegisteredTransferPair
import QG.Scalar.Scattering.Delay.FieldPositionClose

/-! Closure of strict Fourier energy spread under the two operations
used in the nearby-position weight. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Canonical.RadialDelay
open private toShell from QG.Canonical.RadialDelay
open private fieldPositionMultiplier fieldPositionMultiplier_ae
  from QG.Scalar.Scattering.Delay.FieldPositionClose

set_option autoImplicit false

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol
local notation "E" => (fun (c : Constants) (z : P) => Prod.fst (freeTotal (Constants.hbar c) (toShell z)))

namespace EnergySpread

variable {c : Constants}

theorem mono {a b : ℝ} {A : H →L[ℂ] H} (h : EnergySpread c a A) (hab : a ≤ b) :
    EnergySpread c b A := by
  intro t ht v hv
  filter_upwards [h ht v hv] with z hz hNe
  obtain ⟨y, hy, hd⟩ := hz hNe
  exact ⟨y, hy, hd.trans_le hab⟩

/-- The spread of a composition is the sum of the two strict widths. -/
theorem comp {a b : ℝ} {A B : H →L[ℂ] H}
    (hA : EnergySpread c a A) (hB : EnergySpread c b B) :
    EnergySpread c (a + b) (A.comp B) := by
  intro t ht v hv
  let U := {x : ℝ | ∃ y ∈ t, |x - y| < b}
  have hU : MeasurableSet U := by
    have he : U = ⋃ y ∈ t, Metric.ball y b := by
      ext x
      simp only [U, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]
    rw [he]
    exact (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
  filter_upwards [hA hU (B v) (hB ht v hv)] with z hz hNe
  obtain ⟨y, hy, hzy⟩ := hz hNe
  obtain ⟨x, hx, hyx⟩ := hy
  exact ⟨x, hx, (abs_sub_le _ _ _).trans_lt (add_lt_add hzy hyx)⟩

private theorem one {w : ℝ} (hw : 0 < w) : EnergySpread c w (1 : H →L[ℂ] H) := by
  intro t ht v hv
  filter_upwards [hv] with z hz hNe
  change (𝓕 v : H) z ≠ 0 at hNe
  exact ⟨E c z, hz hNe, by simpa only [sub_self, abs_zero] using hw⟩

/-- Taking the operator complement preserves every positive strict width. -/
theorem complement {w : ℝ} (hw : 0 < w) {A : H →L[ℂ] H} (h : EnergySpread c w A) :
    EnergySpread c w (1 - A) := by
  intro t ht v hv
  let F := Lp.fourierTransformₗᵢ P ℂ
  have hSub : ⇑(F ((1 - A) v)) =ᵐ[vol] fun z => F v z - F (A v) z := by
    change ⇑(F (v - A v)) =ᵐ[vol] _
    rw [map_sub]
    exact Lp.coeFn_sub (F v) (F (A v))
  filter_upwards [hv, h ht v hv, hSub] with z hInput hOutput hz hNe
  by_cases hZero : F v z = 0
  · apply hOutput
    intro hAz
    change F (A v) z = 0 at hAz
    apply hNe
    change F ((1 - A) v) z = 0
    simpa only [hZero, hAz, sub_zero] using hz
  · exact ⟨E c z, hInput hZero, by simpa only [sub_self, abs_zero] using hw⟩

/-- A product of bounded weights has a strict width of `(I.card + 1) * w`,
including the identity for the empty product. -/
theorem product {ι : Type} (I : Finset ι) (f : ι → P → ℝ)
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, f i z ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : 0 < w)
    (h : ∀ i ∈ I, EnergySpread c w (fieldPositionMultiplier (f i) (hf i) (hB i))) :
    EnergySpread c (((I.card : ℝ) + 1) * w)
      (fieldPositionMultiplier (fun z => ∏ i ∈ I, f i z)
        (Finset.measurable_prod I fun i _ => hf i) (fun z =>
          ⟨Finset.prod_nonneg fun i _ => (hB i z).1,
            Finset.prod_le_one₀ (fun i _ => (hB i z).1) (fun i _ => (hB i z).2)⟩)) := by
  classical
  let M (J : Finset ι) := fieldPositionMultiplier (fun z => ∏ i ∈ J, f i z)
    (Finset.measurable_prod J fun i _ => hf i) (fun z =>
      ⟨Finset.prod_nonneg fun i _ => (hB i z).1,
        Finset.prod_le_one₀ (fun i _ => (hB i z).1) (fun i _ => (hB i z).2)⟩)
  have hM (J : Finset ι) (v : H) :
      ⇑(M J v) =ᵐ[vol] fun z => ((∏ i ∈ J, f i z : ℝ) : ℂ) * v z :=
    fieldPositionMultiplier_ae _ _ v
  change EnergySpread c (((I.card : ℝ) + 1) * w) (M I)
  induction I using Finset.induction_on with
  | empty =>
    have he : M ∅ = 1 := by
      ext v : 1
      apply Lp.ext
      simpa only [Finset.prod_empty, Complex.ofReal_one, one_mul, one_apply_eq_self] using hM ∅ v
    rw [he, Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
    intro t ht v hv
    exact EnergySpread.one hw ht v hv
  | insert i J hi ih =>
    let F := fieldPositionMultiplier (f i) (hf i) (hB i)
    have he : M (insert i J) = F.comp (M J) := by
      ext v : 1
      change M (insert i J) v = F (M J v)
      apply Lp.ext
      filter_upwards [hM (insert i J) v, hM J v,
        fieldPositionMultiplier_ae (hf i) (hB i) (M J v)] with z hNew hOld hF
      rw [hNew, hF, hOld, Finset.prod_insert hi, Complex.ofReal_mul, mul_assoc]
    rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      show ((J.card : ℝ) + 1 + 1) * w = w + ((J.card : ℝ) + 1) * w by ring]
    have hI : EnergySpread c w F := h i (Finset.mem_insert_self i J)
    have hJ : EnergySpread c (((J.card : ℝ) + 1) * w) (M J) :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    intro t ht v hv
    exact EnergySpread.comp hI hJ ht v hv

/-- The complement of a bounded weight preserves every positive strict width. -/
theorem weight_complement (f : P → ℝ) (hf : Measurable f) (hB : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : 0 < w) (h : EnergySpread c w (fieldPositionMultiplier f hf hB)) :
    EnergySpread c w (fieldPositionMultiplier (fun z => 1 - f z)
      (measurable_const.sub hf) (fun z => ⟨sub_nonneg.mpr (hB z).2, sub_le_self _ (hB z).1⟩)) := by
  let F := fieldPositionMultiplier f hf hB
  let hSub (z : P) : 1 - f z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hB z).2, sub_le_self _ (hB z).1⟩
  let G := fieldPositionMultiplier (fun z => 1 - f z) (measurable_const.sub hf) hSub
  have he : G = 1 - F := by
    ext v : 1
    change G v = v - F v
    apply Lp.ext
    filter_upwards [fieldPositionMultiplier_ae (measurable_const.sub hf) hSub v,
      fieldPositionMultiplier_ae hf hB v, Lp.coeFn_sub v (F v)] with z hG hF hSub'
    change G v z = ((1 - f z : ℝ) : ℂ) * v z at hG
    change F v z = (f z : ℂ) * v z at hF
    rw [hG, hSub', Pi.sub_apply, hF, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  change EnergySpread c w G
  rw [he]
  exact complement hw h

end EnergySpread


end QG.Scalar.Integration.RegisteredNearby
