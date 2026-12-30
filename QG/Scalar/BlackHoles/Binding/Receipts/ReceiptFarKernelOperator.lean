import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarConvolution
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSymbolSeries
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The retained-band far-row symbol as a reflected Lebesgue L² kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Convolution ENNReal FourierTransform SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarKernelOperator

open QG.ScalarModel QG.Recognition ReceiptFarConvolution ReceiptFarSymbolSeries
open private lpMultiplier from QG.Canonical.RadialDelay

local notation "𝓛" => WaveLp
local notation "ν" => (volume : Measure Space3)
local notation "mulCLM" => ContinuousLinearMap.mul ℂ ℂ

private theorem shifted_memLp (w : 𝓢(Space3, ℂ)) (k : Space3) :
    MemLp (fun l => w (k - l)) 2 ν :=
  (w.memLp 2).comp_measurePreserving (Measure.measurePreserving_sub_left ν k)

private def convolutionValue (w : 𝓢(Space3, ℂ)) (k : Space3) : 𝓛 →L[ℂ] ℂ :=
  (mulCLM).lpPairing ν 2 2 ((shifted_memLp w k).toLp _)

private theorem convolutionValue_apply (w : 𝓢(Space3, ℂ)) (k : Space3) (v : 𝓛) :
    convolutionValue w k v = ∫ l, w (k - l) * v l := by
  rw [convolutionValue, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(shifted_memLp w k).coeFn_toLp] with l hl
  simp only [ContinuousLinearMap.mul_apply', hl]

private theorem ae_eq_of_schwartz
    (B : 𝓛 →L[ℂ] 𝓛) (value : Space3 → 𝓛 →L[ℂ] ℂ)
    (hSchwartz : ∀ g : 𝓢(Space3, ℂ), ⇑(B (g.toLp 2)) =ᵐ[ν] fun k => value k (g.toLp 2))
    (v : 𝓛) : ⇑(B v) =ᵐ[ν] fun k => value k v := by
  have hd : DenseRange (fun g : 𝓢(Space3, ℂ) => g.toLp 2 (μ := ν)) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd v)
  choose g hg using hu
  have hv (j : ℕ) : (g j).toLp 2 (μ := ν) = u j := hg j
  have hlimB : Tendsto (fun j => B (u j)) atTop (𝓝 (B v)) :=
    B.continuous.continuousAt.tendsto.comp hlim
  obtain ⟨s, hss, hB⟩ := (tendstoInMeasure_of_tendsto_Lp hlimB).exists_seq_tendsto_ae
  have hae : ∀ᵐ k ∂ν, ∀ j, B (u j) k = value k (u j) := by
    rw [ae_all_iff]
    intro j
    rw [← hv j]
    exact (hSchwartz (g j)).mono (fun _ hx => hx)
  filter_upwards [hB, hae] with k hk he
  have ht : Tendsto (fun j => value k (u (s j))) atTop (𝓝 (value k v)) :=
    (value k).continuous.continuousAt.tendsto.comp (hlim.comp hss.tendsto_atTop)
  refine tendsto_nhds_unique hk (ht.congr' ?_)
  exact Eventually.of_forall (fun j => (he (s j)).symm)

set_option maxHeartbeats 1000000 in
private theorem convolutionOp_schwartz_value (w : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hw : ∀ k, ‖(𝓕 w) k‖ ≤ C) (g : 𝓢(Space3, ℂ)) :
    ⇑(convolutionOp w hC hw (g.toLp 2)) =ᵐ[ν] fun k => convolutionValue w k (g.toLp 2) := by
  let q := SchwartzMap.convolution mulCLM w g
  have hq : convolutionOp w hC hw (g.toLp 2) = q.toLp 2 := convolutionOp_schwartz w g hC hw
  have hcoe : ⇑(q.toLp 2) =ᵐ[ν] q := q.coeFn_toLp 2
  have hraw (k : Space3) : q k = ((w : Space3 → ℂ) ⋆[mulCLM, ν] (g : Space3 → ℂ)) k :=
    SchwartzMap.convolution_apply mulCLM w g k
  have hswap (k : Space3) :
      ((w : Space3 → ℂ) ⋆[mulCLM, ν] (g : Space3 → ℂ)) k = ∫ l, w (k - l) * g l :=
    convolution_eq_swap (μ := ν) (f := ⇑w) (g := ⇑g) (x := k) mulCLM
  let u : 𝓛 := g.toLp 2
  have hu : ⇑u =ᵐ[ν] g := g.coeFn_toLp 2
  have hm (k : Space3) :
      (fun l => w (k - l) * u l) =ᵐ[ν] fun l => w (k - l) * g l :=
    hu.mono fun l hl => congrArg (fun z : ℂ => w (k - l) * z) hl
  have hpair (k : Space3) : convolutionValue w k u = ∫ l, w (k - l) * g l :=
    (convolutionValue_apply w k u).trans (integral_congr_ae (hm k))
  have hv (k : Space3) : q k = convolutionValue w k u :=
    (hraw k).trans ((hswap k).trans (hpair k).symm)
  have hout : ⇑(q.toLp 2) =ᵐ[ν] fun k => convolutionValue w k u :=
    hcoe.trans (ae_of_all _ hv)
  exact hq.symm ▸ hout

/-- The convolution operator agrees with the literal convolution integral for any Lebesgue L²
input, including inputs multiplied by merely measurable frequency masks. -/
theorem convolutionOp_ae_integral (w : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hw : ∀ k, ‖(𝓕 w) k‖ ≤ C) (v : 𝓛) :
    ⇑(convolutionOp w hC hw v) =ᵐ[ν] fun k => ∫ l, w (k - l) * v l :=
  (ae_eq_of_schwartz (convolutionOp w hC hw) (convolutionValue w)
    (convolutionOp_schwartz_value w hC hw) v).trans
    (ae_of_all _ fun k => convolutionValue_apply w k v)

private def reflectOp : 𝓛 →L[ℂ] 𝓛 :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg ν) (p := 2)).toContinuousLinearMap

private theorem reflectOp_ae (v : 𝓛) : ⇑(reflectOp v) =ᵐ[ν] fun k => v (-k) :=
  Lp.coeFn_compMeasurePreserving v (Measure.measurePreserving_neg ν)

private theorem reflectOp_norm (v : 𝓛) : ‖reflectOp v‖ = ‖v‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg ν) (p := 2)).norm_map v

private def maskedPhase (U : Set Space3) (P : ℝ) (n : Axis → ℤ) : Space3 → ℂ :=
  U.indicator (legPhase P n)

private theorem maskedPhase_measurable {U : Set Space3} (hU : MeasurableSet U)
    (P : ℝ) (n : Axis → ℤ) : Measurable (maskedPhase U P n) := by
  unfold maskedPhase
  refine (show Measurable (legPhase P n) from ?_).indicator hU
  change Measurable (fun k => legPhase P n k)
  simp_rw [legPhase_eq_exp]
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)))).measurable

private theorem maskedPhase_norm_le (U : Set Space3) (P : ℝ) (n : Axis → ℤ) (k : Space3) :
    ‖maskedPhase U P n k‖ ≤ 1 := by
  by_cases h : k ∈ U <;> simp [maskedPhase, h, legPhase_norm]

private theorem maskedPhase_borel {U : Set Space3} (hU : MeasurableSet U)
    (P : ℝ) (n : Axis → ℤ) : IsBoundedBorel (maskedPhase U P n) :=
  ⟨maskedPhase_measurable hU P n, 1, maskedPhase_norm_le U P n⟩

private def phaseOp {U : Set Space3} (hU : MeasurableSet U) (P : ℝ) (n : Axis → ℤ) :
    𝓛 →L[ℂ] 𝓛 :=
  lpMultiplier (maskedPhase U P n) (maskedPhase_borel hU P n) (maskedPhase_norm_le U P n)

private theorem phaseOp_ae {U : Set Space3} (hU : MeasurableSet U) (P : ℝ) (n : Axis → ℤ) (v : 𝓛) :
    ⇑(phaseOp hU P n v) =ᵐ[ν] fun k => maskedPhase U P n k * v k :=
  sqCoe (bbTimes (maskedPhase_borel hU P n) (Lp.memLp v))

private theorem phaseOp_norm_le {U : Set Space3} (hU : MeasurableSet U)
    (P : ℝ) (n : Axis → ℤ) (v : 𝓛) : ‖phaseOp hU P n v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [phaseOp_ae hU P n v] with k hk
  rw [hk, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (maskedPhase_norm_le U P n k)


section Modes

variable (w : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C) (hw : ∀ k, ‖(𝓕 w) k‖ ≤ C)
variable {U V : Set Space3} (hU : MeasurableSet U) (hV : MeasurableSet V)
variable (P : ℝ) (scale : ℂ) (a : LegFrequency → ℂ)

private def modeOp (n : LegFrequency) : 𝓛 →L[ℂ] 𝓛 :=
  (scale * a n) • (phaseOp hU P n.1).comp
    (reflectOp.comp ((convolutionOp w hC hw).comp (phaseOp hV P n.2)))

private theorem modeOp_norm_le (n : LegFrequency) :
    ‖modeOp w hC hw hU hV P scale a n‖ ≤ (‖scale‖ * C) * ‖a n‖ := by
  rw [modeOp, norm_smul, norm_mul, mul_right_comm ‖scale‖ C ‖a n‖]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ hC.le
  intro v
  change ‖phaseOp hU P n.1 (reflectOp
    (convolutionOp w hC hw (phaseOp hV P n.2 v)))‖ ≤ C * ‖v‖
  calc
    _ ≤ ‖reflectOp (convolutionOp w hC hw (phaseOp hV P n.2 v))‖ := phaseOp_norm_le _ _ _ _
    _ = ‖convolutionOp w hC hw (phaseOp hV P n.2 v)‖ := reflectOp_norm _
    _ ≤ C * ‖phaseOp hV P n.2 v‖ :=
      (convolutionOp w hC hw).le_of_opNorm_le (convolutionOp_norm_le w hC hw) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (phaseOp_norm_le _ _ _ _) hC.le

private theorem summable_modeOp_norm (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => ‖modeOp w hC hw hU hV P scale a n‖) :=
  (ha.mul_left (‖scale‖ * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (modeOp_norm_le w hC hw hU hV P scale a)

/-- The retained-band operator, summed in operator norm on Lebesgue L². -/
def kernelOp : 𝓛 →L[ℂ] 𝓛 :=
  ∑' n, modeOp w hC hw hU hV P scale a n

theorem kernelOp_norm_le (ha : Summable (fun n => ‖a n‖)) :
    ‖kernelOp w hC hw hU hV P scale a‖ ≤ (‖scale‖ * C) * ∑' n, ‖a n‖ := by
  let hs := summable_modeOp_norm w hC hw hU hV P scale a ha
  unfold kernelOp
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (modeOp_norm_le w hC hw hU hV P scale a) (ha.mul_left _)

private def modeKernel (n : LegFrequency) (k l : Space3) : ℂ :=
  a n * ((scale * w (-k-l)) * (maskedPhase U P n.1 k * maskedPhase V P n.2 l))

private theorem modeOp_ae_integral (n : LegFrequency) (v : 𝓛) :
    ⇑(modeOp w hC hw hU hV P scale a n v) =ᵐ[ν]
      fun k => ∫ l, modeKernel w (U := U) (V := V) P scale a n k l * v l := by
  let vₙ := phaseOp hV P n.2 v
  let B := convolutionOp w hC hw vₙ
  have hconv := (Measure.measurePreserving_neg ν).quasiMeasurePreserving.ae
    (convolutionOp_ae_integral w hC hw vₙ)
  change ⇑((scale * a n) • phaseOp hU P n.1 (reflectOp B)) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul (scale * a n) (phaseOp hU P n.1 (reflectOp B)),
    phaseOp_ae hU P n.1 (reflectOp B), reflectOp_ae B, hconv] with k hs ho hr hc
  rw [hs]
  change (scale * a n) * phaseOp hU P n.1 (reflectOp B) k = _
  rw [ho, hr]
  have he : B (-k) = ∫ l, w (-k-l) * vₙ l := hc
  rw [he, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [phaseOp_ae hV P n.2 v] with l hl
  change vₙ l = _ at hl
  rw [hl, modeKernel]
  ring

end Modes


/-- Extension by zero of the installed kernel on the retained pair of leg bands. -/
def maskedKernel (K : Space3 → Space3 → ℂ) (U V : Set Space3) (k l : Space3) : ℂ :=
  if k ∈ U ∧ l ∈ V then K k l else 0

section Integral

variable (w : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C) (hw : ∀ k, ‖(𝓕 w) k‖ ≤ C)
variable {U V : Set Space3} (hU : MeasurableSet U) (hV : MeasurableSet V)
variable (P : ℝ) (scale : ℂ) (a : LegFrequency → ℂ)

private theorem modeKernel_bound (v : 𝓛) (n : LegFrequency) (k l : Space3) :
    ‖modeKernel w (U := U) (V := V) P scale a n k l * v l‖ ≤
      (‖scale‖ * ‖a n‖) * ‖w (-k-l) * v l‖ := by
  simp only [modeKernel, norm_mul]
  calc
    _ = ((‖scale‖ * ‖a n‖) * (‖w (-k-l)‖ * ‖v l‖)) *
        (‖maskedPhase U P n.1 k‖ * ‖maskedPhase V P n.2 l‖) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left
      (norm_nonneg _) (maskedPhase_norm_le U P n.1 k)).trans (maskedPhase_norm_le V P n.2 l))

include hV in
private theorem modeKernel_integrable (v : 𝓛) (n : LegFrequency) (k : Space3) :
    Integrable (fun l => modeKernel w (U := U) (V := V) P scale a n k l * v l) ν := by
  have hm : Measurable (modeKernel w (U := U) (V := V) P scale a n k) := by
    exact measurable_const.mul
      ((measurable_const.mul (w.continuous.comp (continuous_const.sub continuous_id)).measurable).mul
        (measurable_const.mul (maskedPhase_measurable hV P n.2)))
  have hi : Integrable (fun l => w (-k-l) * v l) ν :=
    (shifted_memLp w (-k)).integrable_mul (Lp.memLp v)
  exact (hi.norm.const_mul (‖scale‖ * ‖a n‖)).mono'
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (ae_of_all _ (modeKernel_bound (U := U) (V := V) w P scale a v n k))

private theorem hasSum_maskedKernel_apply (K : Space3 → Space3 → ℂ)
    (hK : ∀ k ∈ U, ∀ l ∈ V,
      HasSum (fun n => a n * ((scale * w (-k-l)) *
        (legPhase P n.1 k * legPhase P n.2 l))) (K k l))
    (v : 𝓛) (k l : Space3) :
    HasSum (fun n => modeKernel w (U := U) (V := V) P scale a n k l * v l)
      (maskedKernel K U V k l * v l) := by
  by_cases hk : k ∈ U
  · by_cases hl : l ∈ V
    · simpa [modeKernel, maskedPhase, maskedKernel, hk, hl] using (hK k hk l hl).mul_right (v l)
    · simp [modeKernel, maskedPhase, maskedKernel, hl, hasSum_zero]
  · simp [modeKernel, maskedPhase, maskedKernel, hk, hasSum_zero]

include hV in
/-- The literal retained-band kernel is integrable against each L² input at every output momentum. -/
theorem maskedKernel_integrable (ha : Summable (fun n => ‖a n‖))
    (K : Space3 → Space3 → ℂ)
    (hK : ∀ k ∈ U, ∀ l ∈ V,
      HasSum (fun n => a n * ((scale * w (-k-l)) *
        (legPhase P n.1 k * legPhase P n.2 l))) (K k l))
    (v : 𝓛) (k : Space3) :
    Integrable (fun l => maskedKernel K U V k l * v l) ν := by
  let G (n : LegFrequency) (l : Space3) := modeKernel w (U := U) (V := V) P scale a n k l * v l
  have hG (n : LegFrequency) : Integrable (G n) ν :=
    modeKernel_integrable (U := U) w hV P scale a v n k
  have hp : ∀ l, HasSum (fun n => G n l) (maskedKernel K U V k l * v l) :=
    hasSum_maskedKernel_apply w P scale a K hK v k
  have hm : AEStronglyMeasurable (fun l => maskedKernel K U V k l * v l) ν :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset LegFrequency))
      (f := fun s l => ∑ n ∈ s, G n l)
      (fun s => Finset.aestronglyMeasurable_fun_sum s (fun n _ => (hG n).1))
      (ae_of_all _ hp)
  have hi : Integrable (fun l => w (-k-l) * v l) ν :=
    (shifted_memLp w (-k)).integrable_mul (Lp.memLp v)
  refine (hi.norm.const_mul (∑' n, ‖scale‖ * ‖a n‖)).mono' hm (ae_of_all _ fun l => ?_)
  have hb (n : LegFrequency) :
      ‖G n l‖ ≤ (‖scale‖ * ‖a n‖) * ‖w (-k-l) * v l‖ :=
    modeKernel_bound (U := U) (V := V) w P scale a v n k l
  have hs := (ha.mul_left ‖scale‖).mul_right ‖w (-k-l) * v l‖
  have hsum := hs.of_nonneg_of_le (fun n => norm_nonneg (G n l)) hb
  rw [← (hp l).tsum_eq, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hb hs)

include hV in
private theorem hasSum_integral_maskedKernel (ha : Summable (fun n => ‖a n‖))
    (K : Space3 → Space3 → ℂ)
    (hK : ∀ k ∈ U, ∀ l ∈ V,
      HasSum (fun n => a n * ((scale * w (-k-l)) *
        (legPhase P n.1 k * legPhase P n.2 l))) (K k l))
    (v : 𝓛) (k : Space3) :
    HasSum (fun n => ∫ l, modeKernel w (U := U) (V := V) P scale a n k l * v l)
      (∫ l, maskedKernel K U V k l * v l) := by
  have hi : Integrable (fun l => w (-k-l) * v l) ν :=
    (shifted_memLp w (-k)).integrable_mul (Lp.memLp v)
  have hterm := fun n => modeKernel_integrable (U := U) w hV P scale a v n k
  have hbound (n : LegFrequency) :
      (∫ l, ‖modeKernel w (U := U) (V := V) P scale a n k l * v l‖) ≤
        (‖scale‖ * ‖a n‖) * (∫ l, ‖w (-k-l) * v l‖) := by
    rw [← integral_const_mul]
    exact integral_mono (hterm n).norm (hi.norm.const_mul _)
      (modeKernel_bound (U := U) (V := V) w P scale a v n k)
  have hs : Summable (fun n => ∫ l, ‖modeKernel w (U := U) (V := V) P scale a n k l * v l‖) :=
    ((ha.mul_left ‖scale‖).mul_right _).of_nonneg_of_le
      (fun n => integral_nonneg (fun l => norm_nonneg _)) hbound
  have he (l : Space3) : (∑' n, modeKernel w (U := U) (V := V) P scale a n k l * v l) =
      maskedKernel K U V k l * v l :=
    (hasSum_maskedKernel_apply w P scale a K hK v k l).tsum_eq
  simpa only [he] using hasSum_integral_of_summable_integral_norm hterm hs

/-- An absolutely summable separated expansion on the two bands reconstructs the installed
two-leg Lebesgue integral almost everywhere for every L² input. -/
theorem kernelOp_ae_integral (ha : Summable (fun n => ‖a n‖))
    (K : Space3 → Space3 → ℂ)
    (hK : ∀ k ∈ U, ∀ l ∈ V,
      HasSum (fun n => a n * ((scale * w (-k-l)) *
        (legPhase P n.1 k * legPhase P n.2 l))) (K k l))
    (v : 𝓛) :
    ⇑(kernelOp w hC hw hU hV P scale a v) =ᵐ[ν] fun k => ∫ l, maskedKernel K U V k l * v l := by
  let ev := ContinuousLinearMap.apply ℂ 𝓛 v
  let F (n : LegFrequency) := modeOp w hC hw hU hV P scale a n
  have hs : Summable (fun n => ‖F n‖) := summable_modeOp_norm w hC hw hU hV P scale a ha
  have hg (n : LegFrequency) : ‖F n v‖ ≤ ‖v‖ * ‖F n‖ := by
    rw [mul_comm]
    exact (F n).le_opNorm v
  have hsum : Summable (fun n => ‖F n v‖) :=
    (hs.mul_left ‖v‖).of_nonneg_of_le (fun _ => norm_nonneg _) hg
  have hj : kernelOp w hC hw hU hV P scale a v = ∑' n, F n v := ev.map_tsum hs.of_norm
  rw [hj]
  have he : ∀ᵐ k ∂ν, ∀ n, F n v k = ∫ l, modeKernel w (U := U) (V := V) P scale a n k l * v l := by
    rw [ae_all_iff]
    exact fun n => modeOp_ae_integral w hC hw hU hV P scale a n v
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hsum), he]
    with k hk hke
  exact hk.unique ((hasSum_integral_maskedKernel w hV P scale a ha K hK v k).congr_fun
    hke)

end Integral


/-- A cut Cartesian far-row symbol defines its literal retained-band operator on Lebesgue L².
The bound multiplies the marked wave's spatial Fourier bound by the coefficient budget of
the periodized symbol, including the extracted scalar. -/
theorem cut_cartesian_kernel_operator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {P : ℝ}, 0 < P → ∀ (F : (TwoLeg → ℝ) → ℂ),
      ContDiff ℝ 7 F → tsupport F ⊆ Metric.ball 0 (P / 2) →
      ∀ {D₀ D₇ : ℝ}, (∀ x, ‖F x‖ ≤ D₀) → (∀ x, ‖iteratedFDeriv ℝ 7 F x‖ ≤ D₇) →
      ∀ (w : 𝓢(Space3, ℂ)) {C : ℝ}, 0 < C → (∀ k, ‖(𝓕 w) k‖ ≤ C) →
      ∀ (K : Space3 → Space3 → ℂ) (scale : ℂ) (U V : Set Space3),
      MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ∀ l ∈ V, cartesianPair k l ∈ Metric.ball 0 (P / 2)) →
      (∀ k ∈ U, ∀ l ∈ V, K k l = (scale * w (-k-l)) * F (cartesianPair k l)) →
      ∃ T : 𝓛 →L[ℂ] 𝓛,
        ‖T‖ ≤ (‖scale‖ * C) * (A * max D₀ (P ^ 7 * D₇)) ∧
        ∀ v : 𝓛, (∀ k, Integrable (fun l => maskedKernel K U V k l * v l) ν) ∧
          ⇑(T v) =ᵐ[ν] fun k => ∫ l, maskedKernel K U V k l * v l := by
  obtain ⟨A, hA, hSeries⟩ := cut_cartesian_kernel_expansion
  refine ⟨A, hA, ?_⟩
  intro P hP F hF hSupp D₀ D₇ h₀ h₇ w C hC hw K scale U V hU hV hBands hK
  obtain ⟨a, ha, hBound, hSum⟩ := hSeries hP F hF hSupp h₀ h₇ K w scale U V hBands hK
  refine ⟨kernelOp w hC hw hU hV P scale a, ?_, ?_⟩
  · exact (kernelOp_norm_le w hC hw hU hV P scale a ha).trans
      (mul_le_mul_of_nonneg_left hBound (by positivity))
  · exact fun v => ⟨maskedKernel_integrable w hV P scale a ha K hSum v,
      kernelOp_ae_integral w hC hw hU hV P scale a ha K hSum v⟩

end QG.Scalar.Binding.ReceiptFarKernelOperator
