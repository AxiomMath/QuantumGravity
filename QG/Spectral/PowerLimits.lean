import QG.Spectral.Forms
import QG.Spectral.Unbounded

/-! Strong graph convergence at every strictly lower order, including
fractional orders, along arbitrary filters. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type*} {l : Filter ι} {A : ι → Spectrum H} {B : Spectrum H}
    {p q C : ℝ} {xᵢ yᵢ : ι → H.E} {x y : H.E}

theorem powerLimitBound
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) (hq : 0 ≤ q) (hx : Tendsto xᵢ l (𝓝 x))
    (hb : ∃ᶠ i in l, (A i).graphBound q (xᵢ i) C) : B.graphBound q x C :=
  unboundedLimitBound h (powerContinuous hq) hx hb

/-- The constants depend only on the two orders and the higher graph
bound. In particular the cutoff is independent of the vector and PVM. -/
theorem powerSquareTail (hp : 0 ≤ p) (hpq : p < q) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {H : Hilbert} (B : Spectrum H), B.nonnegative → ∀ x : H.E, B.graphBound q x C →
      (∫ t in {t | R < ‖powerSymbol p t‖}, ‖powerSymbol p t‖ ^ 2 ∂B.law x) ≤ ε := by
  let δ := ε / (C ^ 2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hl := tendsto_rpow_neg_atTop (show 0 < 2 * (q - p) by linarith)
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hδ))
  let a := max r 1
  refine ⟨a ^ p, ?_⟩
  intro H S hs v hv
  obtain ⟨w, hw, hb⟩ := hv
  have hi := (powerMoment hs q v).mp hw.choose
  have hm := (S.domain _ (powerMeas p) v).mp (powerDomainAnti hs hpq.le hw.choose)
  let s := {t | a ^ p < ‖powerSymbol p t‖}
  have hsm : MeasurableSet s := measurableSet_lt measurable_const (powerMeas p).norm
  rw [← integral_indicator hsm]
  calc
    _ ≤ ∫ t, δ * (1 + t) ^ (2 * q) ∂S.law v := by
      apply integral_mono_ae (hm.indicator hsm) (hi.const_mul δ)
      filter_upwards [positiveAE hs v] with t ht
      have ht' : 0 < 1 + t := by positivity
      by_cases he : t ∈ s
      · rw [Set.indicator_of_mem he]
        change a ^ p < ‖powerSymbol p t‖ at he
        have hn : ‖powerSymbol p t‖ = (1 + t) ^ p := by
          rw [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
        rw [hn] at he ⊢
        have hr' : r ≤ 1 + t :=
          (le_max_left r 1).trans (le_of_not_ge fun ha =>
            he.not_ge (Real.rpow_le_rpow ht'.le ha hp))
        calc
          _ = (1 + t) ^ (-(2 * (q - p))) * (1 + t) ^ (2 * q) := by
            rw [← Real.rpow_add ht', show -(2 * (q - p)) + 2 * q = p + p by ring,
              Real.rpow_add ht', sq]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt (hr _ hr')) (by positivity)
      · rw [Set.indicator_of_notMem he]
        positivity
    _ = δ * ‖w‖ ^ 2 := by rw [integral_const_mul, powerNorm hs hw]
    _ ≤ δ * (C ^ 2 + 1) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (le_add_of_nonneg_right zero_le_one)) hδ.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- No rate of resolvent convergence or convergence at the top order is
needed. The conclusion includes maximal domain membership of the limit. -/
theorem lowerPowerLimit [l.NeBot]
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    (ha : ∀ᶠ i in l, (A i).nonnegative) (hB : B.nonnegative)
    (hp : 0 ≤ p) (hpq : p < q) (hx : Tendsto xᵢ l (𝓝 x))
    (hb : ∀ᶠ i in l, (A i).graphBound q (xᵢ i) C)
    (hg : ∀ᶠ i in l, Graph ((A i).power p) (xᵢ i) (yᵢ i)) :
    ∃ y, Graph (B.power p) x y ∧ Tendsto yᵢ l (𝓝 y) := by
  obtain ⟨_, hw, _⟩ := powerLimitBound h (hp.trans hpq.le) hx hb.frequently
  obtain ⟨y, hy, _⟩ := powerMono hB hpq.le hw
  refine ⟨y, hy, unboundedGraphLimits h (powerContinuous hp) hx hg hy ?_⟩
  intro ε hε
  obtain ⟨R, hR⟩ := powerSquareTail hp hpq C hε
  exact ⟨R, (ha.and hb).mono fun i hi => hR _ hi.1 _ hi.2⟩

/-- Strong convergence of inputs and a common high graph bound imply
convergence in all lower graph norms for a fixed number operator. -/
theorem fixedPowerLimit (hB : B.nonnegative) (hp : 0 ≤ p) (hpq : p < q)
    (hx : Tendsto xᵢ l (𝓝 x)) (hb : ∀ᶠ i in l, B.graphBound q (xᵢ i) C)
    (hg : ∀ᶠ i in l, Graph (B.power p) (xᵢ i) (yᵢ i))
    (hy : Graph (B.power p) x y) : Tendsto yᵢ l (𝓝 y) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨w, hw, ht⟩ := lowerPowerLimit (A := fun _ => B) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => hB) hB hp hpq hx hb hg
  rwa [← graphUnique hw hy]

end QG.Spectral
