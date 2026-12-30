import QG.Recognition.Square
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Continuous threshold curves and finite sampling in norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory

open QG.Recognition

set_option autoImplicit false

/-- A continuous curve with limits at both ends can be sampled by finitely
many thresholds. The selected samples form an initial segment of the grid. -/
theorem newton_hit_threshold_grid {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E) (hF : Continuous F) (hBot : Tendsto F atBot (𝓝 0))
    {y : E} (hTop : Tendsto F atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (a : ℕ → ℝ), ∀ t : ℝ, ∃ k ≤ d,
      (∀ i < d, a i ≤ t ↔ i < k) ∧
      ‖F t - (if k = 0 then 0 else F (a (k - 1)))‖ ≤ ε := by
  obtain ⟨l, hl⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hBot ε hε)
  obtain ⟨u, hu⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hTop (ε / 2) (half_pos hε))
  let L := min l 0
  let U := max u 1
  have hL : L ≤ l := min_le_left _ _
  have hU : u ≤ U := le_max_left _ _
  have hLU : L < U := (min_le_right l 0).trans_lt
    ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_right u 1))
  obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc L U) hF.continuousOn) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((U - L) / η)
  have hN₀ : 0 < (N : ℝ) := (div_pos (sub_pos.mpr hLU) hη).trans hN
  let step := (U - L) / (N : ℝ)
  have hStep₀ : 0 < step := div_pos (sub_pos.mpr hLU) hN₀
  have hStep : step < η := (div_lt_iff₀ hN₀).mpr (by
    simpa only [mul_comm η] using (div_lt_iff₀ hη).mp hN)
  let a (i : ℕ) := L + (i : ℝ) * step
  have ha : Monotone a := by
    intro i j hij
    exact add_le_add (le_refl L) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hStep₀.le)
  have hZero : a 0 = L := by simp [a]
  have hLast : a N = U := by
    dsimp only [a, step]
    rw [mul_comm, div_mul_cancel₀ _ hN₀.ne']
    ring
  have hInc (i : ℕ) : a (i + 1) = a i + step := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  refine ⟨N + 1, a, fun t => ?_⟩
  by_cases ht : U ≤ t
  · refine ⟨N + 1, le_rfl, fun i hi => iff_of_true ?_ hi, ?_⟩
    · exact (ha (Nat.le_of_lt_succ hi)).trans (hLast.le.trans ht)
    · rw [ite_eq_right (Nat.succ_ne_zero N), Nat.add_sub_cancel, hLast]
      rw [← dist_eq_norm]
      have ht' := hu t (hU.trans ht)
      have hU' := hu U hU
      exact (dist_triangle_right (F t) (F U) y).trans (by linarith)
  · have hEx : ∃ i : ℕ, t < a i := ⟨N, hLast.symm ▸ lt_of_not_ge ht⟩
    let k := Nat.find hEx
    have hkN : k ≤ N := Nat.find_min' hEx (hLast.symm ▸ lt_of_not_ge ht)
    have hkT : t < a k := Nat.find_spec hEx
    refine ⟨k, hkN.trans (Nat.le_succ N), fun i _ => ⟨fun hi => ?_, fun hi => ?_⟩, ?_⟩
    · exact lt_of_not_ge fun hik => (hkT.trans_le (ha hik)).not_ge hi
    · exact le_of_not_gt (Nat.find_min hEx hi)
    · cases hk : k with
      | zero =>
        simp only [ite_true]
        rw [hk, hZero] at hkT
        simpa only [dist_eq_norm] using (hl t (hkT.le.trans hL)).le
      | succ j =>
        have hjk : j < k := by omega
        have hBefore : a j ≤ t := le_of_not_gt (Nat.find_min hEx hjk)
        have hjN : j ≤ N := by omega
        have hjL : L ≤ a j := hZero.ge.trans (ha (Nat.zero_le j))
        have hjU : a j ≤ U := (ha hjN).trans hLast.le
        have hDist : dist t (a j) < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hBefore)]
          rw [hk, hInc] at hkT
          linarith
        simp only [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        rw [← dist_eq_norm]
        exact (hUniform t ⟨hjL.trans hBefore, le_of_lt (lt_of_not_ge ht)⟩
          (a j) ⟨hjL, hjU⟩ hDist).le

private theorem hitThreshold_sum {E : Type*} [AddCommGroup E] (a : ℕ → ℝ) (b : ℕ → E)
    {d k : ℕ} {t : ℝ} (hk : k ≤ d) (hOrder : ∀ i < d, a i ≤ t ↔ i < k) :
    (∑ i : Fin d, if a i ≤ t then b (i.val + 1) - b i else 0) = b k - b 0 := by
  have hFinset : (Finset.range d).filter (fun i => a i ≤ t) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hi, ht⟩ => (hOrder i hi).mp ht,
      fun hi => ⟨hi.trans_le hk, (hOrder i (hi.trans_le hk)).mpr hi⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => if a j ≤ t then b (j + 1) - b j else 0) d,
    ← Finset.sum_filter, hFinset, Finset.sum_range_sub]

/-- A continuous curve that vanishes at the left end and has a limit on
the right admits uniform approximation by finitely many threshold steps. -/
theorem newton_hit_threshold_step {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E) (hF : Continuous F) (hBot : Tendsto F atBot (𝓝 0))
    {y : E} (hTop : Tendsto F atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (a : Fin d → ℝ) (u : Fin d → E), ∀ t,
      ‖F t - ∑ i, if a i ≤ t then u i else 0‖ ≤ ε := by
  obtain ⟨d, a, hGrid⟩ := newton_hit_threshold_grid F hF hBot hTop hε
  let b : ℕ → E
    | 0 => 0
    | i + 1 => F (a i)
  refine ⟨d, fun i => a i, fun i => b (i.val + 1) - b i, fun t => ?_⟩
  obtain ⟨k, hk, hOrder, hError⟩ := hGrid t
  rw [hitThreshold_sum a b hk hOrder, show b 0 = 0 from rfl, sub_zero]
  have hSample : (if k = 0 then 0 else F (a (k - 1))) = b k := by
    cases k <;> simp [b]
  exact hSample ▸ hError

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℂ}
    (h : X → ℝ)

/-- The L² vector cut at a real or infinite threshold. -/
def newtonHitThresholdLp (g : X → ℂ) (t : EReal) : Lp ℂ 2 μ :=
  sqRep μ (((fun x => (h x : EReal)) ⁻¹' Iic t).indicator g)

theorem newton_hit_threshold_memLp (hh : Measurable h) (hg : MemLp g 2 μ) (t : EReal) :
    MemLp (((fun x => (h x : EReal)) ⁻¹' Iic t).indicator g) 2 μ :=
  hg.indicator ((measurable_coe_real_ereal.comp hh) measurableSet_Iic).nullMeasurableSet

/-- The threshold curve is continuous when each level set contributes
zero to the input vector. The argument includes both infinite endpoints. -/
theorem newton_hit_threshold_continuous (hh : Measurable h) (hg : MemLp g 2 μ)
    (hNoAtom : ∀ t : ℝ, ∀ᵐ x ∂μ, g x ≠ 0 → h x ≠ t) :
    Continuous (newtonHitThresholdLp (μ := μ) h g) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let S (t : EReal) := (fun x => (h x : EReal)) ⁻¹' Iic t
  let G (t : EReal) := (S t).indicator g
  let D (t : EReal) := G t - G s
  have hG (t : EReal) : MemLp (G t) 2 μ := newton_hit_threshold_memLp h hh hg t
  have hD (t : EReal) : MemLp (D t) 2 μ := (hG t).sub (hG s)
  have hBound (t : EReal) (x : X) : ‖‖D t x‖ ^ 2‖ ≤ ‖g x‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : x ∈ S t <;> by_cases hs : x ∈ S s <;> simp [D, G, ht, hs]
  have hNe : ∀ᵐ x ∂μ, g x ≠ 0 → (h x : EReal) ≠ s := by
    induction s using EReal.rec with
    | bot => exact ae_of_all _ fun x _ => EReal.coe_ne_bot (h x)
    | coe t =>
      exact (hNoAtom t).mono fun _ hx hn he => hx hn (EReal.coe_eq_coe_iff.mp he)
    | top => exact ae_of_all _ fun x _ => EReal.coe_ne_top (h x)
  have hStable : ∀ᵐ x ∂μ, ∀ᶠ t in 𝓝 s, D t x = 0 := by
    filter_upwards [hNe] with x hx
    by_cases hgx : g x = 0
    · exact Eventually.of_forall fun t => by simp [D, G, indicator_apply, hgx]
    · have hSelect : ∀ᶠ t : EReal in 𝓝 s, x ∈ S t ↔ x ∈ S s := by
        rcases lt_or_gt_of_ne (hx hgx) with hn | hn
        · exact (tendsto_id.eventually_const_lt hn).mono fun _ ht => iff_of_true ht.le hn.le
        · exact (tendsto_id.eventually_lt_const hn).mono fun _ ht => iff_of_false ht.not_ge hn.not_ge
      filter_upwards [hSelect] with t ht
      by_cases hs : x ∈ S s
      · simp [D, G, hs, ht.mpr hs]
      · have hts : x ∉ S t := fun hx => hs (ht.mp hx)
        simp [D, G, hs, hts]
  have hLim : Tendsto (fun t => ∫ x, ‖D t x‖ ^ 2 ∂μ) (𝓝 s) (𝓝 0) := by
    have hInt := tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : X => (0 : ℝ)) (fun x => ‖g x‖ ^ 2)
      (Eventually.of_forall fun t => (hD t).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun t => ae_of_all _ (hBound t))
      (hg.integrable_norm_pow (by decide))
      (hStable.mono fun _ hx => tendsto_const_nhds.congr' (hx.mono fun _ ht => by simp [ht]))
    simpa only [integral_zero, Pi.pow_apply] using hInt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hDist (t : EReal) :
      dist (newtonHitThresholdLp h g t : Lp ℂ 2 μ) (newtonHitThresholdLp h g s) =
        Real.sqrt (∫ x, ‖D t x‖ ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← sqNorm (hD t), Real.sqrt_sq (norm_nonneg _)]
    exact congrArg norm (sqSub (hG t) (hG s)).symm
  have hRoot := (Real.continuous_sqrt.tendsto 0).comp hLim
  rw [Real.sqrt_zero] at hRoot
  exact hRoot.congr fun t => (hDist t).symm

end QG.Scalar.Laboratory
