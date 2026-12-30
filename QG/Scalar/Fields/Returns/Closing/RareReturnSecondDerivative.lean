import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Taylor's remainder in the closed comoving energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Filter MeasureTheory Set
open scoped Interval Topology

/-- A signed strength segment can be parametrized by `[0,1]`. Integrating
the graph of its second derivative gives the graph of its Taylor remainder
with the exact factor `1/2`. Only the second derivative needs graph data. -/
theorem rareReturn_graph_taylor_unit {H : Hilbert} {A : PartialOp H}
    (hA : A.IsClosed) {v v₁ v₂ g : ℝ → H.E} {M : ℝ}
    (h₁ : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt v (v₁ t) (Set.Icc 0 1) t)
    (h₂ : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt v₁ (v₂ t) (Set.Icc 0 1) t)
    (hV : IntervalIntegrable v₂ volume 0 1) (hG : IntervalIntegrable g volume 0 1)
    (hGraph : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioc 0 1),
      Graph A (v₂ t) (g t) ∧ ‖g t‖ ≤ M) :
    ∃ y, Graph A (v 1 - (v 0 + v₁ 0)) y ∧ ‖y‖ ≤ M / 2 := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  let weight (t : ℝ) := 1 - t
  have hweight : Continuous weight := continuous_const.sub continuous_id
  have hW' (t : ℝ) : HasDerivAt weight (-1) t := by
    simpa [weight] using (hasDerivAt_id t).const_sub 1
  have hU : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le hle
  have h₂' : ∀ t ∈ Set.uIcc 0 1, HasDerivWithinAt v₁ (v₂ t) (Set.uIcc 0 1) t := by
    simpa only [hU] using h₂
  have hV₁ : IntervalIntegrable v₁ volume 0 1 :=
    ContinuousOn.intervalIntegrable fun t ht => (h₂' t ht).continuousWithinAt
  have hFTC : (∫ t in (0 : ℝ)..1, v₁ t) = v 1 - v 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (fun t ht => (h₁ t ht).continuousWithinAt) ?_ hV₁
    intro t ht
    exact (h₁ t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hParts := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (u := weight) (u' := fun _ => -1) (fun t _ => (hW' t).hasDerivWithinAt) h₂'
    (continuous_const.intervalIntegrable _ _) hV
  simp only [weight, sub_self, sub_zero, zero_smul, one_smul, neg_one_smul,
    intervalIntegral.integral_neg, hFTC] at hParts
  have hTaylor : (∫ t in (0 : ℝ)..1, weight t • v₂ t) = v 1 - (v 0 + v₁ 0) := by
    rw [hParts]
    abel
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F (t : ℝ) : H.E × H.E := (weight t • v₂ t, weight t • g t)
  have hI : Integrable F μ :=
    (hV.continuousOn_smul hweight.continuousOn).1.prodMk
      (hG.continuousOn_smul hweight.continuousOn).1
  have hF : ∀ᵐ t ∂μ, F t ∈ A.graph := by
    filter_upwards [hGraph] with t ht
    change (weight t • v₂ t, weight t • g t) ∈ A.graph
    simp only [← Complex.coe_smul]
    exact A.graph.smul_mem (weight t : ℂ) (graphMem.mp ht.1)
  have hMem := ((A.graph.restrictScalars ℝ).convex).integral_mem (μ := μ) hA hF hI
  have hFirst : (∫ t, F t ∂μ).1 = ∫ t in (0 : ℝ)..1, weight t • v₂ t := by
    rw [intervalIntegral.integral_of_le hle]
    exact ((ContinuousLinearMap.fst ℝ H.E H.E).integral_comp_comm hI).symm
  have hSecond : (∫ t, F t ∂μ).2 = ∫ t in (0 : ℝ)..1, weight t • g t := by
    rw [intervalIntegral.integral_of_le hle]
    exact ((ContinuousLinearMap.snd ℝ H.E H.E).integral_comp_comm hI).symm
  refine ⟨∫ t in (0 : ℝ)..1, weight t • g t, ?_, ?_⟩
  · rw [← hTaylor, ← hFirst, ← hSecond]
    exact graphMem.mpr hMem
  have hNorm : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc 0 1 →
      ‖weight t • g t‖ ≤ weight t * M := by
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, hGraph] with t ht hg
    have hwt : 0 ≤ weight t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_left hg.2 hwt
  have hLinear : (∫ t in (0 : ℝ)..1, weight t) = 1 / 2 := by
    change (∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t - id t) = 1 / 2
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [id_eq, integral_id]
    norm_num
  have hBound := intervalIntegral.norm_integral_le_of_norm_le hle hNorm
    ((hweight.mul continuous_const).intervalIntegrable _ _)
  exact hBound.trans_eq (by rw [intervalIntegral.integral_mul_const, hLinear]; ring)

/-- The same Taylor bound in the original strength parameter, for either sign
of `b`. The operator can be any closed partial operator on the fixed carrier. -/
theorem rareReturn_graph_taylor_signed {H : Hilbert} {A : PartialOp H}
    (hA : A.IsClosed) {b M : ℝ} {v v₁ v₂ g : ℝ → H.E}
    (h₁ : ∀ t ∈ Set.uIcc 0 b, HasDerivWithinAt v (v₁ t) (Set.uIcc 0 b) t)
    (h₂ : ∀ t ∈ Set.uIcc 0 b, HasDerivWithinAt v₁ (v₂ t) (Set.uIcc 0 b) t)
    (hV : ContinuousOn v₂ (Set.uIcc 0 b)) (hG : ContinuousOn g (Set.uIcc 0 b))
    (hGraph : ∀ t ∈ Set.uIcc 0 b, Graph A (v₂ t) (g t) ∧ ‖g t‖ ≤ M) :
    ∃ y, Graph A (v b - (v 0 + (b : ℂ) • v₁ 0)) y ∧ ‖y‖ ≤ M * b ^ 2 / 2 := by
  let σ (t : ℝ) := b * t
  have hσ : Continuous σ := continuous_const.mul continuous_id
  have hσ' (t : ℝ) : HasDerivAt σ b t := by
    simpa [σ] using (hasDerivAt_id t).const_mul b
  have hMap : MapsTo σ (Set.Icc 0 1) (Set.uIcc 0 b) := by
    intro t ht
    rcases le_total 0 b with hb | hb
    · rw [uIcc_of_le hb]
      exact ⟨mul_nonneg hb ht.1, by simpa [σ] using mul_le_mul_of_nonneg_left ht.2 hb⟩
    · rw [uIcc_of_ge hb]
      exact ⟨by simpa [σ] using mul_le_mul_of_nonpos_left ht.2 hb,
        mul_nonpos_of_nonpos_of_nonneg hb ht.1⟩
  have h₁' (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      HasDerivWithinAt (fun a => v (σ a)) (b • v₁ (σ t)) (Set.Icc 0 1) t :=
    (h₁ (σ t) (hMap ht)).scomp t (hσ' t).hasDerivWithinAt hMap
  have h₂' (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      HasDerivWithinAt (fun a => b • v₁ (σ a)) (b ^ 2 • v₂ (σ t)) (Set.Icc 0 1) t := by
    have h := (h₂ (σ t) (hMap ht)).scomp t (hσ' t).hasDerivWithinAt hMap
    simpa only [pow_two, ← smul_smul, Function.comp_def] using h.fun_const_smul b
  have hInt (h : ℝ → H.E) (hc : ContinuousOn h (Set.uIcc 0 b)) :
      IntervalIntegrable (fun t => b ^ 2 • h (σ t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.smul (hc.comp hσ.continuousOn hMap)
  have hG' : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioc 0 1),
      Graph A (b ^ 2 • v₂ (σ t)) (b ^ 2 • g (σ t)) ∧
        ‖b ^ 2 • g (σ t)‖ ≤ M * b ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    obtain ⟨h, hn⟩ := hGraph (σ t) (hMap ⟨ht.1.le, ht.2⟩)
    refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact graphMem.mpr (A.graph.smul_mem _ (graphMem.mp h))
    · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  obtain ⟨y, hy, hyn⟩ := rareReturn_graph_taylor_unit hA h₁' h₂'
    (hInt v₂ hV) (hInt g hG) hG'
  exact ⟨y, by simpa only [σ, mul_zero, mul_one, Complex.coe_smul] using hy, hyn⟩

private theorem subpower_add_const {L F : ℕ → ℝ} {K : ℝ}
    (hL : Tendsto L atTop atTop) (hF : subpower atTop L F 0) (hK : 0 ≤ K) :
    subpower atTop L (fun n => |F n| + K) 0 := by
  intro ε hε
  have hε₂ : 0 < ε / 2 := half_pos hε
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hF (ε / 2) hε₂,
    ((tendsto_rpow_atTop hε₂).comp hL).eventually_ge_atTop (1 + K)] with n hLn hn hLarge
  have hPos : 0 < L n := zero_lt_one.trans_le hLn
  have hPow : 1 ≤ L n ^ (ε / 2) := Real.one_le_rpow hLn hε₂.le
  rw [zero_add] at hn
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hK), zero_add]
  calc
    _ ≤ L n ^ (ε / 2) + K := add_le_add_left hn _
    _ ≤ (1 + K) * L n ^ (ε / 2) := by
      nlinarith only [mul_nonneg hK (sub_nonneg.mpr hPow)]
    _ ≤ L n ^ (ε / 2) * L n ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hLarge (zero_le_one.trans hPow)
    _ = L n ^ ε := by rw [← Real.rpow_add hPos, show ε / 2 + ε / 2 = ε by ring]

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1600000 in
/-- The phase-corrected nonlinear remainder for the exact installed exit
follows from a centred comparison path with a subpower second derivative
in the half-order comoving graph. The comparison defect measures both the
exit and its first jet, which permits use of an ideal clock as well as the
physical path. One half-order estimate supplies every `0 ≤ j ≤ 1` with
the same phase, single column, and rate. -/
theorem rareReturn_nonlinear_of_centered_second_derivative
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (e : Canonical.Background x) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) {single : x.H.E}
    (hsingle : S.wave 1 single =ᵐ[volume] rareSingleSector r)
    (hsingle₀ : ∀ m, m ≠ 1 → S.wave m single =ᵐ[volume] 0)
    (hComparison :
      let d := closingPulse c T z hz
      ∃ (C : ℝ) (E : ℕ → ℝ), subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
        ∃ v₀ q : ℂ, ‖q‖ = 1 ∧ ∃ v v₁ v₂ g : ℝ → x.H.E,
          (∀ t ∈ Set.Icc 0 1, HasDerivWithinAt v (v₁ t) (Set.Icc 0 1) t) ∧
          (∀ t ∈ Set.Icc 0 1, HasDerivWithinAt v₁ (v₂ t) (Set.Icc 0 1) t) ∧
          IntervalIntegrable v₂ volume 0 1 ∧ IntervalIntegrable g volume 0 1 ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioc 0 1),
            Graph (x.F.energy.power (1/2)) (v₂ t) (g t) ∧
              ‖g t‖ ≤ 2 * |E n| * b n ^ 2) ∧
          let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
          let s := countScale L b n
          x.F.energy.graphBound (1/2)
            (q • V - v₀ • x.F.o - ((s : ℂ) • single + (b n : ℂ) • rareReturn_exitDerivative w d (L n)) -
              (v 1 - (v 0 + v₁ 0)))
            (C * s ^ 2 + |E n| * (|b n| / L n + |b n| * s))) :
    let d := closingPulse c T z hz
    ∃ (C : ℝ) (E : ℕ → ℝ), subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      ∃ v₀ q : ℂ, ‖q‖ = 1 ∧ ∃ u₁ : x.H.E,
        (S.wave 1 u₁ =ᵐ[volume]
          rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
        (∀ m, m ≠ 1 → S.wave m u₁ =ᵐ[volume] 0) ∧
        let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
        let s := countScale L b n
        ∀ j ∈ Set.Icc (0 : ℝ) 1,
          x.F.energy.graphBound (j/2)
            (q • V - v₀ • x.F.o - (u₁ + (b n : ℂ) • rareReturn_exitDerivative w d (L n)))
            (C * s ^ 2 + E n * (|b n| / L n + b n ^ 2 + |b n| * s)) := by
  let d := closingPulse c T z hz
  obtain ⟨A, K, hK, hA, hA₀, hRate⟩ :=
    rareReturnSingle_of_returnWave S hF e d hr L b hsmall hsingle hsingle₀
  obtain ⟨C, E, hE, hComp⟩ := hComparison
  refine ⟨C, fun n => |E n| + K, subpower_add_const hsmall.1 hE hK, ?_⟩
  filter_upwards [hA, hRate 1 (by norm_num), hComp,
    hsmall.1.eventually (eventually_gt_atTop 0)] with n hAₙ hRₙ hCompₙ hLₙ
  obtain ⟨v₀, q, hq, v, v₁, v₂, g, h₁, h₂, hV, hG, hGraph, hDefect⟩ := hCompₙ
  obtain ⟨y, hy, hyn⟩ := rareReturn_graph_taylor_unit (powerClosed x.F.energy (1/2))
    h₁ h₂ hV hG hGraph
  obtain ⟨a, ha, han⟩ := hRₙ
  obtain ⟨u, hu, hun⟩ := hDefect
  let s := countScale L b n
  let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
  have hAgraph : Graph (x.F.energy.power (1/2))
      (q • V - v₀ • x.F.o - (A n + (b n : ℂ) • rareReturn_exitDerivative w d (L n))) (u + y - a) := by
    have hSum := graphMem.mpr ((x.F.energy.power (1/2)).graph.sub_mem
      ((x.F.energy.power (1/2)).graph.add_mem (graphMem.mp hu) (graphMem.mp hy)) (graphMem.mp ha))
    convert hSum using 1
    simp only [Prod.fst_add, V, d]
    abel
  have hS : 0 ≤ s := mul_nonneg hLₙ.le (sq_nonneg _)
  have hBase : 0 ≤ |b n| / L n + b n ^ 2 := by positivity
  have hNorm : ‖u + y - a‖ ≤ C * s ^ 2 + (|E n| + K) * (|b n| / L n + b n ^ 2 + |b n| * s) := by
    change ‖y‖ ≤ (2 * |E n| * b n ^ 2) / 2 at hyn
    change ‖u‖ ≤ C * s ^ 2 + |E n| * (|b n| / L n + |b n| * s) at hun
    change ‖a‖ ≤ K * |b n| * |s| at han
    rw [abs_of_nonneg hS] at han
    calc
      ‖u + y - a‖ ≤ (‖u‖ + ‖y‖) + ‖a‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (C * s ^ 2 + |E n| * (|b n| / L n + |b n| * s)) +
          (2 * |E n| * b n ^ 2) / 2 + K * |b n| * s := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hK hBase]
  refine ⟨v₀, q, hq, A n, hAₙ, hA₀ n, fun j hj => ?_⟩
  obtain ⟨p, hp, hpn⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (show j / 2 ≤ 1 / 2 by linarith [hj.2]) hAgraph
  exact ⟨p, hp, hpn.trans hNorm⟩

end QG.Scalar.Fields
