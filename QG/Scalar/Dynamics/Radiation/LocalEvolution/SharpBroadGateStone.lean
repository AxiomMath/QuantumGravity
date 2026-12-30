import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Spectral.Core

/-! Extend a bounded gate comparison from a graph core and propagate
its generator error along a signed Stone orbit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private orbit_graph group_zero from QG.Boson.Propagation
open private cauchy_of_bound from QG.Spectral.Core

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A uniform generator defect along the gated incident orbit bounds
the signed time intertwining error for any bounded linear gate. -/
theorem broad_gate_stone (A B : Spectrum completedHilbert)
    {U V : ℝ → Unitary completedHilbert completedHilbert}
    (hU : Stone A U) (hV : Stone B V) (G : Op completedHilbert)
    {v v' : completedHilbert.E} (hv : Graph B.operator v v') (t : ℝ) {M : ℝ}
    (hGap : ∀ s ∈ Icc (0:ℝ) 1, ∃ a, Graph A.operator (G (V (t*s) v)) a ∧
      ‖G (V (t*s) v') - a‖ ≤ M) :
    ‖G (V t v) - U t (G v)‖ ≤ |t| * M := by
  let F (s : ℝ) := U (t - t*s) (G (V (t*s) v))
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ |t| * M := by
    obtain ⟨a, ha, hError⟩ := hGap s hs
    have hLin : HasDerivAt (fun q : ℝ => t*q) t s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
    have hLin' : HasDerivAt (fun q : ℝ => t - t*q) (-t) s := hLin.const_sub t
    have hV' := (orbit_graph hV (response_stone_group hV) hv (t*s)).1.scomp s hLin
    have hGV := (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hV'
    have hU' := (orbit_graph hU (response_stone_group hU) ha (t - t*s)).1.scomp s hLin'
    have hCont (z : completedHilbert.E) : ContinuousAt (fun q => U (t - t*q) z) s :=
      ((response_stone_continuous hU z).comp (by fun_prop)).continuousAt
    have hd := response_moving_clock_deriv (fun q => U (t - t*q)) hCont hGV hU'
    refine ⟨t • (Complex.I • U (t - t*s) (G (V (t*s) v') - a)), ?_, ?_⟩
    · change HasDerivAt F ((-t) • (Complex.I • U (t - t*s) a) +
        U (t - t*s) (G (t • (Complex.I • V (t*s) v')))) s at hd
      convert hd using 1
      rw [map_real_smul G G.continuous, map_real_smul (U _) (U _).continuous,
        map_smul, map_smul, map_sub, smul_sub, smul_sub, neg_smul]
      abel
    · rw [norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul,
        LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hError (abs_nonneg _)
  have hBound : ‖F 1 - F 0‖ ≤ |t| * M :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := deriv F)
      (fun s hs => (hD s hs).choose_spec.1.deriv ▸ (hD s hs).choose_spec.1.hasDerivWithinAt)
      (fun s hs => by
        obtain ⟨d, hd, hn⟩ := hD s (Ico_subset_Icc_self hs)
        rwa [hd.deriv])
  simpa only [F, mul_one, mul_zero, sub_self, sub_zero, group_zero (response_stone_group hU),
    group_zero (response_stone_group hV)] using hBound

/-- A core bound in the input residual `v - P v` extends to the full
incident graph by closedness of the target generator. -/
theorem broad_gate_graph (A B : Spectrum completedHilbert) {E : Submodule ℂ completedHilbert.E}
    (core : IsGraphCore B.operator (E : Set completedHilbert.E)) (G P : Op completedHilbert)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ E, ∀ y, Graph B.operator x y →
      ∃ z, Graph A.operator (G x) z ∧ ‖G y-z‖ ≤ C*‖x-P x‖)
    {v w : completedHilbert.E} (hg : Graph B.operator v w) :
    ∃ z, Graph A.operator (G v) z ∧ ‖G w-z‖ ≤ C*‖v-P v‖ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := core.approximate hg
  choose z hz hb using fun n => h _ (hxy n).1 _ (hxy n).2
  let defect (n : ℕ) := G (y n) - z n
  have hxP : Tendsto (fun n => x n - P (x n)) atTop (𝓝 (v - P v)) :=
    hx.sub ((P.continuous.tendsto _).comp hx)
  have hDefect (m n : ℕ) : ‖defect m - defect n‖ ≤ C * ‖(x m - P (x m)) - (x n - P (x n))‖ := by
    obtain ⟨a, ha, hBound⟩ := h _ (E.sub_mem (hxy m).1 (hxy n).1) _
      (graphSub (hxy m).2 (hxy n).2)
    have hSub := graphSub (hz m) (hz n)
    rw [← map_sub G] at hSub
    have hOutput : z m - z n = a := graphUnique hSub ha
    have hLeft : defect m - defect n = G (y m - y n) - a := by
      rw [← hOutput, map_sub]
      dsimp only [defect]
      abel
    have hRight : (x m - P (x m)) - (x n - P (x n)) = (x m - x n) - P (x m - x n) := by
      rw [map_sub]
      abel
    rwa [hLeft, hRight]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchy_of_bound hC hxP.cauchySeq hDefect)
  have hyG : Tendsto (fun n => G (y n)) atTop (𝓝 (G w)) :=
    (G.continuous.tendsto _).comp hy
  have hzLimit : Tendsto z atTop (𝓝 (G w-a)) :=
    (hyG.sub ha).congr fun n => by simp only [defect, sub_sub_cancel]
  have hClosed : A.operator.IsClosed := multClosed A Complex.continuous_ofReal.measurable
  refine ⟨G w-a, graphLimit hClosed ((G.continuous.tendsto _).comp hx) hzLimit
    (Eventually.of_forall hz), ?_⟩
  rw [sub_sub_cancel]
  exact le_of_tendsto_of_tendsto ha.norm (hxP.norm.const_mul C) (Eventually.of_forall hb)

end QG.Scalar.Dynamics.Radiation
