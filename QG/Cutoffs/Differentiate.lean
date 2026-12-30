import QG.Spectral.Calculus
import QG.Recognition.Uniform

/-! Two rules for strong derivatives. A moving unitary only needs orbit
continuity on the input derivative. For a closed operator, integrate the
continuous candidate image on a parameter segment in the graph quotient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {x y : ℝ → H.E} {v w : H.E} {t : ℝ}

theorem fixedDerivative (A : Op H) (h : HasDerivAt x v t) :
    HasDerivAt (fun s => A (x s)) (A v) t :=
  ((A.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h

/-- The extra graph pair for the derivative is essential. -/
theorem closedDerivative {A : PartialOp H} (ha : A.IsClosed)
    {f k : ℝ → H.E} (hd : ∀ s, HasDerivAt x (f s) s)
    (hg : ∀ s, Graph A (x s) (y s)) (hk : ∀ s, Graph A (f s) (k s))
    (hc : Continuous k) (t : ℝ) : HasDerivAt y (k t) t := by
  let _ : IsClosed (A.graph : Set (H.E × H.E)) := ha
  let F (s : ℝ) := y 0 + ∫ r in (0 : ℝ)..s, k r
  have dF (s : ℝ) : HasDerivAt F (k s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  let Q := A.graph.mkQL.restrictScalars ℝ
  let G (s : ℝ) := Q (x s, F s)
  have dG (s : ℝ) : HasDerivAt G 0 s := by
    have he : Q (f s, k s) = 0 :=
      (Submodule.Quotient.mk_eq_zero A.graph).mpr (Recognition.graphMem.mp (hk s))
    rw [← he]
    exact Q.hasFDerivAt.comp_hasDerivAt s ((hd s).prodMk (dF s))
  have h0 : G 0 = 0 := by
    have he : F 0 = y 0 := by simp [F]
    unfold G
    rw [he]
    exact (Submodule.Quotient.mk_eq_zero A.graph).mpr (Recognition.graphMem.mp (hg 0))
  have he : y = F := by
    funext s
    have hG := is_const_of_deriv_eq_zero (fun a => (dG a).differentiableAt)
      (fun a => (dG a).deriv) s 0
    exact Spectral.graphUnique (hg s) (Recognition.graphMem.mpr
      ((Submodule.Quotient.mk_eq_zero A.graph).mp (hG.trans h0)))
  rw [he]
  exact dF t

/-- Product rule on an isometric orbit, in the strong topology. -/
theorem unitaryDerivative (U : ℝ → Unitary H H) (h0 : ∀ a, U 0 a = a)
    (hU : ∀ a, Tendsto (fun t => U t a) (𝓝 0) (𝓝 a))
    (hx : HasDerivAt x v 0) (h : HasDerivAt (fun t => U t (x 0)) w 0) :
    HasDerivAt (fun t => U t (x t)) (v + w) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf := hx.tendsto_slope_zero
  have hw := h.tendsto_slope_zero
  simp only [zero_add, h0] at hw hf ⊢
  have hu : Tendsto (fun t => U t (t⁻¹ • (x t - x 0))) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    apply ((hU v).mono_left nhdsWithin_le_nhds).congr_dist
    simp only [LinearIsometryEquiv.dist_map]
    simpa using (tendsto_const_nhds (x := v)).dist hf
  apply (hu.add hw).congr
  intro s
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_sub, ← smul_add, sub_add_sub_cancel]

theorem orbitAtZero (U : ℝ → Unitary H H) {T : PartialOp H}
    (hd : Dense (T.domain : Set H.E)) (h0 : ∀ a, U 0 a = a)
    (h : ∀ x ∈ T.domain, ContinuousAt (fun t => U t x) 0)
    (x : H.E) : Tendsto (fun t => U t x) (𝓝 0) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hnear⟩ := Metric.mem_closure_iff.mp (hd x) (ε / 3) (by positivity)
  have hc := (h y hy).tendsto
  rw [h0] at hc
  filter_upwards [Metric.tendsto_nhds.mp hc (ε / 3) (by positivity)] with s hs
  apply lt_of_le_of_lt (dist_triangle4 _ (U s y) y _)
  rw [LinearIsometryEquiv.dist_map, dist_comm y]
  linarith

end QG.Cutoffs
