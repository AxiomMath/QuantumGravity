import QG.Scalar.Geometry.Dirichlet.VariationOrbit
import QG.Scalar.Geometry.Dirichlet.EllipticTestAux
import QG.Approximation.Symbols.Window

/-! Compact tests detect the weak first auxiliary variation, via the
Schwartz elliptic operator and the strong auxiliary completion. -/

noncomputable section
open Filter SchwartzMap
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical

set_option synthInstance.maxSize 2048

abbrev CompactTest := {f : Test // HasCompactSupport ⇑f}

-- See `taper_outside`, `windowMap` and `window_limit` in `QG.Approximation.Symbols.Window`.
theorem dense_compactTest : DenseRange (Subtype.val : CompactTest → Test) := by
  intro f
  let g : ℝ → Test := fun R => postcompCLM Complex.reCLM (windowMap R⁻¹ (complexify f))
  have hg : Tendsto g atTop (𝓝 f) := by
    have he : (postcompCLM Complex.reCLM) (complexify f) = f := by
      ext r
      exact Complex.ofReal_re _
    rw [← he]
    exact (postcompCLM Complex.reCLM).continuous.continuousAt.tendsto.comp
      (window_limit (complexify f))
  apply mem_closure_of_tendsto hg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hc : HasCompactSupport (⇑(g R)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    intro r hr
    by_contra hout
    have hRr : 2 * R ≤ ‖r‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hout
      exact (lt_of_not_ge hout).le
    apply hr
    simp only [g, postcompCLM_apply, window_apply, taper_outside hR hRr, zero_smul, map_zero]
  exact ⟨⟨g R,hc⟩,rfl⟩

private theorem compactAux_components (a : TestAux) :
    compactAux a ↔ HasCompactSupport (a.1.1 : Function3) ∧
      HasCompactSupport (a.2.1 : Function3) ∧
      (∀ i, HasCompactSupport (a.1.2 i : Function3)) ∧
      (∀ i, HasCompactSupport (a.2.2 i : Function3)) := by
  constructor
  · intro h
    let get (i : AuxiliarySlot) := (h (auxiliarySlot (testAux a) i) (auxiliarySlot_mem _ i)).1
    exact ⟨get (false, none), get (true, none),
      fun i => get (false, some i), fun i => get (true, some i)⟩
  · rintro ⟨hu,hn,hY,hV⟩ f hf
    simp only [testAux, auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hf
    rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact ⟨hu, fun n => a.1.1.smooth n⟩
    · exact ⟨hn, fun n => a.2.1.smooth n⟩
    · exact ⟨hY i, fun n => (a.1.2 i).smooth n⟩
    · exact ⟨hV i, fun n => (a.2.2 i).smooth n⟩

private abbrev CompactTestPotential := CompactTest × (Axis → CompactTest)

private def ofCompactPotential : CompactTestPotential → Test × (Axis → Test) :=
  Prod.map Subtype.val (Pi.map fun _ => Subtype.val)

theorem dense_compactAux :
    DenseRange (Subtype.val : {b : TestAux // compactAux b} → TestAux) := by
  have hp : DenseRange ofCompactPotential :=
    dense_compactTest.prodMap (DenseRange.piMap fun _ : Axis => dense_compactTest)
  intro a
  apply closure_mono ?_ ((hp.prodMap hp) a)
  rintro _ ⟨b,rfl⟩
  have hb : compactAux (Prod.map ofCompactPotential ofCompactPotential b) :=
    (compactAux_components _).2 ⟨b.1.1.property, b.2.1.property,
      fun i => (b.1.2 i).property, fun i => (b.2.2 i).property⟩
  exact ⟨⟨_,hb⟩,rfl⟩

theorem dense_includeCompactAux (s : ℕ) :
    DenseRange (fun b : {b : TestAux // compactAux b} => includeAux s b.val) :=
  (dense_aux s).comp dense_compactAux (includeAux s).continuous

private theorem compact_testLap {f : Test} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(testLap f) := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  intro x hx
  by_contra h
  apply hx
  simp only [testLap, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Function.notMem_support.mp
  intro hi
  apply h
  exact ((SchwartzMap.tsupport_lineDerivOp_subset (axis i) (testD i f)).trans
    (SchwartzMap.tsupport_lineDerivOp_subset (axis i) f)) (subset_closure hi)

theorem ellipticTest_compact {f : Test} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(ellipticTest f) :=
  (hf.sub (compact_testLap hf)).add (compact_testLap (compact_testLap hf))

theorem ellipticAux_compact {b : TestAux} (hb : compactAux b) :
    compactAux (ellipticAux b) := by
  obtain ⟨hu,hn,hY,hV⟩ := (compactAux_components b).mp hb
  exact (compactAux_components _).mpr ⟨ellipticTest_compact hu, ellipticTest_compact hn,
    fun i => ellipticTest_compact (hY i), fun i => ellipticTest_compact (hV i)⟩

/-- A bounded functional recovering the weak form on elliptic tests is zero
exactly when the weak form vanishes on compact smooth variations. -/
theorem weakVariation_eq_zero_iff (c : Constants) (y : Amp) (a : Aux)
    (F : Auxiliary 2 →L[ℝ] ℝ)
    (hF : ∀ b : TestAux, F (includeAux 2 b) = weakVariation c y a (testAux (ellipticAux b))) :
    F = 0 ↔ ∀ v, QG.ScalarModel.variation v → weakVariation c y a v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨q,rfl⟩ := exists_testAux hv
    obtain ⟨b,rfl⟩ := ellipticAux_surjective q
    rw [← hF b, h, _root_.zero_apply]
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    have he : (fun z => F z) = (fun _ : Auxiliary 2 => 0) :=
      (dense_includeCompactAux 2).equalizer F.continuous continuous_const (funext fun b => by
        change F (includeAux 2 b.val) = 0
        rw [hF]
        exact h (testAux (ellipticAux b.val)) (ellipticAux_compact b.property))
    exact congrFun he u

/-- Under the regularity of the canonical first variation, zero strong
functional is precisely the criticality field of Energy.Stationary. -/
theorem stationaryCritical_iff_zero (c : Constants) (y : Amp) (a : Aux)
    (F : Auxiliary 2 →L[ℝ] ℝ)
    (hF : ∀ b : TestAux, F (includeAux 2 b) = weakVariation c y a (testAux (ellipticAux b)))
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) :
    F = 0 ↔ ∀ v, QG.ScalarModel.variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0 := by
  rw [weakVariation_eq_zero_iff c y a F hF]
  constructor
  · intro h v hv
    simpa only [h v hv] using zeroSource_action_hasDerivAt_weakVariation hr hy ha hf hv
  · intro h v hv
    exact (zeroSource_action_hasDerivAt_weakVariation hr hy ha hf hv).unique (h v hv)

end QG.Scalar.Geometry.Dirichlet
