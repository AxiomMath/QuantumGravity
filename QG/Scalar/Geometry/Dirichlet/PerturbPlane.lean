import QG.Scalar.Geometry.Dirichlet.PerturbAffine
import QG.Canonical.EnergyForm
import QG.Canonical.RegularPoint
import QG.Canonical.PlaneMargins

/-! The nearby canonical action on each compact test plane can be
differentiated on a compact spatial set. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

/-- The union of the compact supports of the eight scalar slots. -/
def auxiliarySupport (v : Aux) : Set Space3 := ⋃ i : AuxiliarySlot, tsupport (auxiliarySlot v i)

theorem auxiliarySupport_compact {v : Aux} (hv : QG.ScalarModel.variation v) :
    IsCompact (auxiliarySupport v) :=
  isCompact_iUnion fun i => (hv _ (auxiliarySlot_mem v i)).1

private theorem auxSlot_and_partialD_vanish {v : Aux} {x : Space3}
    (hx : x ∉ auxiliarySupport v) (s : AuxiliarySlot) (j : Axis) :
    auxiliarySlot v s x = 0 ∧ partialD (auxiliarySlot v s) j x = 0 := by
  have h : x ∉ tsupport (auxiliarySlot v s) := fun ht => hx (mem_iUnion.mpr ⟨s, ht⟩)
  have hc : IsClosed (tsupport (auxiliarySlot v s)) := isClosed_closure
  have e : auxiliarySlot v s =ᶠ[𝓝 x] 0 := by
    filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have ed := (e.fderiv (𝕜 := ℝ)).eq_of_nhds
  refine ⟨e.eq_of_nhds, ?_⟩
  rw [partialD, ed]
  exact congrFun (partialD_zero j) x

private theorem zeroDirection {v : Aux} {x : Space3} (hx : x ∉ auxiliarySupport v) :
    (∀ (H : DensityValues) t, H.shiftBy (densityValuesDirection v x) t = H) ∧
      (∀ (D : DensityRates) t, D.shiftBy (densityRatesDirection v x) t = D) := by
  have hu (j : Axis) := auxSlot_and_partialD_vanish hx (false, none) j
  have hY (i j : Axis) := auxSlot_and_partialD_vanish hx (false, some i) j
  have hn (j : Axis) := auxSlot_and_partialD_vanish hx (true, none) j
  have hV (i j : Axis) := auxSlot_and_partialD_vanish hx (true, some i) j
  have hU : v.1.1 x = 0 := (hu 0).1
  have hN : v.2.1 x = 0 := (hn 0).1
  have hV₀ (i : Axis) : v.2.2 i x = 0 := (hV i 0).1
  have hD (j : Axis) : partialD v.1.1 j x = 0 := (hu j).2
  have hDN (j : Axis) : partialD v.2.1 j x = 0 := (hn j).2
  have hDY (i j : Axis) : partialD (v.1.2 i) j x = 0 := (hY i j).2
  have hDV (i j : Axis) : partialD (v.2.2 i) j x = 0 := (hV i j).2
  constructor
  · intro H t
    cases H
    simp only [DensityValues.shiftBy, densityValuesDirection, hN, mul_zero, add_zero]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hU, zero_mul, smul_zero, add_zero]
    · funext i
      simp only [hV₀ i, mul_zero, add_zero]
  · intro D t
    cases D
    simp only [DensityRates.shiftBy, densityRatesDirection, mul_zero, add_zero]
    congr 1
    · funext k i j
      simp only [hD k, zero_mul, mul_zero, add_zero]
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, longitudinal, divergence, hDY,
        add_zero, Finset.sum_const_zero, mul_zero, sub_zero, smul_zero]
    · funext i
      simp only [hDN i, mul_zero, add_zero]
    · funext i j
      simp only [hDV j i, mul_zero, add_zero]

def firstAuxDensity (c : Constants) (y : Amp) (a : Aux) (x : Space3) : ℝ :=
  firstDensity c (Energy.data y) (Energy.potentials a) (Energy.multipliers a) x

private theorem firstAuxDensity_step_eq {c : Constants} {y : Amp} {a v : Aux} {x : Space3}
    (hx : x ∉ auxiliarySupport v) (t : ℝ)
    (ha : ∀ f ∈ auxFields a, DifferentiableAt ℝ f x)
    (hv : ∀ f ∈ auxFields v, DifferentiableAt ℝ f x)
    (hm : ∀ i j, DifferentiableAt ℝ (fun x => (spatialMetric c y a x) i j) x) :
    firstAuxDensity c y (a + t • v) x = firstAuxDensity c y a x := by
  unfold firstAuxDensity
  rw [firstDensity_eq_ratePair, firstDensity_eq_ratePair,
    densityValues_affine, densityRates_affine c (Energy.data y) a v t x ha hv hm]
  rw [(zeroDirection hx).1, (zeroDirection hx).2]

private theorem firstAuxDensity_action {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hf : Energy.finite c y 0 a) :
    Integrable (firstAuxDensity c y a) ∧ Energy.action c y 0 a = ∫ x, firstAuxDensity c y a x := by
  have he (x : Space3) : Energy.density c y 0 a x = firstAuxDensity c y a x := by
    rw [Energy.density_eq_first hr, Energy.source_off c y 0 a x rfl, add_zero]
    rfl
  have h := Energy.integral_density hf
  rw [funext he] at h
  exact ⟨h.1, h.2.symm⟩

/-- Near the origin of a compact variation plane, the canonical action
difference is the compact spatial integral of the first-order density difference. -/
theorem compact_firstAuxDensity_action {c : Constants} {y : Amp} {a v w : Aux}
    (h : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      Energy.action c y 0 (a + p.1 • v + p.2 • w) - Energy.action c y 0 a =
        ∫ x in auxiliarySupport v ∪ auxiliarySupport w,
          firstAuxDensity c y (a + p.1 • v + p.2 • w) x - firstAuxDensity c y a x := by
  let K := auxiliarySupport v ∪ auxiliarySupport w
  have hK := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  have hr := Energy.regularPoint_of_stationary h hy
  have ha := firstAuxDensity_action hr h.defined
  filter_upwards [(h.planes v w hv hw).1, Energy.plane_margins hr hv hw] with p hp hm
  let b := a + p.1 • v
  let d := b + p.2 • w
  have hrd := Energy.regularPoint_of_stationary_two_variations h hy hv hw p.1 p.2 hm
  have hd := firstAuxDensity_action hrd hp
  have hsp (u : Aux) (t : ℝ) (hu : QG.ScalarModel.variation u) (x : Space3) :
      ∀ f ∈ auxFields (a + t • u), DifferentiableAt ℝ f x := by
    have hh (f g : Function3) (hf : f ∈ auxFields a) (hg : g ∈ auxFields u) :
        DifferentiableAt ℝ (f + t • g) x :=
      (((h.regular f hf).1 1).differentiable one_ne_zero x).add
        ((((hu g hg).2 1).differentiable one_ne_zero x).const_smul t)
    intro f hf
    simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hh _ _ (auxiliarySlot_mem a (false, none)) (auxiliarySlot_mem u (false, none))
    · exact hh _ _ (auxiliarySlot_mem a (true, none)) (auxiliarySlot_mem u (true, none))
    · exact hh _ _ (auxiliarySlot_mem a (false, some i)) (auxiliarySlot_mem u (false, some i))
    · exact hh _ _ (auxiliarySlot_mem a (true, some i)) (auxiliarySlot_mem u (true, some i))
  have hm_b (i j : Axis) (x : Space3) :
      DifferentiableAt ℝ (fun x => (spatialMetric c y b x) i j) x := by
    have hu : DifferentiableAt ℝ b.1.1 x := hsp v p.1 hv x _ (auxiliarySlot_mem b (false, none))
    have hq := (Energy.position_smooth hy (tt i j)).differentiable (by norm_num) x
    exact ((differentiableAt_const (c := (1 : ℝ))).add hu).mul_const _ |>.add (hq.const_mul _)
  have hzero (x : Space3) (hx : x ∉ K) :
      firstAuxDensity c y d x - firstAuxDensity c y a x = 0 := by
    have hvx : x ∉ auxiliarySupport v := fun hx' => hx (Or.inl hx')
    have hwx : x ∉ auxiliarySupport w := fun hx' => hx (Or.inr hx')
    have hdw := firstAuxDensity_step_eq hwx p.2 (hsp v p.1 hv x)
      (fun f hf => ((hw f hf).2 1).differentiable one_ne_zero x)
      (fun i j => hm_b i j x)
    have hdv := firstAuxDensity_step_eq hvx p.1
      (fun f hf => ((h.regular f hf).1 1).differentiable one_ne_zero x)
      (fun f hf => ((hv f hf).2 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x)
    change firstAuxDensity c y d x = firstAuxDensity c y b x at hdw
    rw [hdw, hdv, sub_self]
  change Energy.action c y 0 d - Energy.action c y 0 a = _
  rw [hd.2, ha.2, ← integral_sub hd.1 ha.1, ← integral_indicator hK.measurableSet]
  apply integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hzero x hx]

end QG.Scalar.Geometry
