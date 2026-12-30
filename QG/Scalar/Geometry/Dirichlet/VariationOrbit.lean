import QG.Scalar.Geometry.Dirichlet.AuxOrbit
import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import QG.Scalar.Geometry.Dirichlet.FirstVariationAction

/-! Covariance of the weak auxiliary variation on the actual translated fields. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

private theorem partialD_add_right (f : Function3) (i : Axis) (x r : Space3) :
    partialD (fun s => f (s + x)) i r = partialD f i (r + x) := by
  unfold partialD
  rw [fderiv_comp_add_right]

private theorem auxiliarySlot_shiftAuxFields (x : Space3) (a : Aux) (i : AuxiliarySlot) :
    auxiliarySlot (shiftAuxFields x a) i = fun r => auxiliarySlot a i (r + x) := by
  rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl

theorem auxiliaryJetAt_shift (x r : Space3) (a : Aux) :
    auxiliaryJetAt (shiftAuxFields x a) r = auxiliaryJetAt a (r + x) := by
  funext i
  rcases i with i | ⟨i,k⟩
  · exact congrFun (auxiliarySlot_shiftAuxFields x a i) r
  · change partialD (auxiliarySlot (shiftAuxFields x a) i) k r =
      partialD (auxiliarySlot a i) k (r + x)
    rw [auxiliarySlot_shiftAuxFields, partialD_add_right]

private theorem spatialMetric_shift (c : Constants) (y : Amp) (a : Aux) (x r : Space3) :
    spatialMetric c (DS.translate (-x) y) (shiftAuxFields x a) r =
      spatialMetric c y a (r + x) := by
  ext i j
  simp only [spatialMetric, Matrix.of_apply, shiftAuxFields, position_translate_neg]

private theorem spatialMomentum_shift (c : Constants) (y : Amp) (a : Aux) (x r : Space3) :
    spatialMomentum c (DS.translate (-x) y) (shiftAuxFields x a) r =
      spatialMomentum c y a (r + x) := by
  ext i j
  simp only [spatialMomentum, Matrix.of_apply, shiftAuxFields, velocity_translate_neg,
    partialD_add_right]

theorem baseDensityValues_shift (c : Constants) (y : Amp) (a : Aux) (x r : Space3) :
    baseDensityValues c (DS.translate (-x) y) (shiftAuxFields x a) r =
      baseDensityValues c y a (r + x) := by
  unfold baseDensityValues densityValues
  rw [Energy.metric_data, Energy.metric_data, spatialMetric_shift]
  rfl

theorem baseDensityRates_shift (c : Constants) (y : Amp) (a : Aux) (x r : Space3) :
    baseDensityRates c (DS.translate (-x) y) (shiftAuxFields x a) r =
      baseDensityRates c y a (r + x) := by
  let z := DS.translate (-x) y
  let b := shiftAuxFields x a
  have hm (i j : Axis) :
      (fun s => (Energy.data z).metric c (Energy.potentials b) s i j) =
        fun s => (Energy.data y).metric c (Energy.potentials a) (s + x) i j := by
    funext s
    rw [Energy.metric_data, Energy.metric_data, spatialMetric_shift]
  have hq : (Energy.data z).phi = fun s => (Energy.data y).phi (s + x) :=
    funext (position_translate_neg y sc x)
  have hgrad (k i j : Axis) :
      entryD ((Energy.data z).metric c (Energy.potentials b)) k i j r =
        entryD ((Energy.data y).metric c (Energy.potentials a)) k i j (r + x) := by
    unfold entryD
    rw [hm]
    exact partialD_add_right (fun s => (Energy.data y).metric c (Energy.potentials a) s i j) k x r
  have hp : (Energy.data z).momentum c (Energy.potentials b) r =
      (Energy.data y).momentum c (Energy.potentials a) (r + x) := by
    rw [Energy.momentum_data, Energy.momentum_data]
    exact spatialMomentum_shift c y a x r
  have hpi : (Energy.data z).pi r = (Energy.data y).pi (r + x) :=
    velocity_translate_neg y sc x r
  change baseDensityRates c z b r = _
  unfold baseDensityRates densityRates
  simp only [hgrad, hp, hpi, hq, partialD_add_right]
  simp only [Energy.multipliers, b, shiftAuxFields, partialD_add_right]

/-- The first auxiliary variation expressed directly through its local density and jets. -/
def weakVariation (c : Constants) (y : Amp) (a v : Aux) : ℝ :=
  ∫ r, fderiv ℝ (densityAtJet c (baseDensityValues c y a r) (baseDensityRates c y a r)) 0
    (auxiliaryJetAt v r)

theorem weakVariation_shift (c : Constants) (y : Amp) (a v : Aux) (x : Space3) :
    weakVariation c (DS.translate (-x) y) (shiftAuxFields x a) (shiftAuxFields x v) =
      weakVariation c y a v := by
  unfold weakVariation
  simp only [baseDensityValues_shift, baseDensityRates_shift, auxiliaryJetAt_shift]
  exact integral_add_right_eq_self (μ := volume)
    (fun r : Space3 => fderiv ℝ (densityAtJet c (baseDensityValues c y a r)
      (baseDensityRates c y a r)) 0 (auxiliaryJetAt v r)) x

theorem zeroSource_action_hasDerivAt_weakVariation {c : Constants} {y : Amp} {a v : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) :
    HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) (weakVariation c y a v) 0 :=
  zeroSource_action_firstVariation hr hy ha hf hv

theorem testAux_shiftTestAux (x : Space3) (b : TestAux) :
    testAux (shiftTestAux x b) = shiftAuxFields x (testAux b) := by
  exact Prod.ext (Prod.ext (funext (shiftTest_apply x b.1.1))
    (funext fun i => funext (shiftTest_apply x (b.1.2 i))))
    (Prod.ext (funext (shiftTest_apply x b.2.1))
      (funext fun i => funext (shiftTest_apply x (b.2.2 i))))

private theorem shiftTest_neg_cancel (x : Space3) (f : Test) :
    shiftTest (-x) (shiftTest x f) = f := by
  ext r
  simp [add_assoc]

@[simp] theorem shiftTestAux_neg_cancel (x : Space3) (b : TestAux) :
    shiftTestAux (-x) (shiftTestAux x b) = b := by
  exact Prod.ext (Prod.ext (shiftTest_neg_cancel x b.1.1)
    (funext fun i => shiftTest_neg_cancel x (b.1.2 i)))
    (Prod.ext (shiftTest_neg_cancel x b.2.1)
      (funext fun i => shiftTest_neg_cancel x (b.2.2 i)))

@[simp] theorem shiftTestAux_cancel_neg (x : Space3) (b : TestAux) :
    shiftTestAux x (shiftTestAux (-x) b) = b := by
  simpa only [neg_neg] using shiftTestAux_neg_cancel (-x) b

/-- Pointwise evaluation at zero of the analytic translated branch gives
the spatially smooth representative of every auxiliary slot. -/
theorem auxiliarySlot_contDiff_of_analytic_orbit {y : Amp} (hy : SmoothEnergy y)
    (w : Phase → Auxiliary 2)
    (ha : ∀ x : Space3, AnalyticAt ℝ w (coordinates 2 (DS.translate (-x) y)))
    (hw : ∀ x : Space3, w (coordinates 2 (DS.translate (-x) y)) =
      auxShift x (w (coordinates 2 y))) (i : AuxiliarySlot) (n : ℕ) :
    ContDiff ℝ n (auxiliarySlot (realizeAux (w (coordinates 2 y))) i) := by
  let F : Space3 → Phase := fun x => coordinates 2 (DS.translate (-x) y)
  have hF : ContDiff ℝ n F := contDiff_coordinates_translate_neg hy 2 n
  have hwF : ContDiff ℝ n (w ∘ F) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (ha x).contDiffAt.comp x hF.contDiffAt
  let eval : Auxiliary 2 →L[ℝ] ℝ := scalarValue 0 ∘L slot i
  have he (p : Auxiliary 2) : eval p = auxiliarySlot (realizeAux p) i 0 := by
    rw [auxiliarySlot_realizeAux]
    rfl
  have hEq : eval ∘ w ∘ F = auxiliarySlot (realizeAux (w (coordinates 2 y))) i := by
    ext x
    change eval (w (F x)) = _
    rw [he, hw x, auxiliarySlot_realizeAux_shift, zero_add]
  rw [← hEq]
  exact eval.contDiff.comp hwF

theorem auxFields_contDiff_of_analytic_orbit {y : Amp} (hy : SmoothEnergy y)
    (w : Phase → Auxiliary 2)
    (ha : ∀ x : Space3, AnalyticAt ℝ w (coordinates 2 (DS.translate (-x) y)))
    (hw : ∀ x : Space3, w (coordinates 2 (DS.translate (-x) y)) =
      auxShift x (w (coordinates 2 y))) :
    ∀ f ∈ auxFields (realizeAux (w (coordinates 2 y))), ∀ n : ℕ, ContDiff ℝ n f := by
  intro f hf n
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact auxiliarySlot_contDiff_of_analytic_orbit hy w ha hw (false, none) n
  · exact auxiliarySlot_contDiff_of_analytic_orbit hy w ha hw (true, none) n
  · exact auxiliarySlot_contDiff_of_analytic_orbit hy w ha hw (false, some i) n
  · exact auxiliarySlot_contDiff_of_analytic_orbit hy w ha hw (true, some i) n

end QG.Scalar.Geometry.Dirichlet
