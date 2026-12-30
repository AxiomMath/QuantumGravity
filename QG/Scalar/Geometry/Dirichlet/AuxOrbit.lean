import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Geometry.Constraints.Translations

/-! Spatial translations of the Dirichlet completions and their physical fields. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel QG.Approximation

set_option synthInstance.maxSize 2048

/-- Translation by addition to the argument on the Lebesgue L² space. -/
def realL2Shift (x : Space3) : RealL2 →ₗᵢ[ℝ] RealL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (· + x) (measurePreserving_add_right volume x)

theorem realL2Shift_ae (x : Space3) (v : RealL2) :
    ⇑(realL2Shift x v) =ᵐ[volume] fun r => v (r + x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume x)

private def realL2ShiftEquiv (x : Space3) : RealL2 ≃ₗᵢ[ℝ] RealL2 :=
  LinearIsometryEquiv.ofSurjective (realL2Shift x) fun v => by
    refine ⟨realL2Shift (-x) v, ?_⟩
    change Lp.compMeasurePreserving _ (measurePreserving_add_right volume x)
      (Lp.compMeasurePreserving _ (measurePreserving_add_right volume (-x)) v) = v
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (· + -x) ∘ (· + x) = (id : Space3 → Space3) :=
      funext fun r => by simp [add_assoc]
    simp only [he, Lp.compMeasurePreserving_id_apply]

private def tensorShift (x : Space3) : TensorL2 ≃ₗᵢ[ℝ] TensorL2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => realL2ShiftEquiv x

private def jetsShift (s : ℕ) (x : Space3) : Jets s ≃ₗᵢ[ℝ] Jets s :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => tensorShift x

private def rateJetsShift (x : Space3) : RateJets ≃ₗᵢ[ℝ] RateJets :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => realL2ShiftEquiv x

private theorem scalarL2_shiftTest (x : Space3) (f : Test) :
    scalarL2 (shiftTest x f) = realL2Shift x (scalarL2 f) := by
  have hf : ⇑(scalarL2 f) =ᵐ[volume] ⇑f := f.coeFn_toLp 2 volume
  have hfx := hf.comp_tendsto
    (measurePreserving_add_right volume x).quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [(shiftTest x f).coeFn_toLp 2 volume, realL2Shift_ae x (scalarL2 f), hfx]
    with r hl hr hs
  change scalarL2 (shiftTest x f) r = _ at hl
  rw [hl, hr, shiftTest_apply]
  exact hs.symm

-- The argument follows the Schwartz derivative calculation in QG.Geometry.Constraints.Translations.
private theorem testD_shift (i : Axis) (x : Space3) (f : Test) :
    testD i (shiftTest x f) = shiftTest x (testD i f) := by
  ext r
  change LineDeriv.lineDerivOp (axis i) (shiftTest x f) r = shiftTest x (testD i f) r
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, shiftTest_apply]
  have he : ⇑(shiftTest x f) = fun z => f (z + x) := funext (shiftTest_apply x f)
  rw [he, fderiv_comp_add_right]
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (axis i) f (r + x)).symm

private theorem testDerivatives_shift (a : List Axis) (x : Space3) (f : Test) :
    testDerivatives a (shiftTest x f) = shiftTest x (testDerivatives a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change testD i (testDerivatives a (shiftTest x f)) =
      shiftTest x (testD i (testDerivatives a f))
    rw [ih, testD_shift]

private theorem scalarGradient_shift (x : Space3) (f : Test) :
    scalarGradient (shiftTest x f) = tensorShift x (scalarGradient f) := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  change scalarL2 ((if j = 0 then testD i else 0) (shiftTest x f)) =
    realL2Shift x (scalarL2 ((if j = 0 then testD i else 0) f))
  by_cases hj : j = 0
  · simp only [hj, ite_true, testD_shift, scalarL2_shiftTest]
  · simp [hj]

private theorem longGradient_shift (x : Space3) (Y : Axis → Test) :
    longGradient (fun j => shiftTest x (Y j)) = tensorShift x (longGradient Y) := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  change longGradient (fun j => shiftTest x (Y j)) (i,j) =
    realL2Shift x (longGradient Y (i,j))
  simp only [longGradient, ContinuousLinearMap.comp_apply, longitudinalL2_apply,
    vectorGradient_apply, testD_shift, scalarL2_shiftTest, map_add, map_sub, map_smul, map_sum]

private theorem scalarJets_shift (s : ℕ) (x : Space3) (f : Test) :
    scalarJets s (shiftTest x f) = jetsShift s x (scalarJets s f) := by
  apply PiLp.ext
  intro a
  change scalarGradient (testDerivatives (List.ofFn a.2) (shiftTest x f)) =
    tensorShift x (scalarGradient (testDerivatives (List.ofFn a.2) f))
  rw [testDerivatives_shift, scalarGradient_shift]

private theorem vectorJets_shift (s : ℕ) (x : Space3) (Y : Axis → Test) :
    vectorJets s (fun j => shiftTest x (Y j)) = jetsShift s x (vectorJets s Y) := by
  apply PiLp.ext
  intro a
  change longGradient (fun j => testDerivatives (List.ofFn a.2) (shiftTest x (Y j))) =
    tensorShift x (longGradient (fun j => testDerivatives (List.ofFn a.2) (Y j)))
  simp only [testDerivatives_shift, longGradient_shift]

private theorem rateJets_shift (x : Space3) (f : Test) :
    rateJets (shiftTest x f) = rateJetsShift x (rateJets f) := by
  apply PiLp.ext
  intro a
  change scalarL2 (testDerivatives (List.ofFn a.2) (shiftTest x f)) =
    realL2Shift x (scalarL2 (testDerivatives (List.ofFn a.2) f))
  rw [testDerivatives_shift, scalarL2_shiftTest]

private def restrictShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E) (h : ∀ z : S, T z.val ∈ S) : S →ₗᵢ[ℝ] S where
  toLinearMap := (T.toLinearEquiv.toLinearMap.comp S.subtype).codRestrict S h
  norm_map' z := T.norm_map z.val

/-- Translation of all ordered scalar gradient jets. -/
def scalarShift (x : Space3) : ScalarCompletion 2 →ₗᵢ[ℝ] ScalarCompletion 2 :=
  restrictShift (scalarSpace 2) (jetsShift 2 x) fun u => by
    refine (dense_scalar 2).induction_on u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        ((jetsShift 2 x).continuous.comp continuous_subtype_val)
    · intro f
      change jetsShift 2 x (scalarJets 2 f) ∈ scalarSpace 2
      rw [← scalarJets_shift]
      exact (includeScalar 2 (shiftTest x f)).property

/-- Translation of all ordered longitudinal jets. -/
def vectorShift (x : Space3) : VectorField 2 →ₗᵢ[ℝ] VectorField 2 :=
  restrictShift (vectorSpace 2) (jetsShift 2 x) fun u => by
    refine (dense_vector 2).induction_on u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        ((jetsShift 2 x).continuous.comp continuous_subtype_val)
    · intro Y
      change jetsShift 2 x (vectorJets 2 Y) ∈ vectorSpace 2
      rw [← vectorJets_shift]
      exact (includeVector 2 (fun j => shiftTest x (Y j))).property

/-- Translation of all ordered rate jets. -/
def rateShift (x : Space3) : Rate →ₗᵢ[ℝ] Rate :=
  restrictShift rateSpace (rateJetsShift x) fun u => by
    refine dense_rate.induction_on u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        ((rateJetsShift x).continuous.comp continuous_subtype_val)
    · intro f
      change rateJetsShift x (rateJets f) ∈ rateSpace
      rw [← rateJets_shift]
      exact (includeRate (shiftTest x f)).property

@[simp] theorem scalarShift_test (x : Space3) (f : Test) :
    scalarShift x (includeScalar 2 f) = includeScalar 2 (shiftTest x f) :=
  Subtype.ext (scalarJets_shift 2 x f).symm

@[simp] theorem vectorShift_test (x : Space3) (Y : Axis → Test) :
    vectorShift x (includeVector 2 Y) = includeVector 2 (fun i => shiftTest x (Y i)) :=
  Subtype.ext (vectorJets_shift 2 x Y).symm

@[simp] theorem rateShift_test (x : Space3) (f : Test) :
    rateShift x (includeRate f) = includeRate (shiftTest x f) :=
  Subtype.ext (rateJets_shift x f).symm

theorem scalarShift_coordinate (x : Space3) (u : ScalarCompletion 2) (a : Orders 2) (ij : Axis × Axis) :
    (scalarShift x u).val a ij = realL2Shift x (u.val a ij) := rfl

theorem vectorShift_coordinate (x : Space3) (u : VectorField 2) (a : Orders 2) (ij : Axis × Axis) :
    (vectorShift x u).val a ij = realL2Shift x (u.val a ij) := rfl

theorem rateShift_coordinate (x : Space3) (u : Rate) (a : Orders 2) :
    (rateShift x u).val a = realL2Shift x (u.val a) := rfl

theorem scalarDerivativeL2_shift (x : Space3) (u : ScalarCompletion 2) (a : List Axis)
    (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
    scalarDerivativeL2 a h₀ h₃ (scalarShift x u) =
      realL2Shift x (scalarDerivativeL2 a h₀ h₃ u) := rfl

theorem rateDerivativeL2_shift (x : Space3) (u : Rate) (a : List Axis)
    (h₂ : a.length ≤ 2) :
    rateDerivativeL2 a h₂ (rateShift x u) = realL2Shift x (rateDerivativeL2 a h₂ u) := rfl

theorem scalarValue_shift (x r : Space3) (u : ScalarCompletion 2) :
    scalarValue r (scalarShift x u) = scalarValue (r + x) u := by
  refine (dense_scalar 2).induction_on u
    (isClosed_eq ((scalarValue r).continuous.comp (scalarShift x).continuous)
      (scalarValue (r + x)).continuous) ?_
  intro f
  rw [scalarShift_test, scalarValue_test, scalarValue_test, shiftTest_apply]

theorem rateValue_shift (x : Space3) (u : Rate) :
    rateValue (rateShift x u) = realL2Shift x (rateValue u) :=
  rateDerivativeL2_shift x u [] (by simp)

theorem rateValue_shift_ae (x : Space3) (u : Rate) :
    ⇑(rateValue (rateShift x u)) =ᵐ[volume] fun r => rateValue u (r + x) := by
  rw [rateValue_shift]
  exact realL2Shift_ae x (rateValue u)

theorem gradientRate_shift (x : Space3) (i : Axis) (u : ScalarCompletion 2) :
    gradientRate i (scalarShift x u) = rateShift x (gradientRate i u) := by
  refine (dense_scalar 2).induction_on u
    (isClosed_eq ((gradientRate i).continuous.comp (scalarShift x).continuous)
      ((rateShift x).continuous.comp (gradientRate i).continuous)) ?_
  intro f
  rw [scalarShift_test, gradientRate_test, gradientRate_test, rateShift_test, testD_shift]

theorem vectorComponent_shift (x : Space3) (i : Axis) (u : VectorField 2) :
    vectorComponent i (vectorShift x u) = scalarShift x (vectorComponent i u) := by
  refine (dense_vector 2).induction_on u
    (isClosed_eq ((vectorComponent i).continuous.comp (vectorShift x).continuous)
      ((scalarShift x).continuous.comp (vectorComponent i).continuous)) ?_
  intro Y
  rw [vectorShift_test, vectorComponent_test, vectorComponent_test, scalarShift_test]

private def potentialShift (x : Space3) : Potential 2 →ₗᵢ[ℝ] Potential 2 where
  toLinearMap := (scalarShift x).toLinearMap.prodMap (vectorShift x).toLinearMap
  norm_map' u := by
    change max ‖scalarShift x u.1‖ ‖vectorShift x u.2‖ = max ‖u.1‖ ‖u.2‖
    rw [(scalarShift x).norm_map, (vectorShift x).norm_map]

/-- Componentwise translation of the conformal, longitudinal and multiplier fields. -/
def auxShift (x : Space3) : Auxiliary 2 →ₗᵢ[ℝ] Auxiliary 2 where
  toLinearMap := (potentialShift x).toLinearMap.prodMap (potentialShift x).toLinearMap
  norm_map' u := by
    change max ‖potentialShift x u.1‖ ‖potentialShift x u.2‖ = max ‖u.1‖ ‖u.2‖
    rw [(potentialShift x).norm_map, (potentialShift x).norm_map]

/-- Translation on the product of scalar and longitudinal Schwartz tests. -/
def shiftTestAux (x : Space3) (p : TestAux) : TestAux :=
  ((shiftTest x p.1.1, fun i => shiftTest x (p.1.2 i)),
    shiftTest x p.2.1, fun i => shiftTest x (p.2.2 i))

theorem auxShift_test (x : Space3) (p : TestAux) :
    auxShift x (includeAux 2 p) = includeAux 2 (shiftTestAux x p) :=
  Prod.ext (Prod.ext (scalarShift_test x p.1.1) (vectorShift_test x p.1.2))
    (Prod.ext (scalarShift_test x p.2.1) (vectorShift_test x p.2.2))

theorem slot_shift (x : Space3) (i : AuxiliarySlot) (p : Auxiliary 2) :
    slot i (auxShift x p) = scalarShift x (slot i p) := by
  rcases i with ⟨(_ | _), (_ | i)⟩
  · rfl
  · exact vectorComponent_shift x i p.1.2
  · rfl
  · exact vectorComponent_shift x i p.2.2

theorem strongCoordinates_shift (x : Space3) (p : Auxiliary 2) (a : QG.Canonical.SmallBranch.AuxCoordinate) :
    strongCoordinates (auxShift x p) a = realL2Shift x (strongCoordinates p a) := by
  simp only [strongCoordinates, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    slot_shift, scalarDerivativeL2_shift]

/-- Translation of the function representatives of the auxiliary fields. -/
def shiftAuxFields (x : Space3) (a : Aux) : Aux :=
  ((fun r => a.1.1 (r + x), fun i r => a.1.2 i (r + x)),
    (fun r => a.2.1 (r + x)), fun i r => a.2.2 i (r + x))

theorem auxiliarySlot_realizeAux_shift (x r : Space3) (p : Auxiliary 2) (i : AuxiliarySlot) :
    auxiliarySlot (realizeAux (auxShift x p)) i r = auxiliarySlot (realizeAux p) i (r + x) := by
  simp only [auxiliarySlot_realizeAux]
  change scalarValue r (slot i (auxShift x p)) = scalarValue (r + x) (slot i p)
  rw [slot_shift, scalarValue_shift]

theorem realizeAux_shift (x : Space3) (p : Auxiliary 2) :
    realizeAux (auxShift x p) = shiftAuxFields x (realizeAux p) := by
  apply Prod.ext
  · apply Prod.ext
    · exact funext fun r => auxiliarySlot_realizeAux_shift x r p (false, none)
    · exact funext fun i => funext fun r => auxiliarySlot_realizeAux_shift x r p (false, some i)
  · apply Prod.ext
    · exact funext fun r => auxiliarySlot_realizeAux_shift x r p (true, none)
    · exact funext fun i => funext fun r => auxiliarySlot_realizeAux_shift x r p (true, some i)

end QG.Scalar.Geometry.Dirichlet
