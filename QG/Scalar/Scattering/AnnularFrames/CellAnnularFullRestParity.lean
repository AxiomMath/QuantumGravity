import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionRotation
import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
import QG.Scalar.Scattering.Reserves.PhysicalAxialAction

/-! The two physical scalar parities of the full unit-rest coefficient space. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight)
open RowSign (weight)

open private parityScalar from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
open private rowSign_weight_mul_self rowSign_weight_norm sign_spinWeight
  from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private weight_conj from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
open private lpTwoIsometryEquiv from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
open private restRotationMap_one from QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestRotation

set_option backward.isDefEq.respectTransparency false

private def scalarSignSpin (n : ℕ) : FixedTotalSpin n ≃ₗᵢ[ℂ] FixedTotalSpin n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    { toFun := fun z => weight i * z
      invFun := fun z => weight i * z
      left_inv z := by
        change weight i * (weight i * z) = z
        rw [← mul_assoc, rowSign_weight_mul_self, one_mul]
      right_inv z := by
        change weight i * (weight i * z) = z
        rw [← mul_assoc, rowSign_weight_mul_self, one_mul]
      map_add' := mul_add (weight i)
      map_smul' a z := by change weight i * (a * z) = a * (weight i * z); rw [mul_left_comm]
      norm_map' z := by
        change ‖weight i * z‖ = ‖z‖
        rw [norm_mul, rowSign_weight_norm, one_mul] }

private theorem scalarSignSpin_apply (n : ℕ) (v : FixedTotalSpin n) :
    (scalarSignSpin n v).ofLp = fun i => weight i * v.ofLp i := rfl

private theorem scalarSignSpin_involutive (n : ℕ) : Involutive (scalarSignSpin n) := by
  intro v
  apply WithLp.ofLp_injective 2
  funext i
  simp only [scalarSignSpin_apply, ← mul_assoc, rowSign_weight_mul_self, one_mul]

private theorem weight_update_tensor {m : ℕ} (l : Fin m) (i : Spins m) (a b : Axis) :
    weight (Function.update i l (tt a b)) = weight (Function.update i l (tt 0 0)) := by
  classical
  unfold weight
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k = l
  · subst k
    simp [tt, sc]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

private theorem scalarSignSpin_screen {n : ℕ} {q : Shell (2+n)} {v : FixedTotalSpin n}
    (hv : SpinScreened q v.ofLp) : SpinScreened q (scalarSignSpin n v).ofLp := by
  intro l i
  have h := screen_smul (weight (Function.update i l (tt 0 0))) (hv l i)
  simpa only [Screen, scalarSignSpin_apply, Pi.smul_apply, smul_eq_mul, weight_update_tensor] using h

private def occupationScalarSignMap (n : ℕ) : UnitRestOccupation n →ₗᵢ[ℂ] UnitRestOccupation n := by
  let L := annularMapLp (occupationRestMeasure n) (scalarSignSpin n).toLinearIsometry
  have hv (v : UnitRestOccupation n) : L v.val ∈ fixedTotalOccupation n (1,0) unitOccupationTotal_future := by
    have h : ⇑(L v.val) =ᵐ[occupationRestMeasure n] fun q => scalarSignSpin n (v.val q) :=
      ae_annularMapLp (occupationRestMeasure n) (scalarSignSpin n).toLinearIsometry v.val
    constructor
    · filter_upwards [h, v.prop.1] with q hq hs
      rw [hq]
      exact scalarSignSpin_screen hs
    · intro σ
      have hp := occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ
      filter_upwards [h, hp.quasiMeasurePreserving.ae h, v.prop.2 σ] with q hq hp hσ i
      rw [hq, hp]
      have hw : weight (i ∘ σ) = weight i :=
        Equiv.prod_comp σ (fun k => if i k = sc then (-1 : ℂ) else 1)
      simp only [scalarSignSpin_apply, hw, hσ i]
  exact
    { toFun := fun v => ⟨L v.val, hv v⟩
      map_add' := fun v w => Subtype.ext (L.map_add v.val w.val)
      map_smul' := fun a v => Subtype.ext (L.map_smul a v.val)
      norm_map' := fun v => L.norm_map v.val }

private theorem ae_occupationScalarSignMap (n : ℕ) (v : UnitRestOccupation n) :
    ⇑(occupationScalarSignMap n v).val =ᵐ[occupationRestMeasure n] fun q => scalarSignSpin n (v.val q) :=
  ae_annularMapLp (occupationRestMeasure n) (scalarSignSpin n).toLinearIsometry v.val

private theorem occupationScalarSignMap_involutive (n : ℕ) : Involutive (occupationScalarSignMap n) := by
  intro v
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_occupationScalarSignMap n (occupationScalarSignMap n v),
    ae_occupationScalarSignMap n v] with q hq hv
  rw [hq, hv, scalarSignSpin_involutive]

/-- The product of the individual scalar-leg signs on a screened rest occupation. -/
def occupationScalarSign (n : ℕ) : UnitRestOccupation n ≃ₗᵢ[ℂ] UnitRestOccupation n :=
  LinearIsometryEquiv.ofSurjective (occupationScalarSignMap n) (occupationScalarSignMap_involutive n).surjective

theorem ae_occupationScalarSign (n : ℕ) (v : UnitRestOccupation n) :
    ∀ᵐ q ∂occupationRestMeasure n, ∀ i,
      ((occupationScalarSign n v).val q).ofLp i = weight i * (v.val q).ofLp i :=
  (ae_occupationScalarSignMap n v).mono fun q hq i => by
    rw [show (occupationScalarSign n v).val q = _ from hq, scalarSignSpin_apply]

private theorem scalarSignSpin_spinMix (n : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : FixedTotalSpin n) :
    scalarSignSpin n (WithLp.toLp 2 (spinMix R v.ofLp)) =
      WithLp.toLp 2 (spinMix R (scalarSignSpin n v).ofLp) := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [scalarSignSpin_apply, spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, sign_spinWeight, mul_assoc]

private theorem occupationScalarSign_rotate (n : ℕ) (g : VacancySO3) (v : UnitRestOccupation n) :
    occupationScalarSign n (restOccupationRotation n g v) =
      restOccupationRotation n g (occupationScalarSign n v) := by
  let R := (tripleMatrixRotation g).val
  let S := (tripleMatrixRotation g⁻¹).val
  have h := occupationRestMeasure_orthogonal S n
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_occupationScalarSignMap n (restOccupationRotation n g v),
    ae_restOccupationRotation n g v, ae_restOccupationRotation n g (occupationScalarSign n v),
    h.quasiMeasurePreserving.ae (ae_occupationScalarSignMap n v)] with q ha hb hc hd
  change (occupationScalarSign n (restOccupationRotation n g v)).val q = _ at ha
  change (occupationScalarSign n v).val (S ∘ q) = _ at hd
  rw [ha, hb, hc, hd]
  exact scalarSignSpin_spinMix n R _

private theorem occupationScalarSign_mate (n : ℕ) (v : UnitRestOccupation n) :
    occupationScalarSign n (restOccupationMate n v) =
      restOccupationMate n (occupationScalarSign n v) := by
  have h := occupationRestMeasure_orthogonal (LinearIsometryEquiv.neg ℝ (E := Space3)) n
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_occupationScalarSign n (restOccupationMate n v),
    ae_restOccupationMate n v, ae_restOccupationMate n (occupationScalarSign n v),
    h.quasiMeasurePreserving.ae (ae_occupationScalarSign n v)] with q ha hb hc hd
  apply WithLp.ofLp_injective 2
  funext i
  rw [ha i, hb, hc]
  change weight i * conj ((v.val (-q)).ofLp i) = conj (((occupationScalarSign n v).val (-q)).ofLp i)
  have he : ((occupationScalarSign n v).val (-q)).ofLp i = weight i * (v.val (-q)).ofLp i := hd i
  rw [he, map_mul, weight_conj]

/-- The scalar sign on the full physical rest sum, independent of particle-number parity. -/
def fullRestSign : UnitRestCoefficient ≃ₗᵢ[ℂ] UnitRestCoefficient :=
  lpTwoIsometryEquiv occupationScalarSign

theorem fullRestSign_apply (v : UnitRestCoefficient) (n : ℕ) :
    fullRestSign v n = occupationScalarSign n (v n) := rfl

theorem fullRestSign_involutive : Involutive fullRestSign :=
  fun u => lp.ext (funext fun n => occupationScalarSignMap_involutive n (u n))

/-- The original scalar-sign eigenspace in the entire rest coefficient sum. -/
def fullRestParity (odd : Bool) : Submodule ℂ UnitRestCoefficient :=
  LinearMap.ker (fullRestSign.toLinearEquiv.toLinearMap - parityScalar odd • LinearMap.id)

theorem mem_fullRestParity (odd : Bool) (v : UnitRestCoefficient) :
    v ∈ fullRestParity odd ↔ fullRestSign v = parityScalar odd • v := by
  change fullRestSign v - parityScalar odd • v = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_fullRestParity (odd : Bool) : IsClosed (fullRestParity odd : Set UnitRestCoefficient) := by
  rw [show (fullRestParity odd : Set UnitRestCoefficient) =
    {v | fullRestSign v = parityScalar odd • v} from Set.ext (mem_fullRestParity odd)]
  have h : Continuous (fun v : UnitRestCoefficient => parityScalar odd • v) :=
    continuous_id.const_smul (parityScalar odd)
  exact isClosed_eq fullRestSign.continuous h

instance fullRestParityComplete (odd : Bool) : CompleteSpace (fullRestParity odd) :=
  (isClosed_fullRestParity odd).completeSpace_coe

instance fullRestParitySecondCountable (odd : Bool) : SecondCountableTopology (fullRestParity odd) := by
  let : TopologicalSpace.SeparableSpace UnitRestCoefficient :=
    separable_fixedTotalOccupationSum (1,0) unitOccupationTotal_future
  infer_instance

instance fullRestParityMeasurable (odd : Bool) : MeasurableSpace (fullRestParity odd) := borel _
instance fullRestParityBorel (odd : Bool) : BorelSpace (fullRestParity odd) := ⟨rfl⟩

private theorem fullRestRotation_parity (odd : Bool) (g : VacancySO3) {v : UnitRestCoefficient}
    (hv : v ∈ fullRestParity odd) : fullRestRotation g v ∈ fullRestParity odd := by
  rw [mem_fullRestParity] at hv ⊢
  have h : fullRestSign (fullRestRotation g v) = fullRestRotation g (fullRestSign v) :=
    lp.ext (funext fun n => occupationScalarSign_rotate n g (v n))
  rw [h, hv, map_smul]

private theorem fullRestMate_parity (odd : Bool) {v : UnitRestCoefficient} (hv : v ∈ fullRestParity odd) :
    fullRestMate v ∈ fullRestParity odd := by
  rw [mem_fullRestParity] at hv ⊢
  have h : fullRestSign (fullRestMate v) = fullRestMate (fullRestSign v) :=
    lp.ext (funext fun n => occupationScalarSign_mate n (v n))
  rw [h, hv, map_smulₛₗ]
  congr 1
  cases odd <;> simp [parityScalar]

private def fullRestParityRotationMap (odd : Bool) (g : VacancySO3) :
    fullRestParity odd →ₗᵢ[ℂ] fullRestParity odd where
  toFun v := ⟨fullRestRotation g v.val, fullRestRotation_parity odd g v.prop⟩
  map_add' v w := Subtype.ext ((fullRestRotation g).map_add v.val w.val)
  map_smul' a v := Subtype.ext ((fullRestRotation g).map_smul a v.val)
  norm_map' v := (fullRestRotation g).norm_map v.val

/-- Restriction of the proper rotation to one full scalar parity. -/
def fullRestParityRotation (odd : Bool) (g : VacancySO3) : fullRestParity odd ≃ₗᵢ[ℂ] fullRestParity odd := by
  apply LinearIsometryEquiv.ofSurjective (fullRestParityRotationMap odd g)
  intro v
  have h : (fullRestRotation g).symm v.val = fullRestRotation g⁻¹ v.val := by
    apply lp.ext
    funext n
    let w : UnitRestOccupation n := v.val n
    apply (restOccupationRotation n g).injective
    change restOccupationRotation n g ((restOccupationRotation n g).symm w) =
      restOccupationRotation n g (restOccupationRotation n g⁻¹ w)
    calc
      _ = w := (restOccupationRotation n g).apply_symm_apply w
      _ = restOccupationRotation n 1 w := (restRotationMap_one n w).symm
      _ = restOccupationRotation n (g * g⁻¹) w := by rw [mul_inv_cancel]
      _ = _ := restOccupationRotation_mul n g g⁻¹ w
  refine ⟨⟨(fullRestRotation g).symm v.val, ?_⟩, ?_⟩
  · rw [h]
    exact fullRestRotation_parity odd g⁻¹ v.prop
  · exact Subtype.ext ((fullRestRotation g).apply_symm_apply v.val)

private def fullRestParityMateMap (odd : Bool) : fullRestParity odd →ₛₗᵢ[starRingEnd ℂ] fullRestParity odd where
  toFun v := ⟨fullRestMate v.val, fullRestMate_parity odd v.prop⟩
  map_add' v w := Subtype.ext (fullRestMate.map_add v.val w.val)
  map_smul' a v := Subtype.ext (fullRestMate.map_smulₛₗ a v.val)
  norm_map' v := fullRestMate.norm_map v.val

/-- Conjugated momentum reversal within one full scalar parity. -/
def fullRestParityMate (odd : Bool) : fullRestParity odd ≃ₗᵢ⋆[ℂ] fullRestParity odd :=
  LinearIsometryEquiv.ofSurjective (fullRestParityMateMap odd)
    (Function.Involutive.surjective (f := fullRestParityMateMap odd)
      (fun v => Subtype.ext (fullRestMate_involutive v.val)))

theorem fullRestParityRotation_apply (odd : Bool) (g : VacancySO3) (v : fullRestParity odd) :
    (fullRestParityRotation odd g v).val = fullRestRotation g v.val := rfl

theorem fullRestParityMate_apply (odd : Bool) (v : fullRestParity odd) :
    (fullRestParityMate odd v).val = fullRestMate v.val := rfl

theorem measurable_fullRestParityRotation (odd : Bool) (v : fullRestParity odd) :
    Measurable (fun g : VacancySO3 => fullRestParityRotation odd g v) := by
  let : MeasurableSpace UnitRestCoefficient := borel _
  let : BorelSpace UnitRestCoefficient := ⟨rfl⟩
  have e : Topology.IsClosedEmbedding (Subtype.val : fullRestParity odd → UnitRestCoefficient) :=
    Topology.IsClosedEmbedding.subtypeVal (isClosed_fullRestParity odd)
  exact e.measurableEmbedding.measurable_comp_iff.mp (measurable_fullRestRotation v.val)

theorem fullRestParityRotation_mul (odd : Bool) (g h : VacancySO3) (v : fullRestParity odd) :
    fullRestParityRotation odd (g*h) v =
      fullRestParityRotation odd g (fullRestParityRotation odd h v) :=
  Subtype.ext (fullRestRotation_mul g h v.val)

theorem fullRestParityMate_involutive (odd : Bool) : Involutive (fullRestParityMate odd) :=
  fun v => Subtype.ext (fullRestMate_involutive v.val)

theorem fullRestParityMate_commutes (odd : Bool) (g : VacancySO3) :
    Function.Commute (fullRestParityMate odd) (fullRestParityRotation odd g) :=
  fun v => Subtype.ext (fullRestMate_commutes g v.val)

end QG.Scalar.Scattering.AnnularFrame
