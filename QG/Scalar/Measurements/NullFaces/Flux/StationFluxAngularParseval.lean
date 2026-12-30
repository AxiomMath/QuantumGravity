import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalParseval

/-! Bilinear angular Parseval in the installed scalar and tensor basis. -/

noncomputable section

open MeasureTheory Set Matrix QG.ScalarModel.Null
open QG.ScalarModel hiding scalarMode
open QG.Scalar.Barriers (modes)
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private scalarMode tensorMode scalarMode_continuous tensorMode_entry_continuous
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private focusingFieldLp focusingModeLp focusingFieldLp_inner focusingModeLp_orthonormal
  focusingModeLp_dense tensorMode_fiber from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval

set_option autoImplicit false

local instance stationFluxParsevalSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance stationFluxParsevalTensorComplete : CompleteSpace focusingTensorSubspace := by
  unfold focusingTensorSubspace
  infer_instance

/-- Read one scalar mode or one tangent tensor mode in the installed system. -/
def stationFluxAngularRead (s : Space3 → ℝ) (T : Space3 → Mat3) (j : ModeIndex) : ℝ :=
  if j.type = .scalar then readScalar modes j s else readTensor modes j T

/-- The mixed pairing of two scalar and screen fields has the original
solid-angle integral as its sum over the installed modes. -/
theorem stationFluxAngularRead_hasSum
    (u v : Space3 → ℝ) (U V : Space3 → Mat3)
    (hu : Continuous (fun n : Angle => u n.val))
    (hv : Continuous (fun n : Angle => v n.val))
    (hU : ∀ i j, Continuous (fun n : Angle => U n.val i j))
    (hV : ∀ i j, Continuous (fun n : Angle => V n.val i j))
    (hUf : ∀ n : Angle, FocusingTensorFiber n (U n.val))
    (hVf : ∀ n : Angle, FocusingTensorFiber n (V n.val)) :
    HasSum (fun j => stationFluxAngularRead u U j * stationFluxAngularRead v V j)
      (∫ n : Angle, u n.val * v n.val + dot3 (U n.val) (V n.val) ∂solid) := by
  let basis := HilbertBasis.mk (focusingModeLp_orthonormal modes)
    (focusingModeLp_dense modes focusingScalarModeLp_dense_modes focusingTensorModeLp_dense_modes).ge
  let z := focusingFieldLp ⟨_,hu⟩ (fun n => U n.val) hU hUf
  let w := focusingFieldLp ⟨_,hv⟩ (fun n => V n.val) hV hVf
  have hCoeff (s : Space3 → ℝ) (A : Space3 → Mat3)
      (hs : Continuous (fun n : Angle => s n.val))
      (hA : ∀ i j, Continuous (fun n : Angle => A n.val i j))
      (hAf : ∀ n : Angle, FocusingTensorFiber n (A n.val)) (j : ModeIndex) :
      ⟪focusingFieldLp ⟨_,hs⟩ (fun n => A n.val) hA hAf,basis j⟫_ℝ =
        stationFluxAngularRead s A j := by
    have hb : basis j = focusingModeLp modes j := congrFun (HilbertBasis.coe_mk _ _) j
    rw [hb]
    have hPair := focusingFieldLp_inner ⟨_,hs⟩
      ⟨scalarMode modes j, scalarMode_continuous modes j⟩ (fun n => A n.val)
      (tensorMode modes j) hA hAf (tensorMode_entry_continuous modes j) (tensorMode_fiber modes j)
    change ⟪_, focusingModeLp modes j⟫_ℝ = _ at hPair
    rw [hPair]
    by_cases hj : j.type = .scalar
    · simp [stationFluxAngularRead, hj, scalarMode, tensorMode, readScalar, dot3]
    · simp [stationFluxAngularRead, hj, scalarMode, tensorMode, readTensor]
  have hPair : ⟪z,w⟫_ℝ =
      ∫ n : Angle, u n.val * v n.val + dot3 (U n.val) (V n.val) ∂solid :=
    focusingFieldLp_inner _ _ _ _ hU hUf hV hVf
  have hTerm (j : ModeIndex) : ⟪z,basis j⟫_ℝ * ⟪basis j,w⟫_ℝ =
      stationFluxAngularRead u U j * stationFluxAngularRead v V j := by
    rw [real_inner_comm w (basis j)]
    exact congrArg₂ (· * ·) (hCoeff u U hu hU hUf j) (hCoeff v V hv hV hVf j)
  simpa only [hTerm, hPair] using basis.hasSum_inner_mul_inner z w

end QG.Scalar.Laboratory
