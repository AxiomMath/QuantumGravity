import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicRemovalJet

/-! The normalized Leibniz rule for products of centered cubic phase jets. -/

noncomputable section

open QG.ScalarModel QG.Oscillator
open scoped ContDiff LineDeriv

namespace QG.Scalar.Laboratory

open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private schwartzLower dir Q_apply from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private wickQuadSlice linearSlice wickQuadSlice_temperate coordinateCubicShiftedLower_apply
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicRemovalJet

variable {n : ℕ}

/-- The nonzero derivative orders of the cubic exponent, with the original
ordered removal indices. -/
inductive OneDateCubicJet (n : ℕ)
  | first (i : Fin n)
  | second (i j : Fin n)
  | third (i j k : Fin n)

/-- A removal differentiates one jet, terminating after the third slot. -/
def OneDateCubicJet.derivative (i : Fin n) : OneDateCubicJet n → List (OneDateCubicJet n)
  | .first j => [.second j i]
  | .second j k => [.third j k i]
  | .third _ _ _ => []

/-- The literal centered quadratic, linear and constant phase derivatives. -/
def OneDateCubicJet.symbol (B : CoordinateCubic n) (t : ℝ) : OneDateCubicJet n → Coord n → ℂ
  | .first i => fun x => (3 * Complex.I * (t : ℂ)) * wickQuadSlice B i x
  | .second i j => fun x => (6 * Complex.I * (t : ℂ)) * linearSlice B i j x
  | .third i j k => fun _ => (6 * Complex.I * (t : ℂ)) * (B i j k : ℂ)

private theorem linearSlice_temperate (B : CoordinateCubic n) (i j : Fin n) :
    (linearSlice B i j).HasTemperateGrowth := by
  have h (k : Fin n) : (fun x => ((stdRead n x k : ℝ) : ℂ)).HasTemperateGrowth :=
    ((Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp (stdRead n)))).hasTemperateGrowth
  unfold linearSlice
  push_cast
  apply Function.HasTemperateGrowth.sum
  intro k _
  exact (Function.HasTemperateGrowth.const (B i j k : ℂ)).mul (h k)

private theorem OneDateCubicJet.temperate (B : CoordinateCubic n) (t : ℝ)
    (J : OneDateCubicJet n) : (J.symbol B t).HasTemperateGrowth := by
  cases J with
  | first i =>
    exact (Function.HasTemperateGrowth.const _).mul (wickQuadSlice_temperate B i)
  | second i j =>
    exact (Function.HasTemperateGrowth.const _).mul (linearSlice_temperate B i j)
  | third i j k =>
    exact Function.HasTemperateGrowth.const _

private theorem OneDateCubicJet.normalized_derivative (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) (J : OneDateCubicJet n) (i : Fin n) (x : Coord n) :
    (Oscillator.scale 1 : ℂ) * fderiv ℝ (J.symbol B t) x (dir i) =
      ((J.derivative i).map (fun K => K.symbol B t x)).sum := by
  cases J with
  | first j =>
    have h := (coordinateCubicRemoval_jet B hB j i i x).1
    rw [((wickQuadSlice_temperate B j).1.differentiable (by simp) x).lineDeriv_eq_fderiv] at h
    simp only [OneDateCubicJet.symbol, OneDateCubicJet.derivative, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show (fun x => (3 * Complex.I * (t : ℂ)) * wickQuadSlice B j x) =
      (fun _ => (3 * Complex.I * (t : ℂ))) * wickQuadSlice B j by rfl,
      fderiv_mul (differentiableAt_const _) ((wickQuadSlice_temperate B j).1.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, fderiv_const_apply, zero_apply,
      mul_zero, add_zero, smul_eq_mul]
    rw [mul_left_comm, h]
    ring
  | second j k =>
    have h := (coordinateCubicRemoval_jet B hB j k i x).2.1
    rw [((linearSlice_temperate B j k).1.differentiable (by simp) x).lineDeriv_eq_fderiv] at h
    simp only [OneDateCubicJet.symbol, OneDateCubicJet.derivative, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show (fun x => (6 * Complex.I * (t : ℂ)) * linearSlice B j k x) =
      (fun _ => (6 * Complex.I * (t : ℂ))) * linearSlice B j k by rfl,
      fderiv_mul (differentiableAt_const _) ((linearSlice_temperate B j k).1.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, fderiv_const_apply, zero_apply,
      mul_zero, add_zero, smul_eq_mul]
    rw [mul_left_comm, h]
  | third j k l =>
    simp [OneDateCubicJet.symbol, OneDateCubicJet.derivative]

/-- All products obtained by differentiating one factor of the given product,
with multiplicities and order preserved. -/
def oneDateCubicJetProductDerivatives (i : Fin n) : List (OneDateCubicJet n) → List (List (OneDateCubicJet n))
  | [] => []
  | J :: rest => ((J.derivative i).map (fun K => K :: rest)) ++
      (oneDateCubicJetProductDerivatives i rest).map (fun Ks => J :: Ks)

private def jetProduct (B : CoordinateCubic n) (t : ℝ) :
    List (OneDateCubicJet n) → Coord n → ℂ
  | [] => fun _ => 1
  | J :: rest => J.symbol B t * jetProduct B t rest

private theorem jetProduct_temperate (B : CoordinateCubic n) (t : ℝ) (Js : List (OneDateCubicJet n)) :
    (jetProduct B t Js).HasTemperateGrowth := by
  induction Js with
  | nil => exact Function.HasTemperateGrowth.const _
  | cons J Js ih => exact (J.temperate B t).mul ih

private theorem jetProduct_normalized_derivative (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (t : ℝ) (i : Fin n) (Js : List (OneDateCubicJet n)) (x : Coord n) :
    (Oscillator.scale 1 : ℂ) * fderiv ℝ (jetProduct B t Js) x (dir i) =
      ((oneDateCubicJetProductDerivatives i Js).map (fun Ks => jetProduct B t Ks x)).sum := by
  induction Js with
  | nil => simp [jetProduct, oneDateCubicJetProductDerivatives]
  | cons J Js ih =>
    rw [jetProduct, fderiv_mul ((J.temperate B t).1.differentiable (by simp) x)
      ((jetProduct_temperate B t Js).1.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      oneDateCubicJetProductDerivatives, List.map_append, List.sum_append, List.map_map]
    change _ = ((J.derivative i).map (fun K => K.symbol B t x * jetProduct B t Js x)).sum +
      ((oneDateCubicJetProductDerivatives i Js).map (fun Ks =>
        J.symbol B t x * jetProduct B t Ks x)).sum
    rw [List.sum_map_mul_right, List.sum_map_mul_left, mul_add,
      mul_left_comm _ (J.symbol B t x), ih, mul_left_comm _ (jetProduct B t Js x),
      J.normalized_derivative B hB t i x]
    ring

/-- Multiplication by the product of jet slices preserves the Schwartz class. -/
def oneDateCubicJetMultiply (B : CoordinateCubic n) (t : ℝ) (Js : List (OneDateCubicJet n)) :
    SchwartzMap (Coord n) ℂ →L[ℂ] SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (jetProduct B t Js)

private theorem jetMultiply_apply (B : CoordinateCubic n) (t : ℝ) (Js : List (OneDateCubicJet n))
    (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    oneDateCubicJetMultiply B t Js f x = jetProduct B t Js x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (jetProduct_temperate B t Js) _ _

/-- One shifted removal either removes the original input, hits the phase
once more, or differentiates exactly one existing jet factor. -/
theorem oneDateCubicShiftedLower_jetProduct (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (t : ℝ) (i : Fin n) (Js : List (OneDateCubicJet n)) (f : SchwartzMap (Coord n) ℂ) :
    coordinateCubicShiftedLower B t i (oneDateCubicJetMultiply B t Js f) =
      oneDateCubicJetMultiply B t Js (coordinateLowerSchwartz i f) +
      oneDateCubicJetMultiply B t (.first i :: Js) f +
      ((oneDateCubicJetProductDerivatives i Js).map (fun Ks => oneDateCubicJetMultiply B t Ks f)).sum := by
  ext x
  rw [coordinateCubicShiftedLower_apply]
  have hProd : ⇑(oneDateCubicJetMultiply B t Js f) = jetProduct B t Js * ⇑f :=
    funext (jetMultiply_apply B t Js f)
  simp only [add_apply, jetMultiply_apply, coordinateLowerSchwartz,
    smul_apply, smul_eq_mul, schwartzLower, Q_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hProd]
  rw [fderiv_mul ((jetProduct_temperate B t Js).1.differentiable (by simp) x) (f.differentiable x)]
  simp only [add_apply, smul_apply, Pi.mul_apply,
    smul_eq_mul, jetProduct, OneDateCubicJet.symbol, mul_add]
  have hDer := jetProduct_normalized_derivative B hB t i Js x
  have hSum (Ts : List (List (OneDateCubicJet n))) :
      ((Ts.map (fun Ks => oneDateCubicJetMultiply B t Ks f)).sum : SchwartzMap (Coord n) ℂ) x =
        ((Ts.map (fun Ks => jetProduct B t Ks x)).sum) * f x := by
    induction Ts with
    | nil => simp
    | cons K Ks ih => simp only [List.map_cons, List.sum_cons, add_apply, jetMultiply_apply, ih, add_mul]
  rw [hSum, ← hDer]
  ring

end QG.Scalar.Laboratory
