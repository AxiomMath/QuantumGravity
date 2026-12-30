import QG.Canonical.Scattering
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section
open Filter
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev tensorConj : CTensor →+* CTensor := (starRingEnd ℂ).mapMatrix

def modeConj (v : Mode) : Mode := (tensorConj v.1, conj v.2)

def modeConjCLE : Mode ≃L[ℝ] Mode :=
  (ContinuousLinearEquiv.piCongrRight fun _ : Index =>
    ContinuousLinearEquiv.piCongrRight fun _ : Index => Complex.conjCLE).prodCongr Complex.conjCLE

@[simp] theorem modeConjCLE_apply (v : Mode) : modeConjCLE v = modeConj v := rfl

private theorem tensorConj_apply (M : CTensor) (i j : Index) :
    tensorConj M i j = conj (M i j) := rfl

private theorem tensorConj_smul (z : ℂ) (M : CTensor) :
    tensorConj (z • M) = conj z • tensorConj M := by
  ext i j
  simp only [tensorConj_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem tensorConj_real_smul (r : ℝ) (M : CTensor) :
    tensorConj (r • M) = r • tensorConj M := by
  ext i j
  simp only [tensorConj_apply, Matrix.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]

private theorem tensorConj_det (M : CTensor) :
    (tensorConj M).det = conj M.det := ((starRingEnd ℂ).map_det M).symm

private theorem tensorConj_inv (M : CTensor) :
    tensorConj M⁻¹ = (tensorConj M)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, tensorConj_smul, tensorConj_det, map_inv₀]
  rw [(starRingEnd ℂ).map_adjugate]

theorem modeConj_smul (z : ℂ) (v : Mode) :
    modeConj (z • v) = conj z • modeConj v :=
  Prod.ext (tensorConj_smul z v.1) ((starRingEnd ℂ).map_mul z v.2)

theorem modeConj_real_smul (r : ℝ) (v : Mode) :
    modeConj (r • v) = r • modeConj v := by
  simpa only [modeConjCLE_apply] using modeConjCLE.map_smul r v

theorem eta_conj : eta.map (starRingEnd ℂ) = eta := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [eta, hi]
  · simp [eta, hij]

private theorem complexD_conj (f : Four → ℂ) (i : Index) :
    complexD (fun X => conj (f X)) i = fun X => conj (complexD f i X) := by
  funext X
  change fderiv ℝ (Complex.conjCLE ∘ f) X (unit4 i) = _
  rw [Complex.conjCLE.comp_fderiv]
  rfl

private theorem tensorMetric_conj (c : Constants) (v : PlaneField) :
    tensorMetric c (modeConj ∘ v) = fun X => tensorConj (tensorMetric c v X) := by
  funext X
  change eta + c.vertex • tensorConj (v X).1 = tensorConj (eta + c.vertex • (v X).1)
  simp only [map_add, tensorConj_real_smul, show tensorConj eta = eta from eta_conj]

private theorem traceWith_conj (M N : CTensor) :
    traceWith (tensorConj M) (tensorConj N) = conj (traceWith M N) := by
  simp only [traceWith, tensorConj_apply, map_sum, map_mul]

private theorem christoffel_conj (g : Four → CTensor) (X : Four) (a i j : Index) :
    christoffel (fun Y => tensorConj (g Y)) X a i j = conj (christoffel g X a i j) := by
  have hD (b q r : Index) :
      complexD (fun Y => conj (g Y b q)) r X = conj (complexD (fun Y => g Y b q) r X) :=
    congrFun (complexD_conj (fun Y => g Y b q) r) X
  simp only [christoffel, ← tensorConj_inv, tensorConj_apply, hD,
    map_div₀, map_ofNat, map_sum, map_mul, map_add, map_sub]

private theorem ric_conj (g : Four → CTensor) (X : Four) :
    ric (fun Y => tensorConj (g Y)) X = tensorConj (ric g X) := by
  have hD (a i j r : Index) :
      complexD (fun Y => conj (christoffel g Y a i j)) r X =
        conj (complexD (fun Y => christoffel g Y a i j) r X) :=
    congrFun (complexD_conj (fun Y => christoffel g Y a i j) r) X
  ext i j
  simp only [tensorConj_apply, ric, Matrix.of_apply, christoffel_conj, hD,
    map_sum, map_mul, map_add, map_sub]

private theorem gradProduct_conj (v : PlaneField) (X : Four) :
    gradProduct (modeConj ∘ v) X = tensorConj (gradProduct v X) := by
  ext i j
  simp only [tensorConj_apply, gradProduct, Matrix.of_apply, Function.comp_apply, modeConj,
    complexD_conj (fun Y => (v Y).2), map_mul]

private theorem conj_cpow_half (z : ℂ) (h : 0 < z.re) :
    conj z ^ (1 / 2 : ℂ) = conj (z ^ (1 / 2 : ℂ)) := by
  have harg : z.arg ≠ Real.pi := fun he => h.not_gt (Complex.arg_eq_pi_iff.mp he).1
  simpa only [map_div₀, map_one, map_ofNat] using Complex.conj_cpow z (1 / 2) harg

theorem deDonder_conj (p : ℝ) (v : Mode) :
    deDonder p (modeConj v) = modeConj (deDonder p v) := by
  simp only [deDonder, modeConj_real_smul]
  change p⁻¹ •
    (eta * tensorConj v.1 * eta - (traceWith eta (tensorConj v.1) / 2) • eta, conj v.2) =
    p⁻¹ • (tensorConj (eta * v.1 * eta - (traceWith eta v.1 / 2) • eta), conj v.2)
  simp only [map_sub, map_mul, tensorConj_smul, show tensorConj eta = eta from eta_conj,
    map_div₀, map_ofNat, ← traceWith_conj]

theorem euler_conj (c : Constants) (v : PlaneField) (h : 0 < (-(tensorMetric c v 0).det).re) :
    euler c (modeConj ∘ v) = modeConj (euler c v) := by
  have hD (i j : Index) :
      complexD (fun X => conj (complexD (fun Y => (v Y).2) j X)) i 0 =
        conj (complexD (complexD (fun Y => (v Y).2) j) i 0) :=
    congrFun (complexD_conj (complexD (fun Y => (v Y).2) j) i) 0
  have hscale : conj (-2 / (c.vertex : ℂ) ^ 2) = -2 / (c.vertex : ℂ) ^ 2 := by
    simp only [map_div₀, map_neg, map_ofNat, map_pow, Complex.conj_ofReal]
  simp only [euler, modeConj_smul]
  simp only [tensorMetric_conj, ric_conj, gradProduct_conj, christoffel_conj, Function.comp_apply,
    modeConj, ← tensorConj_inv, tensorConj_det, ← map_neg, conj_cpow_half _ h,
    tensorConj_real_smul, tensorConj_smul, hscale, map_mul, map_add, map_sub, map_div₀,
    map_one, map_ofNat, ← traceWith_conj, tensorConj_apply, map_sum,
    complexD_conj (fun Y => (v Y).2), hD]

theorem lagrangian_conj (c : Constants) (v : PlaneField) (h : 0 < (-(tensorMetric c v 0).det).re) :
    lagrangian c (modeConj ∘ v) = conj (lagrangian c v) := by
  simp only [lagrangian, tensorMetric_conj, ric_conj, gradProduct_conj, ← tensorConj_inv,
    tensorConj_det, ← map_neg, conj_cpow_half _ h, map_mul, ← traceWith_conj,
    map_sub, tensorConj_smul, map_div₀, map_ofNat, map_one, map_pow, Complex.conj_ofReal]

theorem coefficient_congr {ι V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Finset ι)
    {f g : (ι → ℝ) → V} (h : f =ᶠ[𝓝 0] g) :
    coefficient A f = coefficient A g := by
  have hfold (L : List ι) :
      L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) f =ᶠ[𝓝 0]
        L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) g := by
    induction L with
    | nil => exact h
    | cons i L ih =>
      simp only [List.foldr_cons]
      exact (ih.fderiv (𝕜 := ℝ)).mono fun _ ht => congrArg (fun D => D (Pi.single i 1)) ht
  exact (hfold A.toList).eq_of_nhds

private theorem coefficient_comp_equiv {ι V W : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (A : Finset ι) (f : (ι → ℝ) → V) :
    coefficient A (e ∘ f) = e (coefficient A f) := by
  have hfold (L : List ι) :
      L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) (e ∘ f) =
        e ∘ L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) f := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldr_cons, ih]
      funext t
      rw [e.comp_fderiv]
      rfl
  exact congrFun (hfold A.toList) 0

theorem coefficient_modeConj {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f : (ι → ℝ) → Mode) :
    coefficient A (modeConj ∘ f) = modeConj (coefficient A f) :=
  coefficient_comp_equiv modeConjCLE A f

theorem coefficient_conj {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f : (ι → ℝ) → ℂ) :
    coefficient A (conj ∘ f) = conj (coefficient A f) :=
  coefficient_comp_equiv Complex.conjCLE A f

end QG.Scalar.Scattering
