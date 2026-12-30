import QG.Scalar.Measurements.NullFaces.Charts.SeedArealScalarWave

/-! The dipole pivot differentiated on the original incoming face. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem seedLowPolar_diff {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (hf : ContDiffAt ℝ 2 f a) :
    DifferentiableAt ℝ (angularSliceDeriv f) a ∧ DifferentiableAt ℝ (radialSliceDeriv f) a := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
  constructor
  · apply ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
    exact (hf.eventually (by norm_num)).mono fun _ hq => angularSliceDeriv_eq (hq.differentiableAt (by norm_num))
  · apply ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
    exact (hf.eventually (by norm_num)).mono fun _ hq => radialSliceDeriv_eq (hq.differentiableAt (by norm_num))

/-- Exact derivative of the original dipole pivot. The form without
division by the scalar radial gradient holds also at its zeros. -/
theorem SeedDiamondRawInputs.lowPolar_derivative {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {u r : ℝ} (ha : (u,r) ∈ D.U ×ˢ D.S) (hr : 0 < r) :
    let F s := radialSliceDeriv D.fields.φ (u,s)
    let U s := angularSliceDeriv D.fields.φ (u,s)
    let k s := D.fields.k (u,s)
    let V s := D.fields.V (u,s)
    let C s := s^2 * F s
    let G s := s * U s
    HasDerivAt (fun s => 6/c.gamma * (s*k s - V s) + V s*s^2*(F s)^2/2 - C s*G s)
      (C r * deriv G r - deriv C r * G r + r^2 * k r * (F r)^2) r := by
  let F s := radialSliceDeriv D.fields.φ (u,s)
  let U s := angularSliceDeriv D.fields.φ (u,s)
  let k s := D.fields.k (u,s)
  let V s := D.fields.V (u,s)
  let C s := s^2 * F s
  let G s := s * U s
  have hφ : ContDiffAt ℝ 2 D.fields.φ (u,r) :=
    (D.fields.smooth.2.2.contDiffAt ((D.open_u.prod D.open_s).mem_nhds ha)).of_le (by simp)
  obtain ⟨hU,hF⟩ := seedLowPolar_diff hφ
  have hAxis : HasDerivAt (fun s : ℝ => (u,s)) ((0,1) : QuotientPoint) r :=
    (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
  have hD_U : HasDerivAt U (radialSliceDeriv (angularSliceDeriv D.fields.φ) (u,r)) r := by
    change HasDerivAt (angularSliceDeriv D.fields.φ ∘ Prod.mk u) _ r
    rw [radialSliceDeriv_eq hU]
    exact hU.hasFDerivAt.comp_hasDerivAt r hAxis
  have hD_F : HasDerivAt F (radialSliceDeriv (radialSliceDeriv D.fields.φ) (u,r)) r := by
    change HasDerivAt (radialSliceDeriv D.fields.φ ∘ Prod.mk u) _ r
    rw [radialSliceDeriv_eq hF]
    exact hF.hasFDerivAt.comp_hasDerivAt r hAxis
  have hV : HasDerivAt V (k r) r := D.fields.radialEinstein (u,r) ha hr
  have hk : HasDerivAt k (c.gamma/4 * r * k r * (F r)^2) r :=
    D.radialConstraint hχ hz ha hr
  have hSelf := hasDerivAt_id' r
  have hC : HasDerivAt C (2*r*F r + r^2*radialSliceDeriv (radialSliceDeriv D.fields.φ) (u,r)) r := by
    simpa using (hSelf.fun_pow 2).fun_mul hD_F
  have hG : HasDerivAt G (U r + r*radialSliceDeriv (angularSliceDeriv D.fields.φ) (u,r)) r := by
    simpa using hSelf.fun_mul hD_U
  have hWave : 2 * deriv G r = k r * F r + V r * (deriv F r + F r/r) := by
    have h := D.scalarWave hχ hz ha hr
    rw [hG.deriv,hD_F.deriv]
    exact h
  have hDiff := (((hSelf.mul hk).sub hV).const_mul (6/c.gamma)).add
    ((((hV.mul (hSelf.pow 2)).mul (hD_F.pow 2))).div_const 2)
  have h := hDiff.sub (hC.mul hG)
  change HasDerivAt (fun s => 6/c.gamma * (s*k s - V s) + V s*s^2*(F s)^2/2 - C s*G s)
    (C r * deriv G r - deriv C r * G r + r^2 * k r * (F r)^2) r
  convert h using 1
  rw [hC.deriv,hG.deriv] at ⊢
  rw [hD_F.deriv,hG.deriv] at hWave
  have hγ := QG.Geometry.gamma_pos c
  dsimp [C,G,id] at *
  field_simp [hγ.ne',hr.ne'] at hWave ⊢
  linear_combination (8 * c.gamma * r * F r) * hWave

/-- The dipole cancellation holds on every positive marked cut of the
canonical diamond, with the very same pivot as in `Null.Strict`. -/
theorem SeedDiamondRawInputs.realize_lowPolar_derivative {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {r : ℝ} (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) :
    let A := D.realize hχ hz
    let G s := s * φu A s
    HasDerivAt (lowW A)
      (c₁ A r * deriv G r - deriv (c₁ A) r * G r + r^2 * A.k (0,r) * (φr A r)^2) r := by
  have h := D.lowPolar_derivative hχ hz (u := 0) (r := r)
    ⟨D.zero_u,D.arc ⟨hr.1.le,hr.2⟩⟩ hr.1
  change HasDerivAt _ _ r
  convert h using 1
  · funext s
    change QG.Canonical.Null.polarW (D.realize hχ hz) 2 s -
      s^2 * φr (D.realize hχ hz) s * s * φu (D.realize hχ hz) s = _
    unfold QG.Canonical.Null.polarW
    change _ = 6/c.gamma * (s*(D.realize hχ hz).k (0,s) - (D.realize hχ hz).V (0,s)) +
      (D.realize hχ hz).V (0,s)*s^2*(φr (D.realize hχ hz) s)^2/2 -
      (s^2 * φr (D.realize hχ hz) s) * (s * φu (D.realize hχ hz) s)
    ring
  · rfl

end QG.Scalar.Laboratory
