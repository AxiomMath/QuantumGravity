import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealScalarWave

/-! Insertion of the polar radial constraints and the two gauge momenta. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarB seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMasterReduced_radial_const seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusSq seedMasterReduced_radial_radiusFour
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedMasterReducedH (c : Constants) (a : ℝ) (s ψ : QuotientPoint → ℝ)
    (q : QuotientPoint) : Fin 2 → ℝ :=
  ![polarA c a * (q.2 * s q), q.2 * ψ q]

def seedMasterReducedR (U ℓ : QuotientPoint → ℝ) (q : QuotientPoint) : Fin 2 → ℝ :=
  ![-U q, ℓ q]

def seedMasterReducedQ (P : SeedDiamondRawInputs e z τ b) (U : QuotientPoint → ℝ)
    (q : QuotientPoint) : ℝ :=
  q.2^4 * radialSliceDeriv U q / P.fields.k q

private def seedMasterReducedP₀ (P : SeedDiamondRawInputs e z τ b) (q : QuotientPoint) : ℝ :=
  2 * monopoleG P q - P.fields.V q * radialSliceDeriv P.fields.φ q

/-- The two constraint momenta of the signed shape fields on the areal patch. -/
def seedMasterReducedMomentum (P : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (s ψ U ℓ w : QuotientPoint → ℝ) (q : QuotientPoint) : Fin 2 → ℝ :=
  let H := seedMasterReducedH c a s ψ q
  ![a/c.gamma * (seedMasterReducedQ P U q + q.2^2 * ℓ q) + polarA c a * q.2 * H 0,
    seedMasterReducedP₀ P q * H 1 - (2/c.gamma)*(w q + a*q.2^2*U q-P.fields.V q*ℓ q)]

/-- The three radial equations in the lapse, shift and clock amplitudes. -/
def seedMasterReducedConstraints (P : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (s ψ U ℓ w : QuotientPoint → ℝ) (p : QuotientPoint) : Prop :=
  let f := radialSliceDeriv P.fields.φ p
  radialSliceDeriv ℓ p = c.gamma/2 * p.2 * f * radialSliceDeriv ψ p ∧
    radialSliceDeriv (seedMasterReducedQ P U) p =
      p.2^2 * radialSliceDeriv ℓ p - 2*p.2*ℓ p + (a-2)*p.2^2*radialSliceDeriv s p +
        c.gamma*p.2^2*f*ψ p ∧
    2*radialSliceDeriv w p = (2+a)*P.fields.k p*ℓ p + P.fields.k p*a*(a-2)*s p -
      a*radialSliceDeriv (fun q => q.2^4 * U q) p / p.2^2

private theorem seedMasterReduced_vector_deriv {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun q => ![f q,g q]) ![df,dg] t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem seedMasterReduced_Ar (c : Constants) {a : ℝ} (ha : 2 ≤ a) :
    (polarA c a)^2 = a*(a-2)/c.gamma :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha))
    (QG.Geometry.gamma_pos c).le)

/-- Local constraint insertion, including the radial momentum transport
law, on every positive-radius cut. The formulas also hold at degree one. -/
theorem SeedDiamondRawInputs.seedMaster_reducedConstraints
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) {a : ℝ} (ha : 2 ≤ a)
    {s ψ U ℓ w : QuotientPoint → ℝ}
    (hs : ContDiffAt ℝ 2 s p) (hψ : ContDiffAt ℝ 2 ψ p) (hU : ContDiffAt ℝ 2 U p)
    (hℓ : ContDiffAt ℝ 2 ℓ p) (hw : ContDiffAt ℝ 2 w p)
    (hConstraints : seedMasterReducedConstraints P a s ψ U ℓ w p) :
    let r := p.2
    let A := polarA c a
    let k := P.fields.k p
    let V := P.fields.V p
    let f := radialSliceDeriv P.fields.φ p
    let m := k/r^2
    let ν := c.gamma*k/(a*r^4)
    let H := seedMasterReducedH c a s ψ
    let X := H p 0
    let Z (q : QuotientPoint) := q.2 * ψ q
    let n := seedMasterReducedMomentum P a s ψ U ℓ w
    radialSliceDeriv U p = ν * (n p 0 - A*r*X) - m*ℓ p ∧
      radialSliceDeriv ℓ p = c.gamma/2*f*(radialSliceDeriv Z p - Z p/r) ∧
      radialSliceDeriv w p = k*ℓ p + c.gamma*m*n p 0/2 -
        a*(2*r*U p+r^2*radialSliceDeriv U p) ∧
      w p = c.gamma/2*(seedMasterReducedP₀ P p * Z p - n p 1) - a*r^2*U p + V*ℓ p ∧
      HasDerivAt (fun r => n (p.1,r))
        ((2 : ℝ) • ((seedHighPolarB P a p)ᵀ *ᵥ radialSliceDeriv H p) -
          (seedHighPolarJ P p)ᵀ *ᵥ n p) r := by
  intro r A k V f m ν H X Z n
  let F := radialSliceDeriv P.fields.φ
  let Y (q : QuotientPoint) := A*(q.2*s q)
  let P₀ := seedMasterReducedP₀ P
  let Q := seedMasterReducedQ P U
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hk : 0 < k := P.fields.k_pos p hp'
  have hrp : p.2 ≠ 0 := hr.ne'
  have hkp : P.fields.k p ≠ 0 := hk.ne'
  have hγ := QG.Geometry.gamma_pos c
  have ha₀ : a ≠ 0 := by linarith
  have hA : A^2 = a*(a-2)/c.gamma := seedMasterReduced_Ar c ha
  have hV := P.fields.radialEinstein p hp' hr
  have hOpen := (P.open_u.prod P.open_s).mem_nhds hp'
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hFr := seedUpper_sliceR ((hφr.contDiffAt hOpen).differentiableAt (by simp))
  have hφur := seedUpper_sliceR ((hφu.contDiffAt hOpen).differentiableAt (by simp))
  have hG : HasDerivAt (fun t => monopoleG P (p.1,t))
      (angularSliceDeriv P.fields.φ p + r*radialSliceDeriv (angularSliceDeriv P.fields.φ) p) r := by
    simpa only [monopoleG,one_mul] using (hasDerivAt_id' r).fun_mul hφur
  have hWave := P.scalarWave hχ hz hp' hr
  have hP₀ : HasDerivAt (fun t => P₀ (p.1,t)) (V*f/r) r := by
    have hd := (hG.const_mul 2).sub (hV.fun_mul hFr)
    apply hd.congr_deriv
    change 2 * (angularSliceDeriv P.fields.φ p +
      r * radialSliceDeriv (angularSliceDeriv P.fields.φ) p) -
      (k*f + V*radialSliceDeriv F p) = V*f/r
    change 2 * (angularSliceDeriv P.fields.φ p +
      r * radialSliceDeriv (angularSliceDeriv P.fields.φ) p) =
      k*f + V*(radialSliceDeriv F p + f/r) at hWave
    rw [hWave]
    ring
  have hs₀ := hs.differentiableAt two_ne_zero
  have hψ₀ := hψ.differentiableAt two_ne_zero
  have hU₀ := hU.differentiableAt two_ne_zero
  have hℓ₀ := hℓ.differentiableAt two_ne_zero
  have hw₀ := hw.differentiableAt two_ne_zero
  have hXr : radialSliceDeriv Y p = A*(s p+r*radialSliceDeriv s p) := by
    rw [seedMasterReduced_radial_const, seedMasterReduced_radial_radius hs₀]
  have hZr : radialSliceDeriv Z p = ψ p+r*radialSliceDeriv ψ p :=
    seedMasterReduced_radial_radius hψ₀
  have hYN : Y p = X := rfl
  have hAA : a*(a-2) = c.gamma*A^2 := by
    apply (eq_div_iff hγ.ne').mp at hA
    linarith
  have hn₀ : n p 0 = a/c.gamma*(Q p+r^2*ℓ p)+A*r*X := rfl
  have hn₁ : n p 1 = P₀ p*Z p-(2/c.gamma)*(w p+a*r^2*U p-V*ℓ p) := rfl
  obtain ⟨hL,hQ,hW⟩ := hConstraints
  have hUr : radialSliceDeriv U p = ν * (n p 0 - A*r*X) - m*ℓ p := by
    rw [hn₀]
    dsimp only [ν,m,Q,seedMasterReducedQ,k,r]
    field_simp [hrp, hkp, hγ.ne', ha₀]
    ring
  have hLr : radialSliceDeriv ℓ p = c.gamma/2*f*(radialSliceDeriv Z p-Z p/r) := by
    rw [hL,hZr]
    dsimp only [Z,f,r]
    field_simp [hrp]
    ring
  have hWraw : 2*radialSliceDeriv w p = (2+a)*k*ℓ p+k*a*(a-2)*s p -
      a*(4*r^3*U p+r^4*radialSliceDeriv U p)/r^2 := by
    rw [← seedMasterReduced_radial_radiusFour hU₀]
    exact hW
  have hAX : a*(a-2)*s p = c.gamma*A*X/r := by
    rw [hAA,← hYN]
    dsimp only [Y]
    field_simp [hr.ne']
    ring
  have hWr : radialSliceDeriv w p =
      k*ℓ p+c.gamma*m*n p 0/2-a*(2*r*U p+r^2*radialSliceDeriv U p) := by
    have hScale : a*r^2*ν = c.gamma*m := by
      dsimp only [ν,m]
      field_simp [hr.ne',ha₀]
    have hUinsert : a*r^2*radialSliceDeriv U p =
        c.gamma*m*(n p 0-A*r*X)-a*k*ℓ p := by
      rw [hUr,mul_sub,← mul_assoc,hScale]
      dsimp only [m]
      field_simp [hr.ne']
    have hXinsert : k*a*(a-2)*s p = c.gamma*m*(A*r*X) := by
      rw [show k*a*(a-2)*s p = k*(a*(a-2)*s p) by ring,hAX]
      dsimp only [m]
      field_simp [hr.ne']
    rw [show a*(4*r^3*U p+r^4*radialSliceDeriv U p)/r^2 =
      a*(4*r*U p+r^2*radialSliceDeriv U p) by field_simp [hr.ne']] at hWraw
    linear_combination (hWraw + hUinsert + hXinsert) / 2
  have hW₀ : w p = c.gamma/2*(P₀ p*Z p-n p 1)-a*r^2*U p+V*ℓ p := by
    rw [hn₁]
    field_simp [hγ.ne']
    ring
  refine ⟨hUr,hLr,hWr,hW₀,?_⟩
  have hQnum : DifferentiableAt ℝ (fun q : QuotientPoint => q.2^4*radialSliceDeriv U q) p :=
    (differentiableAt_snd.pow 4).mul (radialSliceDeriv_contDiffAt (m := 1) hU).differentiableAt_one
  have hKd : DifferentiableAt ℝ P.fields.k p :=
    (P.fields.smooth.1.contDiffAt hOpen).differentiableAt (by simp)
  have hQrd : HasDerivAt (fun t => Q (p.1,t)) (radialSliceDeriv Q p) r :=
    ((seedUpper_sliceR hQnum).fun_div (seedUpper_sliceR hKd) hk.ne').differentiableAt.hasDerivAt
  have hYr := seedUpper_sliceR (show DifferentiableAt ℝ Y p from
    (differentiableAt_snd.mul hs₀).const_mul A)
  have hZrd := seedUpper_sliceR (show DifferentiableAt ℝ Z p from differentiableAt_snd.mul hψ₀)
  have hHr : radialSliceDeriv H p = ![radialSliceDeriv Y p, radialSliceDeriv Z p] :=
    (seedMasterReduced_vector_deriv hYr hZrd).deriv
  have hN₀ : HasDerivAt (fun t => n (p.1,t) 0)
      (2*(A*r*radialSliceDeriv Y p + a*r^2*f/2*radialSliceDeriv Z p)) r := by
    have hLrd := seedUpper_sliceR hℓ₀
    have hd := ((hQrd.fun_add (((hasDerivAt_id' r).pow 2).fun_mul hLrd)).const_mul (a/c.gamma)).fun_add
      (((hasDerivAt_id' r).const_mul A).fun_mul hYr)
    apply hd.congr_deriv
    have hQ' : radialSliceDeriv Q p + 2*r*ℓ p + r^2*radialSliceDeriv ℓ p =
        (a-2)*r^2*radialSliceDeriv s p + c.gamma*r^2*f*radialSliceDeriv Z p := by
      rw [hQ,hL,hZr]
      dsimp only [r,f]
      ring
    have hAXr : a/c.gamma*((a-2)*r^2*radialSliceDeriv s p) =
        A*r*radialSliceDeriv Y p-A*X := by
      rw [hXr,← hYN]
      dsimp only [Y]
      rw [show a/c.gamma*((a-2)*r^2*radialSliceDeriv s p) =
        (a*(a-2)/c.gamma)*r^2*radialSliceDeriv s p by ring, ← hA]
      ring
    norm_num [Pi.pow_apply]
    change a/c.gamma*(radialSliceDeriv Q p + (2*r*ℓ p+r^2*radialSliceDeriv ℓ p)) +
      (A*Y p+A*r*radialSliceDeriv Y p) = _
    rw [← add_assoc (radialSliceDeriv Q p),hQ',mul_add,hAXr,hYN]
    field_simp [hγ.ne']
    ring
  have hN₁ : HasDerivAt (fun t => n (p.1,t) 1)
      (2*monopoleG P p*radialSliceDeriv Z p-m*n p 0) r := by
    have hUrd := seedUpper_sliceR hU₀
    have hWrd := seedUpper_sliceR hw₀
    have hLrd := seedUpper_sliceR hℓ₀
    have hShift := ((((hasDerivAt_id' r).pow 2).const_mul a).fun_mul hUrd)
    have hd := (hP₀.fun_mul hZrd).fun_sub
      (((hWrd.fun_add hShift).fun_sub (hV.fun_mul hLrd)).const_mul (2/c.gamma))
    apply hd.congr_deriv
    norm_num [Pi.pow_apply]
    change V*f/r*Z p + P₀ p*radialSliceDeriv Z p -
      (2/c.gamma)*(radialSliceDeriv w p +
        (a*(2*r)*U p+a*r^2*radialSliceDeriv U p) -
        (k*ℓ p+V*radialSliceDeriv ℓ p)) = _
    rw [hWr,hLr]
    dsimp only [P₀,seedMasterReducedP₀,f,F,V]
    field_simp [hγ.ne',hr.ne']
    ring
  have hd := seedMasterReduced_vector_deriv hN₀ hN₁
  apply hd.congr_deriv
  rw [hHr]
  funext i
  fin_cases i <;>
    simp [seedHighPolarB,seedHighPolarJ,seedHighPolarX,seedHighPolarY,polarColumns,m,r,f,A]
  all_goals ring

end QG.Scalar.Laboratory
