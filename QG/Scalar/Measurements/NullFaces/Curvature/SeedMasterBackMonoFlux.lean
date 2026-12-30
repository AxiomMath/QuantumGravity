import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitude

/-! The degree-zero temporal momentum equation in the physical amplitudes. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleD₁ monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_radius from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The degree-zero lapse and clock constraints turn the vanishing monopole
defect into the temporal momentum equation. -/
theorem monopole_flux (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {q : QuotientPoint}
    (hq : q ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt q) (hg : monopoleG P q ≠ 0)
    (hLr : radialSliceDeriv v.lapse q =
      c.gamma/2*q.2*radialSliceDeriv P.fields.φ q*radialSliceDeriv v.scalar q)
    (hwr : radialSliceDeriv v.clock q = P.fields.k q*v.lapse q)
    (hDefect : seedMasterMonopoleDefect P (fun p => p.2*v.scalar p)
      (seedMasterMonopoleMomentum P v.scalar v.lapse v.clock) v.lapse q = 0) :
    let V := P.fields.V
    let f := radialSliceDeriv P.fields.φ q
    let g := q.2 * angularSliceDeriv P.fields.φ q
    let D := V q / q.2
    let κ := angularSliceDeriv P.fields.k q / P.fields.k q
    let Z (p : QuotientPoint) := p.2 * v.scalar p
    let W (p : QuotientPoint) := v.clock p - V p * v.lapse p
    angularSliceDeriv W q = -c.gamma/2*g^2*v.lapse q + (κ-c.gamma/2*f*g)*W q +
      c.gamma/2*((2*g-V q*f)*angularSliceDeriv Z q - D*g*radialSliceDeriv Z q + V q*g/q.2^2*Z q) := by
  intro V f g D κ Z W
  let r := q.2
  let G := monopoleG P
  let F := radialSliceDeriv P.fields.φ
  let P₀ (p : QuotientPoint) := 2*G p - V p*F p
  let n := seedMasterMonopoleMomentum P v.scalar v.lapse v.clock
  let t (p : QuotientPoint) := n p/(G p)^2
  let T (p : QuotientPoint) := Z p - G p*t p
  let δ := monopoleD₁ P q
  let C := seedMonopoleC₁ P q
  have hq' : q ∈ P.U ×ˢ P.S := ⟨hq.1,hq.2.1⟩
  have hr : 0 < r := ((P.realize hχ hz).chart.2.2.2 q hq).2.1
  have hr₀ : q.2 ≠ 0 := hr.ne'
  have hg₀ : g ≠ 0 := hg
  have hG_eq : G q = g := rfl
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hOpen := P.open_u.prod P.open_s
  have hNear := hOpen.mem_nhds hq'
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  have hGd : DifferentiableAt ℝ G q :=
    ((contDiffOn_snd.mul hφu).contDiffAt hNear).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F q := (hφr.contDiffAt hNear).differentiableAt (by simp)
  have hVd : DifferentiableAt ℝ V q := (P.fields.smooth.2.1.contDiffAt hNear).differentiableAt (by simp)
  have hψd := hv.2.1.differentiableAt (by simp)
  have hℓd := hv.2.2.2.1.differentiableAt (by simp)
  have hwd := hv.2.2.2.2.differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ Z q := differentiableAt_snd.mul hψd
  have hWd : DifferentiableAt ℝ W q := hwd.sub (hVd.mul hℓd)
  have hP₀d : DifferentiableAt ℝ P₀ q := (hGd.const_mul 2).sub (hVd.mul hFd)
  have hNd : DifferentiableAt ℝ n q := (hP₀d.mul hZd).sub (hWd.const_mul (2/c.gamma))
  obtain ⟨hGr,hFu,_,_,_,_⟩ := P.highPolar_backgroundJets hχ hz hq' hr
  change radialSliceDeriv G q = (P.fields.k q*f + V q*(radialSliceDeriv F q+f/r))/2 at hGr
  change angularSliceDeriv F q = ((P.fields.k q*f+V q*(radialSliceDeriv F q+f/r))/2-g/r)/r at hFu
  have hGrFu : radialSliceDeriv G q = g/r + r*angularSliceDeriv F q := by
    rw [hGr,hFu]
    field_simp [hr.ne']
    ring
  have hVr := P.fields.radialEinstein q hq' hr
  have hP₀r : HasDerivAt (fun s => P₀ (q.1,s)) (V q*f/r) r := by
    refine (((seedUpper_sliceR hGd).const_mul 2).fun_sub (hVr.fun_mul (seedUpper_sliceR hFd))).congr_deriv ?_
    change 2*radialSliceDeriv G q - (P.fields.k q*f + V q*radialSliceDeriv F q) = V q*f/r
    rw [hGr]
    ring
  have hZr : radialSliceDeriv Z q = v.scalar q+r*radialSliceDeriv v.scalar q :=
    seedMasterReduced_radial_radius hψd
  have hNr : radialSliceDeriv n q = 2*g*radialSliceDeriv Z q := by
    have h := ((hP₀r.fun_mul (seedUpper_sliceR hZd)).fun_sub
      (((seedUpper_sliceR hwd).fun_sub (hVr.fun_mul (seedUpper_sliceR hℓd))).const_mul (2/c.gamma))).deriv
    change radialSliceDeriv n q = V q*f/r*Z q+P₀ q*radialSliceDeriv Z q -
      (2/c.gamma)*(radialSliceDeriv v.clock q -
        (P.fields.k q*v.lapse q + V q*radialSliceDeriv v.lapse q)) at h
    rw [hwr,hLr] at h
    linear_combination (norm := (dsimp only [P₀,Z,r,f,F,g,G,monopoleG]; field_simp [hγ,hr₀]; ring))
      h - V q*f*hZr
  have htU := ((seedUpper_sliceU hNd).fun_div ((seedUpper_sliceU hGd).pow 2) (pow_ne_zero 2 hg)).deriv
  have htrAt := (seedUpper_sliceR hNd).fun_div ((seedUpper_sliceR hGd).pow 2) (pow_ne_zero 2 hg)
  have htR := htrAt.deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at htU htR
  change angularSliceDeriv t q = (angularSliceDeriv n q*g^2 - n q*(2*g*angularSliceDeriv G q))/(g^2)^2 at htU
  change radialSliceDeriv t q = (radialSliceDeriv n q*g^2 - n q*(2*g*radialSliceDeriv G q))/(g^2)^2 at htR
  have htr : HasDerivAt (fun s => t (q.1,s)) (radialSliceDeriv t q) r :=
    htrAt.congr_deriv htrAt.deriv.symm
  have hTr := ((seedUpper_sliceR hZd).fun_sub ((seedUpper_sliceR hGd).fun_mul htr)).deriv
  change radialSliceDeriv T q = radialSliceDeriv Z q - (radialSliceDeriv G q*t q+g*radialSliceDeriv t q) at hTr
  change g^2*(v.lapse q-angularSliceDeriv t q-κ*t q) - D*g*radialSliceDeriv T q - C*T q = 0 at hDefect
  have hMom : angularSliceDeriv n q = g^2*v.lapse q + (κ-δ*g)*n q + D*g*radialSliceDeriv Z q - C*Z q := by
    rw [htU,hTr,htR,hNr] at hDefect
    have hC : C = -g^2*δ - 2*angularSliceDeriv G q + D*radialSliceDeriv G q + 2*(κ*g) := rfl
    rw [hC] at hDefect ⊢
    linear_combination (norm := (simp only [T,t,hG_eq]; field_simp [hg₀]; ring)) -hDefect
  have hP₀u : angularSliceDeriv P₀ q =
      2*angularSliceDeriv G q - (angularSliceDeriv V q*f + V q*angularSliceDeriv F q) :=
    (((seedUpper_sliceU hGd).const_mul 2).fun_sub ((seedUpper_sliceU hVd).fun_mul (seedUpper_sliceU hFd))).deriv
  have hTemporal : angularSliceDeriv V q - κ*V q = c.gamma/2*g*(g-V q*f) := P.temporalConstraint hχ hz hq' hr
  have hCoeff : angularSliceDeriv P₀ q - (κ-δ*g)*P₀ q + C = V q*g/r^2 := by
    rw [hP₀u]
    change 2*angularSliceDeriv G q - (angularSliceDeriv V q*f + V q*angularSliceDeriv F q) -
      (κ-c.gamma/2*f*g)*(2*g-V q*f) +
      (-g^2*(c.gamma/2*f) - 2*angularSliceDeriv G q + D*radialSliceDeriv G q + 2*(κ*g)) = _
    linear_combination (norm := (dsimp only [D,r]; field_simp [hr₀]; ring))
      -f*hTemporal + (V q/r)*hGrFu
  have hnU : angularSliceDeriv n q = angularSliceDeriv P₀ q*Z q + P₀ q*angularSliceDeriv Z q -
      (2/c.gamma)*angularSliceDeriv W q :=
    (((seedUpper_sliceU hP₀d).fun_mul (seedUpper_sliceU hZd)).fun_sub
      ((seedUpper_sliceU hWd).const_mul (2/c.gamma))).deriv
  have hn : n q = P₀ q*Z q - (2/c.gamma)*W q := rfl
  rw [hnU,hn] at hMom
  change angularSliceDeriv W q = -c.gamma/2*g^2*v.lapse q + (κ-δ*g)*W q +
    c.gamma/2*(P₀ q*angularSliceDeriv Z q - D*g*radialSliceDeriv Z q + V q*g/r^2*Z q)
  linear_combination (norm := (field_simp [hγ]; ring)) (-c.gamma/2)*hMom + (c.gamma/2*Z q)*hCoeff

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
