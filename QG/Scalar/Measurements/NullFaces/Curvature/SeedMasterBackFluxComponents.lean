import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackFlux

/-! The temporal momentum identity in the original scalar amplitudes. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarW seedHighPolarX seedHighPolarY
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarBu seedHighPolarBu_eq from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedMaster_orbitSliceR seedMaster_orbitSliceU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMasterReducedP₀ seedMasterReduced_vector_deriv seedMasterReduced_Ar
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scalar time derivatives of `Q + r²ℓ` and `w − Vℓ`, obtained by
expanding the temporal momentum identity in the physical amplitudes. -/
theorem SeedDiamondRawInputs.seedMaster_backFluxComponents
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch)
    {s ψ U ℓ w : QuotientPoint → ℝ}
    (hs : DifferentiableAt ℝ s p) (hψ : DifferentiableAt ℝ ψ p)
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ p) (hw : DifferentiableAt ℝ w p)
    (hFlux :
      let H := seedMasterReducedH c a s ψ
      let n := seedMasterReducedMomentum E a s ψ U ℓ w
      let R₀ := seedMasterReducedR U ℓ
      let M := seedHighPolarM E a p
      let B := seedHighPolarB E a p
      let G₁ := (seedHighPolarD₁ E p * B - seedHighPolarS E a p)ᵀ
      angularSliceDeriv n p = M *ᵥ R₀ p + monopoleD E p • (Bᵀ *ᵥ radialSliceDeriv H p) -
        seedHighPolarC₁ E a p *ᵥ H p - G₁ *ᵥ n p) :
    let r := p.2
    let k := E.fields.k p
    let V := E.fields.V p
    let f := radialSliceDeriv E.fields.φ p
    let g := r * angularSliceDeriv E.fields.φ p
    let D := V/r
    let κ := angularSliceDeriv E.fields.k p / k
    let α := a*k/(2*r)
    let h := c.gamma*r^2*f^2/4
    let W := (a+1)*r*k+(h-3)*V
    let P₀ := 2*g-V*f
    let Z (q : QuotientPoint) := q.2 * ψ q
    let Q (q : QuotientPoint) := seedMasterReducedQ E U q + q.2^2 * ℓ q
    let v (q : QuotientPoint) := w q - E.fields.V q * ℓ q
    let QRate :=
      (a-2)*r^2*(D*radialSliceDeriv s p-angularSliceDeriv s p+α*s p) - 2*(a-1)*r^2*U p +
        W*ℓ p - α*Q p + (h-1)*v p + (c.gamma/2)*(D*r^2*f*radialSliceDeriv Z p - P₀*Z p)
    angularSliceDeriv Q p = QRate ∧
    angularSliceDeriv (seedMasterReducedQ E U) p = QRate - r^2*angularSliceDeriv ℓ p ∧
    angularSliceDeriv v p =
      -a*r^2*angularSliceDeriv U p + (a*r^2*(κ+α) - a/2*W)*U p - c.gamma/2*g^2*ℓ p +
        a/2*D*(k/r^2)*Q p + (κ+α-c.gamma/2*f*g)*v p +
        (c.gamma/2)*(P₀*angularSliceDeriv Z p - D*g*radialSliceDeriv Z p + V*g/r^2*Z p) := by
  intro r k V f g D κ α h W P₀ Z Q v QRate
  let A := polarA c a
  let X (q : QuotientPoint) := A * (q.2 * s q)
  let G := monopoleG E
  let F := radialSliceDeriv E.fields.φ
  let H := seedMasterReducedH c a s ψ
  let n := seedMasterReducedMomentum E a s ψ U ℓ w
  let R₀ := seedMasterReducedR U ℓ
  let M := seedHighPolarM E a p
  let B := seedHighPolarB E a p
  let B₁ := seedHighPolarB₁ E a p
  let Bu := seedHighPolarBu E a p
  let D₁ := seedHighPolarD₁ E p
  let G₁ := (D₁ * B - seedHighPolarS E a p)ᵀ
  let y := a*r^2*f/2
  let Fr := radialSliceDeriv F p
  let Fu := angularSliceDeriv F p
  let Gr := radialSliceDeriv G p
  let Gu := angularSliceDeriv G p
  let Vu := angularSliceDeriv E.fields.V p
  let m := k/r^2
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have ha₀ : a ≠ 0 := by linarith
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hA : A^2 = a*(a-2)/c.gamma := seedMasterReduced_Ar c ha
  have hK := (E.fields.k_pos p hp').ne'
  have hO := E.open_u.prod E.open_s
  have hNear := hO.mem_nhds hp'
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hFd : DifferentiableAt ℝ F p := (hφr.contDiffAt hNear).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G p :=
    ((contDiffOn_snd.mul hφu).contDiffAt hNear).differentiableAt (by simp)
  have hVd := (E.fields.smooth.2.1.contDiffAt hNear).differentiableAt (by simp)
  have hkC : ContDiffAt ℝ 1 E.fields.k p := (E.fields.smooth.1.contDiffAt hNear).of_le (by simp)
  have hUd := hU.differentiableAt two_ne_zero
  have hZd : DifferentiableAt ℝ Z p := differentiableAt_snd.mul hψ
  have hQnum : ContDiffAt ℝ 1 (fun q : QuotientPoint => q.2^4 * radialSliceDeriv U q) p :=
    (contDiffAt_snd.pow 4).mul (radialSliceDeriv_contDiffAt (m := 1) hU)
  have hℓr : DifferentiableAt ℝ (fun q : QuotientPoint => q.2^2 * ℓ q) p :=
    (differentiableAt_snd.pow 2).mul hℓ
  have hQbase : DifferentiableAt ℝ (seedMasterReducedQ E U) p := (hQnum.div hkC hK).differentiableAt_one
  have hQd : DifferentiableAt ℝ Q p := hQbase.add hℓr
  have hvd : DifferentiableAt ℝ v p := hw.sub (hVd.mul hℓ)
  have hZu := seedMaster_orbitSliceU hZd
  have hXu : HasDerivAt (fun u => X (u,r)) (A*r*angularSliceDeriv s p) p.1 := by
    have hX := ((hasDerivAt_const p.1 r).fun_mul (seedMaster_orbitSliceU hs)).const_mul A
    simpa only [X,zero_mul,zero_add,mul_assoc] using hX
  have hXr : HasDerivAt (fun ρ => X (p.1,ρ)) (A*(s p+r*radialSliceDeriv s p)) r := by
    simpa only [X,one_mul] using ((hasDerivAt_id' r).fun_mul (seedMaster_orbitSliceR hs)).const_mul A
  have hHr : radialSliceDeriv H p = ![A*(s p+r*radialSliceDeriv s p), radialSliceDeriv Z p] :=
    (seedMasterReduced_vector_deriv hXr (seedMaster_orbitSliceR hZd)).deriv
  have hP₀u : HasDerivAt (fun u => seedMasterReducedP₀ E (u,r)) (2*Gu-(Vu*f+V*Fu)) p.1 :=
    ((seedMaster_orbitSliceU hGd).const_mul 2).sub
      ((seedMaster_orbitSliceU hVd).mul (seedMaster_orbitSliceU hFd))
  have hn₀u : HasDerivAt (fun u => n (u,r) 0)
      (a/c.gamma*angularSliceDeriv Q p + (A*r)*(A*r*angularSliceDeriv s p)) p.1 :=
    ((seedMaster_orbitSliceU hQd).const_mul (a/c.gamma)).add (hXu.const_mul (A*r))
  have hn₁u : HasDerivAt (fun u => n (u,r) 1)
      ((2*Gu-(Vu*f+V*Fu))*Z p + P₀*angularSliceDeriv Z p -
        (2/c.gamma)*(angularSliceDeriv v p + a*r^2*angularSliceDeriv U p)) p.1 := by
    refine ((hP₀u.mul hZu).sub (((seedMaster_orbitSliceU hvd).add
      ((seedMaster_orbitSliceU hUd).const_mul (a*r^2))).const_mul (2/c.gamma))).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun u => ?_
    change seedMasterReducedP₀ E (u,r) * Z (u,r) -
      (2/c.gamma)*(w (u,r)+a*r^2*U (u,r)-E.fields.V (u,r)*ℓ (u,r)) =
      seedMasterReducedP₀ E (u,r) * Z (u,r) - (2/c.gamma)*(v (u,r)+a*r^2*U (u,r))
    dsimp only [v]
    ring
  have hnU := (seedMasterReduced_vector_deriv hn₀u hn₁u).deriv
  change angularSliceDeriv n p = ![_,_] at hnU
  have hFlux' : angularSliceDeriv n p =
      M *ᵥ (R₀ p - D₁ *ᵥ H p) + D • (Bᵀ *ᵥ radialSliceDeriv H p - B₁ᵀ *ᵥ H p) +
      (2 : ℝ) • (Buᵀ *ᵥ H p) + G₁ *ᵥ ((2 : ℝ) • (Bᵀ *ᵥ H p) - n p) := by
    change angularSliceDeriv n p = M *ᵥ R₀ p + D • (Bᵀ *ᵥ radialSliceDeriv H p) -
      seedHighPolarC₁ E a p *ᵥ H p - G₁ *ᵥ n p at hFlux
    rw [hFlux,show seedHighPolarC₁ E a p =
      M * D₁ - Buᵀ - Buᵀ + D • B₁ᵀ - G₁ * Bᵀ - G₁ * Bᵀ from rfl]
    simp only [add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,mulVec_sub,
      ← mulVec_mulVec,smul_sub,two_smul]
    abel
  have hHval : H p = ![A*(r*s p), Z p] := rfl
  have hRval : R₀ p = ![-U p, ℓ p] := rfl
  have hnVal : n p = ![a/c.gamma*Q p + (A*r)*(A*(r*s p)), P₀*Z p-(2/c.gamma)*(v p+a*r^2*U p)] := by
    ext i
    fin_cases i
    · rfl
    · change P₀*Z p - (2/c.gamma)*(w p+a*r^2*U p-V*ℓ p) = P₀*Z p-(2/c.gamma)*(v p+a*r^2*U p)
      dsimp only [v,V]
      ring
  have hD₁ : D₁ = !![0,0;0,c.gamma*f/2] := rfl
  have hB : B = !![A*r,0;y,g] := rfl
  have hB₁ : B₁ = !![A,m*(A*r);a*r*f+a*r^2*Fr/2,Gr+m*y] := seedHighPolarB₁_eq E a hp'
  have hBu : Bu = !![0,0;a*r^2*Fu/2,Gu] := seedHighPolarBu_eq E a hp'
  have hM : M = !![(A*r)^2+y^2,a/c.gamma*W;2*y*g-a/c.gamma*W,g^2] := by
    have hW : seedHighPolarW E a p = a/c.gamma*W := by
      change a/c.gamma*((a+1)*r*k-3*V)+a/4*V*r^2*f^2 = a/c.gamma*((a+1)*r*k+(h-3)*V)
      dsimp only [h]
      field_simp [hγ]
      ring
    rw [show M = polarEntries (A*r) y g (seedHighPolarW E a p) from rfl,hW]
    rfl
  have hG₁ : G₁ = !![α,a/2*(h-1);m*D,c.gamma/2*f*g-κ-α] := by
    change (D₁ * B - seedHighPolarS E a p)ᵀ = _
    rw [hD₁,hB]
    change ( (!![0,0;0,c.gamma*f/2] : Block2) * !![A*r,0;y,g] -
      !![-m*a*r/2,-m*D;a*(1+h)/2,κ+a*r*m/2])ᵀ = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [α,m,y,h] <;> field_simp [hr.ne'] <;> ring
  have hRead : R₀ p - D₁ *ᵥ H p = ![-U p, ℓ p - c.gamma*f/2*Z p] := by
    rw [hRval,hHval,hD₁]
    ext i
    fin_cases i
    · simp
    · simp
      ring
  rw [hnU,hRead,hHval,hnVal,hM,hB,hB₁,hBu,hG₁,hHr] at hFlux'
  have hFirst := congrFun hFlux' 0
  have hSecond := congrFun hFlux' 1
  simp [vecHead,vecTail,Function.comp_apply,Pi.smul_apply] at hFirst hSecond
  obtain ⟨hGr,hFu,_,_,_,_⟩ := E.highPolar_backgroundJets hχ hz hp' hr
  change Gr = (k*f+V*(Fr+f/r))/2 at hGr
  change Fu = ((k*f+V*(Fr+f/r))/2-g/r)/r at hFu
  have hScalar : r^2*Fu = (r*k*f+V*r*Fr+V*f)/2-g := by
    rw [hFu]
    field_simp [hr.ne']
    ring
  have hGrel : Gr = g/r+r*Fu := by
    rw [hGr,hFu]
    field_simp [hr.ne']
    ring
  have hTemporal : Vu - κ*V = c.gamma/2*g*(g-V*f) := E.temporalConstraint hχ hz hp' hr
  have hRate : angularSliceDeriv Q p = QRate := by
    dsimp only [y,m,D,α,h,W,P₀] at hFirst
    dsimp only [QRate,D,α,h,W,P₀]
    linear_combination (norm := skip) (c.gamma/a)*hFirst + c.gamma*Z p*hScalar
    field_simp [hγ,ha₀,hr.ne']
    ring_nf
    rw [hA]
    field_simp [hγ]
    ring
  refine ⟨hRate,?_,?_⟩
  · have hSum := ((seedMaster_orbitSliceU hQbase).add
      ((seedMaster_orbitSliceU hℓ).const_mul (r^2))).deriv
    change angularSliceDeriv Q p = angularSliceDeriv (seedMasterReducedQ E U) p +
      r^2*angularSliceDeriv ℓ p at hSum
    rw [← hRate,hSum,add_sub_cancel_right]
  · dsimp only [y,m,D,α,h,W,P₀] at hSecond
    dsimp only [D,α,h,W,P₀]
    linear_combination (norm := skip) (-c.gamma/2)*hSecond - (c.gamma/2*Z p*f)*hTemporal +
      (c.gamma/2*Z p*(V/r))*hGrel
    field_simp [hγ,hr.ne']
    ring

end QG.Scalar.Laboratory
