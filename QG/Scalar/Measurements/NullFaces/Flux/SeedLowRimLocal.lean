import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal

/-! The normalized local momentum equation in degrees zero and one. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular polarA movePoints)
open QG.Canonical.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedProjectedMomentum_background from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMoment
open private seedPolarMomentum_unique from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem lowRim_polarA_zero (j : ModeIndex) (hj : j.degree < 2) :
    polarA c (angular j) = 0 := by
  have h : j.degree = 0 ∨ j.degree = 1 := by omega
  rcases h with h | h <;> norm_num [polarA, angular, h]

theorem SeedDiamondRawInputs.signedGreen_lowProjectedMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 → ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
        HasDerivAt (seedProjectedMomentum D H j v)
          ((2 : ℝ) • (polarB D (angular j) r).transpose.mulVec (deriv (rawEven D H v j) r) -
            (polarJ D r).transpose.mulVec (seedProjectedMomentum D H j v r)) r := by
  intro D J R A hR hA ξ v hGauge hBondi H j hj r hr
  let a := angular j
  let ell := seedProjectedLapse D H j v.1
  let U := seedProjectedShift D H j v.1
  let w := seedProjectedClock D H j v.1
  let ψ := seedProjectedScalar D H j v.2
  let Y := rawEven D H v j
  let Z (s : ℝ) := Y s 1
  let V (s : ℝ) := D.V (0,s)
  let k (s : ℝ) := D.k (0,s)
  let Q (s : ℝ) := s^4 * deriv U s / k s
  let N := seedProjectedMomentum D H j v
  have hA₀ : polarA c a = 0 := lowRim_polarA_zero j hj
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hp := D.chart.2.1 hr
  have hk : k r ≠ 0 := (D.chart.2.2.2 (0,r) hp).1.ne'
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hU : DifferentiableAt ℝ U r :=
    seedSphere_shift_differentiableAt D H j v.1 hr.1.ne' (fun n =>
      (seedSphere_fields_contDiffAt D v.1 (p := ((0,r),n.val)) hp
        (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).1
        (P.seedSphere_V_contDiffAt hχ hz (0,r) hp 1)).2.2)
  have hψ := seedSphere_readScalar_hasDerivAt H j (F := seedSphereScalar D v.2) (r := r)
    (fun n => seedSphere_scalar_contDiffAt D v.2 (p := ((0,r),n.val)) hp
      (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).2.1)
  change HasDerivAt ψ _ r at hψ
  have hZ : HasDerivAt Z (ψ r + r*deriv ψ r) r := by
    change HasDerivAt (fun s => s * ψ s) _ r
    simpa only [one_mul] using (hasDerivAt_id' r).fun_mul hψ.differentiableAt.hasDerivAt
  have hY : HasDerivAt Y ![0,ψ r + r*deriv ψ r] r := by
    apply hasDerivAt_pi.mpr
    rw [Fin.forall_fin_two]
    refine ⟨?_,hZ⟩
    have hX : (fun s => Y s 0) = 0 := by
      funext s
      simp [Y,rawEven,show polarA c (angular j) = 0 from hA₀]
    rw [hX]
    exact hasDerivAt_const r 0
  have hL := P.signedGreen_projectedRadial hχ hz hR hA hGauge hBondi H j hr
  change HasDerivAt ell (c.gamma/2*r*φr D r*deriv ψ r) r at hL
  have hClock := P.signedGreen_projectedClock hχ hz hR hA hGauge hBondi H j hr
  change HasDerivAt w (((2+a)*k r*ell r + k r*(c.gamma*polarA c a*(Y r 0/r)) -
    a*deriv (fun s => s^4*U s) r/r^2)/2) r at hClock
  simp only [hA₀,zero_mul,mul_zero,add_zero] at hClock
  have hFlux : deriv (fun s => s^4*U s) r = 4*r^3*U r+r^4*deriv U r := by
    simpa using (((hasDerivAt_id' r).fun_pow 4).fun_mul hU.hasDerivAt).deriv
  have hV : HasDerivAt V (k r) r :=
    P.fields.radialEinstein (0,r) ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr)⟩ hr.1
  have hP₀ := seedProjectedMomentum_background P hχ hz hr
  have hFirst : HasDerivAt (fun s => N s 0)
      (a*r^2*φr D r*(ψ r+r*deriv ψ r)) r := by
    by_cases h : j.degree = 0
    · have ha : a = 0 := by simp [a,angular,h]
      have hN : (fun s => N s 0) = 0 := by
        funext s
        change a/c.gamma * (Q s+s^2*ell s)+polarA c a*s*Y s 0 = 0
        simp [ha,polarA]
      simp [ha,hN]
    have hd : j.degree = 1 := by omega
    have ha : 0 < angular j := by norm_num [angular,hd]
    have hMix := P.signedGreen_projectedMixed hχ hz hR hA hGauge hBondi H j hr ha
    change HasDerivAt Q
      (r^2*deriv ell r - 2*r*ell r + r^2*(c.gamma*polarA c a/a)*
        deriv (fun s => Y s 0/s) r + c.gamma*r^2*φr D r*ψ r) r at hMix
    simp only [hA₀,mul_zero,zero_div,zero_mul,add_zero] at hMix
    have h := (hMix.add (((hasDerivAt_id' r).fun_pow 2).fun_mul hL)).const_mul (a/c.gamma)
    have hN : (fun s => N s 0) = fun s => a/c.gamma*(Q s+s^2*ell s) := by
      funext s
      change a/c.gamma*(Q s+s^2*ell s) + polarA c a*s*Y s 0 = _
      rw [hA₀,zero_mul,zero_mul,add_zero]
    rw [hN]
    refine h.congr_deriv ?_
    rw [hL.deriv]
    field_simp [hγ]
    ring
  have hResidual : HasDerivAt (fun s => w s+a*s^2*U s - V s*ell s)
      (c.gamma*k r*(N r 0)/(2*r^2) - V r*(c.gamma/2*r*φr D r*deriv ψ r)) r := by
    have h := (hClock.add ((((hasDerivAt_id' r).fun_pow 2).const_mul a).mul
      hU.hasDerivAt)).sub (hV.mul hL)
    apply h.congr_deriv
    rw [hFlux]
    change _ = c.gamma*k r*(a/c.gamma*(Q r+r^2*ell r)+polarA c a*r*Y r 0)/(2*r^2) -
      V r*(c.gamma/2*r*φr D r*deriv ψ r)
    unfold Q
    rw [hA₀]
    field_simp [hr.1.ne',hk,hγ]
    ring
  have hSecond : HasDerivAt (fun s => N s 1)
      (2*r*φu D r*(ψ r+r*deriv ψ r) - k r/r^2*N r 0) r := by
    have h := (hP₀.mul hZ).sub (hResidual.const_mul (2/c.gamma))
    apply h.congr_deriv
    change V r*φr D r/r*(r*ψ r) + (2*r*φu D r-V r*φr D r)*(ψ r+r*deriv ψ r) -
      (2/c.gamma)*(c.gamma*k r*(N r 0)/(2*r^2) -
        V r*(c.gamma/2*r*φr D r*deriv ψ r)) = _
    field_simp [hr.1.ne',hγ]
    ring
  rw [hY.deriv]
  apply hasDerivAt_pi.mpr
  rw [Fin.forall_fin_two]
  constructor
  · refine hFirst.congr_deriv ?_
    simp [polarB,polarC,polarG,polarJ,a]
    ring
  · refine hSecond.congr_deriv ?_
    simp [polarB,polarC,polarG,polarJ,k]
    ring

/-- The ordinary local reads agree with the normalized primitive also in
both low sectors, even though the monopole has no mixed constraint. -/
theorem SeedDiamondRawInputs.signedGreen_lowMomentum_eq_primitive
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∀ {Y : ℝ → Duo}, (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j) →
        EqOn (seedProjectedMomentum D H j v) (seedPolarMomentum D (angular j) Y) (Ioc 0 D.rim) := by
  intro D J R A hR hA ξ v hGauge hBondi H j hj Y hY hAgree
  obtain ⟨hN0,hN⟩ := P.projectedMomentum_vertex hχ hz hGauge H j
    (hY 0 ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt (fun r hr => (hAgree r hr).eq_of_nhds)
  obtain ⟨_,_,hM0,hM,hMd⟩ := P.physicalPolarMomentum hχ hz (angular j) Y hY
  refine seedPolarMomentum_unique (Y := rawEven D H v j) (hN0.trans hM0.symm) hN hM
    (fun r hr => P.signedGreen_lowProjectedMomentum hχ hz hR hA hGauge hBondi H j hj hr) ?_
  intro r hr
  rw [← (hAgree r hr).deriv_eq]
  exact hMd r hr

end QG.Scalar.Laboratory
