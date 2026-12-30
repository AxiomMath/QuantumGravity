import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! Forward monopole reduction and radial transport of its defect. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG monopoleD monopoleS monopoleD₁ monopoleK monopoleN
  seedMonopole_coefficientsSmooth seedMonopole_logSlope seedMonopole_gaugeWave seedMonopole_potential_eq
  from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_angular_smooth from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scalar orbit defect whose radial integration constant is fixed at the vertex. -/
def seedMasterMonopoleDefect (P : SeedDiamondRawInputs e z τ b)
    (H n ℓ : QuotientPoint → ℝ) (q : QuotientPoint) : ℝ :=
  let g := monopoleG P
  let t := fun a => n a / (g a)^2
  let T := fun a => H a - g a * t a
  (g q)^2 * (ℓ q - angularSliceDeriv t q - monopoleS P q * t q) -
    monopoleD P q * g q * radialSliceDeriv T q - seedMonopoleC₁ P q * T q

/-- The monopole moment equations preserve the orbit defect along the
radial direction. Its vanishing gives the lapse and master wave equations. -/
theorem SeedDiamondRawInputs.seedMaster_monopoleOrbit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H n ℓ : QuotientPoint → ℝ) :
    let D := P.realize hχ hz
    let g := monopoleG P
    let D₀ := monopoleD P
    let S := monopoleS P
    let C := seedMonopoleC₁ P
    let t := fun q => n q / (g q)^2
    let T := fun q => H q - g q * t q
    (∀ q ∈ D.patch, ContDiffAt ℝ 2 H q ∧ ContDiffAt ℝ 2 n q ∧ ContDiffAt ℝ 2 ℓ q ∧
      2 * radialSliceDeriv (angularSliceDeriv H) q =
        radialSliceDeriv (fun a => D₀ a * radialSliceDeriv H a) q +
        monopoleK P q * H q + monopoleN P q * n q + 2 * radialSliceDeriv g q * ℓ q ∧
      radialSliceDeriv ℓ q = monopoleD₁ P q * (radialSliceDeriv H q - H q / q.2) ∧
      radialSliceDeriv n q = 2 * g q * radialSliceDeriv H q) →
    ∀ {p : QuotientPoint}, p ∈ D.patch → g p ≠ 0 →
      ContDiffAt ℝ 2 t p ∧ ContDiffAt ℝ 2 T p ∧
      radialSliceDeriv t p = -2 * radialSliceDeriv T p / g p ∧
      HasDerivAt (fun s => seedMasterMonopoleDefect P H n ℓ (p.1,s)) 0 p.2 ∧
      (seedMasterMonopoleDefect P H n ℓ p = 0 →
        ℓ p = angularSliceDeriv t p + S p * t p +
          D₀ p * radialSliceDeriv T p / g p + C p * T p / (g p)^2 ∧
        2 * radialSliceDeriv (angularSliceDeriv T) p =
          radialSliceDeriv (fun a => D₀ a * radialSliceDeriv T a) p +
          seedMonopolePotential P p * T p) := by
  intro D g D₀ S C t T hRows p hp hg
  let gr := radialSliceDeriv g
  let gu := angularSliceDeriv g
  let Tr := radialSliceDeriv T
  let Tu := angularSliceDeriv Tr
  let d := monopoleD₁ P
  let K := monopoleK P
  let N := monopoleN P
  let B (q : QuotientPoint) := D₀ q * Tr q
  let Bgr (q : QuotientPoint) := D₀ q * gr q
  let L (q : QuotientPoint) := ℓ q - angularSliceDeriv t q - S q * t q
  have hOpen := D.chart.1
  obtain ⟨hD₀,hgS,_⟩ := seedMonopole_coefficientsSmooth P
  have hD₂ : ContDiffAt ℝ 2 D₀ p := (contDiffOn_infty.mp hD₀ 2).contDiffAt (hOpen.mem_nhds hp)
  have hg₂ (q : QuotientPoint) (hq : q ∈ D.patch) : ContDiffAt ℝ 2 g q :=
    (contDiffOn_infty.mp hgS 2).contDiffAt (hOpen.mem_nhds hq)
  have hNonzeroNear (q : QuotientPoint) (hq : q ∈ D.patch) (hqg : g q ≠ 0) :
      ∀ᶠ a in 𝓝 q, a ∈ D.patch ∧ g a ≠ 0 := by
    have hPatchNear : ∀ᶠ a in 𝓝 q, a ∈ D.patch := hOpen.mem_nhds hq
    have hNZ : IsOpen {y : ℝ | y ≠ 0} := isOpen_ne
    have hGNear : ∀ᶠ a in 𝓝 q, g a ≠ 0 :=
      (hg₂ q hq).continuousAt.tendsto (hNZ.mem_nhds hqg)
    exact hPatchNear.and hGNear
  have ht₂ (q : QuotientPoint) (hq : q ∈ D.patch) (hqg : g q ≠ 0) : ContDiffAt ℝ 2 t q :=
    (hRows q hq).2.1.div ((hg₂ q hq).pow 2) (pow_ne_zero 2 hqg)
  have hT₂ : ContDiffAt ℝ 2 T p := (hRows p hp).1.sub ((hg₂ p hp).mul (ht₂ p hp hg))
  have hHAt (q : QuotientPoint) : H q = T q + g q * t q := by
    change H q = H q - g q * t q + g q * t q
    ring
  have hnAt (q : QuotientPoint) (hqg : g q ≠ 0) : n q = (g q)^2 * t q := by
    change n q = (g q)^2 * (n q / (g q)^2)
    field_simp [hqg]
  have hJets (q : QuotientPoint) (hq : q ∈ D.patch) (hqg : g q ≠ 0) :
      radialSliceDeriv t q = -2 * Tr q / g q ∧
      radialSliceDeriv H q = -Tr q + gr q * t q := by
    obtain ⟨hH,_,_,_,_,hMom⟩ := hRows q hq
    have hHr := seedUpper_sliceR (hH.differentiableAt two_ne_zero)
    have hgr := seedUpper_sliceR ((hg₂ q hq).differentiableAt two_ne_zero)
    have htr := seedUpper_sliceR ((ht₂ q hq hqg).differentiableAt two_ne_zero)
    have hNGrad : (fun s => n (q.1,s)) =ᶠ[𝓝 q.2] fun s => (g (q.1,s))^2 * t (q.1,s) :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hNonzeroNear q hq hqg)).mono
        fun s hs => hnAt (q.1,s) hs.2
    have hN' := (((hgr.pow 2).fun_mul htr).congr_of_eventuallyEq hNGrad).deriv
    have hT' := (hHr.fun_sub (hgr.fun_mul htr)).deriv
    norm_num [Pi.pow_apply] at hN'
    change radialSliceDeriv n q =
      2 * g q * gr q * t q + (g q)^2 * radialSliceDeriv t q at hN'
    change Tr q = radialSliceDeriv H q - (gr q * t q + g q * radialSliceDeriv t q) at hT'
    have hProd : g q * radialSliceDeriv t q = 2 * (radialSliceDeriv H q - gr q * t q) := by
      apply mul_left_cancel₀ hqg
      linear_combination hMom - hN'
    constructor
    · apply (eq_div_iff hqg).2
      linear_combination 2 * hT' - hProd
    · linear_combination hT' - hProd
  obtain ⟨hH₂,_,hℓ₂,hWave,hLapse,_⟩ := hRows p hp
  have hGerm := hNonzeroNear p hp hg
  have huNear := (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hGerm
  have hrNear := (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hGerm
  have hpChart : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := (D.chart.2.2.2 p hp).2.1
  have hTr₁ := radialSliceDeriv_contDiffAt (m := 1) hT₂
  have hgr₁ := radialSliceDeriv_contDiffAt (m := 1) (hg₂ p hp)
  have hD₀d := hD₂.differentiableAt two_ne_zero
  have ht₀ := (ht₂ p hp hg).differentiableAt two_ne_zero
  have hg₀ := (hg₂ p hp).differentiableAt two_ne_zero
  have hgu := seedUpper_sliceU hg₀
  have hgr := seedUpper_sliceR hg₀
  have htu := seedUpper_sliceU ht₀
  have htr := (seedUpper_sliceR ht₀).congr_deriv (hJets p hp hg).1
  have hTru := seedUpper_sliceU hTr₁.differentiableAt_one
  have hB' := seedUpper_sliceR (show DifferentiableAt ℝ B p from
    hD₀d.mul hTr₁.differentiableAt_one)
  have hBgr' := seedUpper_sliceR (show DifferentiableAt ℝ Bgr p from
    hD₀d.mul hgr₁.differentiableAt_one)
  have hHru : angularSliceDeriv (radialSliceDeriv H) p =
      -Tu p + (angularSliceDeriv gr p * t p + gr p * angularSliceDeriv t p) := by
    have he := huNear.mono fun u hu => (hJets (u,p.2) hu.1 hu.2).2
    have hgru := seedUpper_sliceU hgr₁.differentiableAt_one
    exact ((hTru.neg.add (hgru.mul htu)).congr_of_eventuallyEq he).deriv
  have hDHr : radialSliceDeriv (fun q => D₀ q * radialSliceDeriv H q) p =
      -radialSliceDeriv B p + (radialSliceDeriv Bgr p * t p + Bgr p * (-2 * Tr p / g p)) := by
    have he : (fun s => D₀ (p.1,s) * radialSliceDeriv H (p.1,s)) =ᶠ[𝓝 p.2]
        fun s => -B (p.1,s) + Bgr (p.1,s) * t (p.1,s) := by
      filter_upwards [hrNear] with s hs
      rw [(hJets (p.1,s) hs.1 hs.2).2]
      dsimp only [B,Bgr]
      ring
    exact ((hB'.neg.add (hBgr'.mul htr)).congr_of_eventuallyEq he).deriv
  have hGauge : 2 * angularSliceDeriv gr p = radialSliceDeriv Bgr p + K p * g p +
      N p * (g p)^2 + 2 * gr p * S p := seedMonopole_gaugeWave P hχ hz hpChart hr
  have hWaveT : 2 * Tu p = radialSliceDeriv B p - K p * T p -
      2 * gr p * L p + 2 * gr p * B p / g p := by
    rw [seedSlice_mixed hH₂,hHru,hDHr,hHAt p,hnAt p hg] at hWave
    change 2 * (-Tu p + (angularSliceDeriv gr p * t p + gr p * angularSliceDeriv t p)) =
      -radialSliceDeriv B p + (radialSliceDeriv Bgr p * t p + Bgr p * (-2 * Tr p / g p)) +
        K p * (T p + g p * t p) + N p * ((g p)^2 * t p) + 2 * gr p * ℓ p at hWave
    linear_combination (norm := (dsimp only [L,B,Bgr]; field_simp [hg]; ring))
      -hWave + t p * hGauge
  have hTur : HasDerivAt (fun s => angularSliceDeriv t (p.1,s))
      (((-2 * Tu p) * g p - (-2 * Tr p) * gu p) / (g p)^2) p.2 := by
    have he := huNear.mono fun u hu => (hJets (u,p.2) hu.1 hu.2).1
    have h := (((hTru.const_mul (-2)).fun_div hgu hg).congr_of_eventuallyEq he).deriv
    refine (seedUpper_sliceR (seedMasterReduced_angular_smooth (ht₂ p hp hg)).differentiableAt_one).congr_deriv ?_
    rw [seedSlice_mixed (ht₂ p hp hg)]
    exact h
  have hFExpr : seedMasterMonopoleDefect P H n ℓ =
      fun q => (g q)^2 * L q - B q * g q - C q * T q := by
    funext q
    change (g q)^2 * L q - D₀ q * g q * Tr q - C q * T q = _
    dsimp only [B]
    ring
  refine ⟨ht₂ p hp hg,hT₂,(hJets p hp hg).1,?_,?_⟩
  · have hSr := seedMonopole_logSlope P hχ hz hpChart hr
    have hCr := P.monopole_C₁_radial hχ hz hpChart hr
    have hT' := seedUpper_sliceR (hT₂.differentiableAt two_ne_zero)
    have hL' := ((seedUpper_sliceR (hℓ₂.differentiableAt two_ne_zero)).fun_sub hTur).fun_sub
      (hSr.fun_mul htr)
    have hC : C p = -(g p)^2 * d p - 2 * gu p + D₀ p * gr p + 2 * (S p * g p) := rfl
    rw [hFExpr]
    apply ((((hgr.pow 2).fun_mul hL').fun_sub (hB'.fun_mul hgr)).fun_sub (hCr.fun_mul hT')).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    change 2 * g p * gr p * L p + (g p)^2 *
          (radialSliceDeriv ℓ p - (((-2 * Tu p) * g p - (-2 * Tr p) * gu p) / (g p)^2) -
            (d p * (gr p - g p / p.2) * t p + S p * (-2 * Tr p / g p))) -
        (radialSliceDeriv B p * g p + B p * gr p) -
        (((g p)^2 * (-d p / p.2) - g p * K p) * T p + C p * Tr p) = 0
    rw [hLapse,(hJets p hp hg).2,hHAt p,show -2 * Tu p = -(2 * Tu p) by ring,hWaveT,hC]
    dsimp only [B]
    field_simp [hg,hr.ne']
    ring
  · intro hZero
    rw [hFExpr] at hZero
    change (g p)^2 * L p - B p * g p - C p * T p = 0 at hZero
    have hLRecovered : L p = B p / g p + C p * T p / (g p)^2 := by
      linear_combination (norm := (field_simp [hg]; ring)) hZero / (g p)^2
    refine ⟨?_,?_⟩
    · dsimp only [L,B] at hLRecovered
      linarith only [hLRecovered]
    · have hPotential : seedMonopolePotential P p = -K p - 2 * gr p * C p / (g p)^2 :=
        seedMonopole_potential_eq P hpChart hg
      rw [seedSlice_mixed hT₂]
      change 2 * Tu p = radialSliceDeriv B p + seedMonopolePotential P p * T p
      rw [hWaveT,hLRecovered,hPotential]
      ring

end QG.Scalar.Laboratory
