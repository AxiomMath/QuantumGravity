import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotentialBase

/-! Signed smooth remainder for the curved dipole potential. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The right-hand side of III `char-lowpot` for the dipole, plus `12k/r²`,
extends jointly smoothly through the vertices of the signed low-mode chart. -/
theorem SeedMasterLowChart.seedMaster_dipolePotentialRemainder
    {P : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart P)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let g := monopoleG P
    let F := radialSliceDeriv P.fields.φ
    let φu := angularSliceDeriv P.fields.φ
    let D := monopoleD P
    let w := seedMasterDipolePivot P
    let logPivot (q : QuotientPoint) := radialSliceDeriv w q / w q
    let T (q : QuotientPoint) := c.gamma * g q * F q / 2 -
      angularSliceDeriv P.fields.k q / P.fields.k q
    ∃ R : QuotientPoint → ℝ, ContDiffOn ℝ ∞ R (L.U ×ˢ L.I) ∧
      ∀ p ∈ L.positive, (seedHighPolarK P 2 p 1 1 +
        c.gamma * (radialSliceDeriv (fun q => g q * F q) p + φu p * F p) +
        2 * radialSliceDeriv (fun q => D q * logPivot q) p -
        4 * angularSliceDeriv logPivot p - 4 * radialSliceDeriv T p) +
        12 * P.fields.k p / p.2^2 = R p := by
  intro g F φu D w logPivot T
  obtain ⟨base,hBase,hBaseEq⟩ := P.seedMaster_dipoleBasePotentialRemainder hχ hz
  obtain ⟨k₂,d₂,_,hk₂,hd₂,_,hFactors⟩ := P.seedMaster_speedJets hχ hz
  let D₀ (q : QuotientPoint) := 1 + q.2^2 * d₂ q
  let slope (q : QuotientPoint) := radialSliceDeriv L.W₀ q / L.W₀ q
  -- On the positive chart, `D * logPivot = 5/r + S`.
  let S (q : QuotientPoint) := 5 * q.2 * d₂ q + D₀ q * slope q
  let R (q : QuotientPoint) := base q +
    c.gamma * (radialSliceDeriv (fun p => g p * F p) q + φu q * F q) +
    2 * radialSliceDeriv S q - 4 * angularSliceDeriv slope q - 4 * radialSliceDeriv T q + 10 * k₂ q
  have hOpen := L.open_u.prod L.open_i
  have hRawOpen := P.open_u.prod P.open_s
  have hPositive : IsOpen L.positive := L.open_u.prod (L.open_i.inter isOpen_Ioi)
  have hInside {q : QuotientPoint} (hq : q ∈ L.positive) : q ∈ L.U ×ˢ L.I := ⟨hq.1,hq.2.1⟩
  have hWne (q : QuotientPoint) (hq : q ∈ L.U ×ˢ L.I) : L.W₀ q ≠ 0 := (L.point q hq).1
  have hSlope : ContDiffOn ℝ ∞ slope (L.U ×ˢ L.I) :=
    (seedUpper_sliceSmooth hOpen L.smooth).2.div L.smooth hWne
  have hD₀ : ContDiffOn ℝ ∞ D₀ (L.U ×ˢ L.I) :=
    contDiffOn_const.add ((contDiffOn_snd.pow 2).mul (hd₂.mono L.sub))
  have hS : ContDiffOn ℝ ∞ S (L.U ×ˢ L.I) :=
    ((((contDiffOn_const (c := (5 : ℝ))).mul contDiffOn_snd).mul (hd₂.mono L.sub)).add
      (hD₀.mul hSlope))
  obtain ⟨hφu,hF⟩ := seedUpper_sliceSmooth hOpen (P.fields.smooth.2.2.mono L.sub)
  have hg : ContDiffOn ℝ ∞ g (L.U ×ˢ L.I) := contDiffOn_snd.mul hφu
  have hgF := hg.mul hF
  have hT : ContDiffOn ℝ ∞ T (L.U ×ˢ L.I) := by
    have hku := ((seedUpper_sliceSmooth hRawOpen P.fields.smooth.1).1).mono L.sub
    have hDiv := hku.div (P.fields.smooth.1.mono L.sub) (fun q hq => (P.fields.k_pos q (L.sub hq)).ne')
    have hScalar : ContDiffOn ℝ ∞ (fun q : QuotientPoint => c.gamma * g q * F q / 2) (L.U ×ˢ L.I) := by
      refine ((contDiffOn_const (c := c.gamma / 2)).mul hgF).congr (fun q _ => ?_)
      change c.gamma * g q * F q / 2 = c.gamma / 2 * (g q * F q)
      ring
    exact hScalar.sub hDiv
  refine ⟨R,?_,?_⟩
  · have hScalar := (contDiffOn_const (c := c.gamma)).mul
      ((seedUpper_sliceSmooth hOpen hgF).2.add (hφu.mul hF))
    have hRadial := (contDiffOn_const (c := (2 : ℝ))).mul (seedUpper_sliceSmooth hOpen hS).2
    have hAngular := (contDiffOn_const (c := (4 : ℝ))).mul (seedUpper_sliceSmooth hOpen hSlope).1
    have hTemporal := (contDiffOn_const (c := (4 : ℝ))).mul (seedUpper_sliceSmooth hOpen hT).2
    have hSpeed := (contDiffOn_const (c := (10 : ℝ))).mul (hk₂.mono L.sub)
    exact (((((hBase.mono L.sub).add hScalar).add hRadial).sub hAngular).sub hTemporal).add hSpeed
  have hW {q : QuotientPoint} (hq : q ∈ L.positive) : w q = q.2^5 * L.W₀ q :=
    ((L.point q (hInside hq)).2.2.2 hq.2.2).1
  have hLog {q : QuotientPoint} (hq : q ∈ L.positive) : logPivot q = 5 / q.2 + slope q := by
    have hr : 0 < q.2 := hq.2.2
    have hNear : ∀ᶠ r in 𝓝 q.2, (q.1,r) ∈ L.positive :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hPositive.mem_nhds hq)
    have hEq : (fun r => w (q.1,r)) =ᶠ[𝓝 q.2] fun r => r^5 * L.W₀ (q.1,r) :=
      hNear.mono fun _ h => hW h
    have hJet := seedUpper_sliceR ((L.smooth.contDiffAt (hOpen.mem_nhds (hInside hq))).differentiableAt (by simp))
    have hW' : radialSliceDeriv w q = 5 * q.2^4 * L.W₀ q + q.2^5 * radialSliceDeriv L.W₀ q := by
      change deriv (fun r => w (q.1,r)) q.2 = _
      rw [hEq.deriv_eq]
      simpa using (((hasDerivAt_id' q.2).pow 5).fun_mul hJet).deriv
    change radialSliceDeriv w q / w q = 5 / q.2 + slope q
    rw [hW',hW hq]
    dsimp only [slope]
    field_simp [hr.ne',hWne q (hInside hq)]
  have hProduct {q : QuotientPoint} (hq : q ∈ L.positive) : D q * logPivot q = 5 / q.2 + S q := by
    have hr : 0 < q.2 := hq.2.2
    have hD : D q = D₀ q := by
      change P.fields.V q / q.2 = 1 + q.2^2 * d₂ q
      rw [(hFactors q (L.sub (hInside hq))).2.1]
      field_simp [hr.ne']
    rw [hD,hLog hq]
    dsimp only [D₀,S]
    field_simp [hr.ne']
    ring
  intro p hp
  have hr : 0 < p.2 := hp.2.2
  have hRadial : radialSliceDeriv (fun q => D q * logPivot q) p =
      -5 / p.2^2 + radialSliceDeriv S p := by
    have hNear : ∀ᶠ r in 𝓝 p.2, (p.1,r) ∈ L.positive :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hPositive.mem_nhds hp)
    have hEq : (fun r => D (p.1,r) * logPivot (p.1,r)) =ᶠ[𝓝 p.2] fun r => 5 / r + S (p.1,r) :=
      hNear.mono fun _ h => hProduct h
    have hJet := seedUpper_sliceR ((hS.contDiffAt (hOpen.mem_nhds (hInside hp))).differentiableAt (by simp))
    have hPole := (hasDerivAt_const p.2 (5 : ℝ)).fun_div (hasDerivAt_id' p.2) hr.ne'
    change deriv (fun r => D (p.1,r) * logPivot (p.1,r)) p.2 = _
    rw [hEq.deriv_eq]
    simpa only [zero_mul,mul_one,zero_sub] using (hPole.fun_add hJet).deriv
  have hAngular : angularSliceDeriv logPivot p = angularSliceDeriv slope p := by
    have hNear := L.open_u.eventually_mem hp.1
    have hEq : (fun u => logPivot (u,p.2)) =ᶠ[𝓝 p.1] fun u => 5 / p.2 + slope (u,p.2) :=
      hNear.mono fun _ hu => hLog ⟨hu,hp.2⟩
    have hJet := seedUpper_sliceU ((hSlope.contDiffAt (hOpen.mem_nhds (hInside hp))).differentiableAt (by simp))
    change deriv (fun u => logPivot (u,p.2)) p.1 = _
    rw [hEq.deriv_eq]
    exact (hJet.const_add (5 / p.2)).deriv
  have hSpeed : 10 * P.fields.k p / p.2^2 - 10 / p.2^2 = 10 * k₂ p := by
    rw [(hFactors p (L.sub (hInside hp))).1]
    field_simp [hr.ne']
    ring
  dsimp only [R]
  rw [hRadial,hAngular,← hBaseEq p (L.patch hχ hz hp),← hSpeed]
  ring

end QG.Scalar.Laboratory
