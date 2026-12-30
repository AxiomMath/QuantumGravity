import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTimeJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciTime
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackBianchi
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportChart

/-! The trace-reversed time equation with the harmonic chart jets substituted. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular)
open QG.Scalar.Geometry.Gauge (ricci_eq_scalarDyad_of_fieldEq)
open QG.Scalar.Geometry.ADM (scalarDyad)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open QG.Scalar.Laboratory

open private base pole_coords slopeR slopeU from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_directions
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedMaster_arealBackground from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackBianchi
open private angularSliceDeriv angularSliceDeriv_eq radialSliceDeriv radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem separatedAngularTrace {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p) :
    let t (q : Four) := g (base q) * f q
    d4 (d4 t 2) 2 p + d4 (d4 t 3) 3 p =
      g (base p) * (d4 (d4 f 2) 2 p + d4 (d4 f 3) 3 p) := by
  intro t
  rw [seedMasterChart_d4d4_sep hg hf, seedMasterChart_d4d4_sep hg hf]
  simp [flatRicci_directions, mul_add]

private theorem seedMasterBackTime_raw (v : SeedMasterAmplitude)
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) (j : ModeIndex) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {u r : ℝ} (hq : (u,r) ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt (u,r)) :
    let d := P.realize hχ hz
    let q := (u,r)
    let p := facePastArealPole u r
    let Y := seedMasterSphereScalar H j O p
    let A := if j.type = .odd then 0 else angular j
    let K (a : QuotientPoint) := -d.k a
    let E (a : QuotientPoint) := d.k a * (d.V a / a.2)
    let s := E q / K q
    let t := v.chartTime d
    let l := v.chartLapse d
    let B := v.chartShift
    let T := seedMasterBackResidual d (v.metric P H j) O p
    r^2 * (T 0 0 + s * T 0 1) = Y * (
      (-A / 2) * (2 * angularSliceDeriv B q + s * radialSliceDeriv B q -
        ((radialSliceDeriv E q + 2 * angularSliceDeriv K q) / K q) * B q) +
      angular j / 2 * (t q + s * l q) +
      r * (angularSliceDeriv t q + 2 * s * angularSliceDeriv l q) / K q +
      r * (angularSliceDeriv E q * l q - 2 * angularSliceDeriv K q * (t q + 2 * s * l q)) / (K q)^2 +
      r^2 * ((t q + s * l q) / K q) *
        (c.gamma / 2 * angularSliceDeriv d.φ q * radialSliceDeriv d.φ q) -
      r^2 * (c.gamma / 2) *
        (2 * angularSliceDeriv d.φ q * angularSliceDeriv v.scalar q +
          s * (angularSliceDeriv d.φ q * radialSliceDeriv v.scalar q +
            radialSliceDeriv d.φ q * angularSliceDeriv v.scalar q))) := by
  intro d q p Y A K E s t l B T
  let F := seedMasterSphereVector H j O
  let y := seedMasterSphereScalar H j O
  let mT (z : Four) := t (base z) * y z
  let mL (z : Four) := l (base z) * y z
  let mA (z : Four) := B (base z) * F 2 z
  let mB (z : Four) := B (base z) * F 3 z
  let mC (z : Four) := v.chartShear (base z) * seedMasterSphereTensor H j O 2 2 z
  let mS (z : Four) := v.chartShear (base z) * seedMasterSphereTensor H j O 2 3 z
  let ψ (z : Four) := v.scalar (base z) * y z
  let Φ := d.φ ∘ base
  have hb : base p = q := (pole_coords u r).1
  have hp : base p ∈ d.patch := hb.symm ▸ hq
  have hr : r ≠ 0 := (d.chart.2.2.2 _ hq).2.1.ne'
  have hk : K q ≠ 0 := neg_ne_zero.mpr (d.chart.2.2.2 _ hq).1.ne'
  obtain ⟨hK₀, hE₀, _, hDet⟩ := P.seedMasterChart_background hχ hz hp
  have hK : ContDiffAt ℝ 2 K q := hb ▸ hK₀
  have hE : ContDiffAt ℝ 2 E q := hb ▸ hE₀
  obtain ⟨ht, hl, hB, _⟩ := v.chart_coefficients_smooth P hχ hz hq hv
  obtain ⟨hm, hResidual⟩ := v.metric_chart_residual P hχ hz H j O hp (hb.symm ▸ hv)
  have hm' : ContDiffAt ℝ 2 (flatBondiVariation mT mL mA mB mC mS) p := hm
  have ht' : ContDiffAt ℝ 2 t (base p) := hb.symm ▸ ht
  have hl' : ContDiffAt ℝ 2 l (base p) := hb.symm ▸ hl
  have hB' : ContDiffAt ℝ 2 B (base p) := hb.symm ▸ hB
  have hy : ContDiffAt ℝ 2 y p :=
    (seedMasterSphereScalar_contDiff H j O).contDiffAt.of_le (by norm_num)
  obtain ⟨hF2, hF3⟩ := seedMasterSphereVector_contDiffAt H j O p
  have hFdiv : d4 (F 2) 2 p + d4 (F 3) 3 p = -4 * A * Y := by
    have he := seedMasterSphere_vector_div_atPole H j O u r
    by_cases hj : j.type = .odd <;> simpa [A, Y, hj] using he
  have hShiftR2 := seedMasterBackRadial_separatedJets hB' hF2 (fun i => by
    obtain ⟨h, hr, _⟩ := seedMasterSphereVector_baseJets H j O 2 p (.inr rfl) i
    exact ⟨h, hr⟩)
  have hShiftR3 := seedMasterBackRadial_separatedJets hB' hF3 (fun i => by
    obtain ⟨h, hr, _⟩ := seedMasterSphereVector_baseJets H j O 3 p (.inr rfl) i
    exact ⟨h, hr⟩)
  have hShift₀ : d4 mA 2 p + d4 mB 3 p = B q * (-4 * A * Y) := by
    rw [(hShiftR2.2.2 2 (.inl rfl)).1, (hShiftR3.2.2 3 (.inr rfl)).1, ← mul_add, hFdiv, hb]
  have hShiftᵣ : d4 (d4 mA 1) 2 p + d4 (d4 mB 1) 3 p =
      radialSliceDeriv B q * (-4 * A * Y) := by
    rw [(hShiftR2.2.2 2 (.inl rfl)).2.1, (hShiftR3.2.2 3 (.inr rfl)).2.1, ← mul_add, hFdiv, hb]
  have hShiftᵤ : d4 (d4 mA 0) 2 p + d4 (d4 mB 0) 3 p =
      angularSliceDeriv B q * (-4 * A * Y) := by
    have h2 := seedMasterBackTime_separatedJets hB' hF2
      (fun i => ⟨(seedMasterSphereVector_baseJets H j O 2 p (.inl rfl) i).1, (seedMasterSphereVector_baseJets H j O 2 p (.inl rfl) i).2.1⟩)
    have h3 := seedMasterBackTime_separatedJets hB' hF3
      (fun i => ⟨(seedMasterSphereVector_baseJets H j O 3 p (.inl rfl) i).1, (seedMasterSphereVector_baseJets H j O 3 p (.inl rfl) i).2.1⟩)
    rw [h2.2 2 (.inl rfl), h3.2 3 (.inr rfl), ← mul_add, hFdiv, hb]
  have hTlap : d4 (d4 mT 2) 2 p + d4 (d4 mT 3) 3 p = t q * (-4 * angular j * Y) := by
    rw [separatedAngularTrace ht' hy, seedMasterSphere_laplacian_atPole H j O u r, hb]
  have hLlap : d4 (d4 mL 2) 2 p + d4 (d4 mL 3) 3 p = l q * (-4 * angular j * Y) := by
    rw [separatedAngularTrace hl' hy, seedMasterSphere_laplacian_atPole H j O u r, hb]
  have hTime₀ {g : QuotientPoint → ℝ} (hg : ContDiffAt ℝ 2 g (base p)) :
      d4 (fun z => g (base z) * y z) 0 p = angularSliceDeriv g q * Y := by
    rw [(seedMasterBackTime_separatedJets hg hy
      (fun i => ⟨(seedMasterSphereScalar_baseJets H j O p (.inl rfl) i).1, (seedMasterSphereScalar_baseJets H j O p (.inl rfl) i).2.1⟩)).1, hb]
  have hψInf : ContDiffAt ℝ ∞ v.scalar (base p) := hb.symm ▸ hv.2.1
  have hψsmooth : ContDiffAt ℝ 2 v.scalar (base p) := hψInf.of_le (by simp)
  have hψᵣ : d4 ψ 1 p = radialSliceDeriv v.scalar q * Y := by
    rw [(seedMasterBackRadial_separatedJets hψsmooth hy
      (fun i => ⟨(seedMasterSphereScalar_baseJets H j O p (.inr rfl) i).1, (seedMasterSphereScalar_baseJets H j O p (.inr rfl) i).2.1⟩)).1, hb]
  have hφ : DifferentiableAt ℝ d.φ (base p) :=
    ((d.chart.2.2.1 1).2.2.contDiffAt (d.chart.1.mem_nhds hp)).differentiableAt_one
  have hΦ₀ : d4 Φ 0 p = angularSliceDeriv d.φ q := by
    rw [show Φ = (fun z => d.φ (base z)) from rfl, seedMasterChart_base_d4 hφ,
      show flatRicci_directions 0 = (1,0) from rfl, ← angularSliceDeriv_eq hφ, hb]
  have hΦ₁ : d4 Φ 1 p = radialSliceDeriv d.φ q := by
    rw [show Φ = (fun z => d.φ (base z)) from rfl, seedMasterChart_base_d4 hφ,
      show flatRicci_directions 1 = (0,1) from rfl, ← radialSliceDeriv_eq hφ, hb]
  obtain ⟨_, _, hSym, _, hField⟩ := seedMaster_arealBackground P hχ hz
  have hRicBg : ricci (seedRicciArealMetric d) p 0 1 =
      c.gamma / 2 * angularSliceDeriv d.φ q * radialSliceDeriv d.φ q := by
    have hRic := (ricci_eq_scalarDyad_of_fieldEq hDet (hSym p hp) (hField p hp)).1
    change ricci (seedRicciArealMetric d) p = (c.gamma / 2) • scalarDyad Φ p at hRic
    rw [hRic]
    simp only [Matrix.smul_apply, scalarDyad, Matrix.of_apply, smul_eq_mul, hΦ₀, hΦ₁, mul_assoc]
  have hEu : slopeU E p = angularSliceDeriv E q := by
    rw [slopeU, ← angularSliceDeriv_eq (hE₀.differentiableAt two_ne_zero), hb]
  have hEr : slopeR E p = radialSliceDeriv E q := by
    rw [slopeR, ← radialSliceDeriv_eq (hE₀.differentiableAt two_ne_zero), hb]
  have hKu : slopeU K p = angularSliceDeriv K q := by
    rw [slopeU, ← angularSliceDeriv_eq (hK₀.differentiableAt two_ne_zero), hb]
  let R := ricciVariation (seedRicciArealMetric d) (flatBondiVariation mT mL mA mB mC mS) p
  have hRic := seedMaster_backRicciTime_of_chart mT mL mA mB mC mS u r hr hk hK hE hm'
  change R 0 0 + s * R 0 1 -
    ((mT p + s * mL p) / K q) * ricci (seedRicciArealMetric d) p 0 1 = _ at hRic
  rw [hShiftᵤ, hShiftᵣ, hShift₀, hTlap, hLlap, hTime₀ ht', hTime₀ hl',
    hRicBg, hEu, hEr, hKu] at hRic
  have hT₀ : mT p = t q * Y := by simp only [mT, hb, y, Y]
  have hL₀ : mL p = l q * Y := by simp only [mL, hb, y, Y]
  rw [hT₀, hL₀] at hRic
  change _ =
    (2*(angularSliceDeriv B q * (-4*A*Y)) + s*(radialSliceDeriv B q * (-4*A*Y)) -
      ((radialSliceDeriv E q + 2*angularSliceDeriv K q)/K q)*(B q * (-4*A*Y)) -
      t q * (-4*angular j*Y) - s*(l q * (-4*angular j*Y)))/(8*r^2) +
    (angularSliceDeriv t q * Y + 2*s*(angularSliceDeriv l q * Y))/(K q*r) +
    (angularSliceDeriv E q * (l q * Y) -
      2*angularSliceDeriv K q*(t q * Y + 2*s*(l q * Y)))/((K q)^2*r) at hRic
  have hEntry (i j : Index) : T i j =
      R i j - c.gamma / 2 * (d4 ψ i p * d4 Φ j p + d4 Φ i p * d4 ψ j p) := hResidual i j
  rw [hEntry 0 0, hEntry 0 1, hΦ₀, hΦ₁, hTime₀ hψsmooth, hψᵣ]
  linear_combination (norm := skip) r^2 * hRic
  field_simp [hk, hr]
  ring

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
