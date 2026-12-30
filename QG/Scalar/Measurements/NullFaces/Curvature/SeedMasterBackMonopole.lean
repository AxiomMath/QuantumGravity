import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedMonopole
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopoleOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced

/-! Physical scalar, lapse and clock equations from the tilted monopole master. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG monopoleD monopoleS monopoleD₁ monopoleMu monopoleK monopoleN
  seedMonopole_coefficientsSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_congr seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterBackMonopole_angular_congr {f g : QuotientPoint → ℝ}
    {p : QuotientPoint} (h : f =ᶠ[𝓝 p] g) :
    angularSliceDeriv f p = angularSliceDeriv g p :=
  (h.comp_tendsto
    (show Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) from
      (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq

/-- A smooth monopole master solution on the positive tilted graph determines
the original three physical equations and has vanishing orbit defect. -/
theorem seedMasterBackMonopole (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (L : SeedMasterLowChart P)
    {s R r : ℝ} (hs : 0 < s) {T : QuotientPoint → ℝ} (hT : ContDiff ℝ ∞ T)
    (hp : (s*(R-r),r) ∈ L.positive)
    (hMaster : ∀ᶠ p in 𝓝 (s*(R-r),r),
      2 * radialSliceDeriv (angularSliceDeriv T) p =
        radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p +
          seedMonopolePotential P p * T p) :
    let g := monopoleG P
    let D := monopoleD P
    let t := seedMasterTiltedPrimitive s R (fun q => -2 * radialSliceDeriv T q / g q)
    let H (q : QuotientPoint) := T q + g q * t q
    let n (q : QuotientPoint) := (g q)^2 * t q
    let ψ (q : QuotientPoint) := H q / q.2
    let ℓ (q : QuotientPoint) := angularSliceDeriv t q + monopoleS P q * t q +
      D q * radialSliceDeriv T q / g q + seedMonopoleC₁ P q * T q / (g q)^2
    let w (q : QuotientPoint) := P.fields.V q * ℓ q + c.gamma/2 *
      ((2 * g q - P.fields.V q * radialSliceDeriv P.fields.φ q) * H q - n q)
    ∃ O : Set QuotientPoint, IsOpen O ∧ (s*(R-r),r) ∈ O ∧ O ⊆ L.positive ∧
      ContDiffOn ℝ ∞ ψ O ∧ ContDiffOn ℝ ∞ ℓ O ∧ ContDiffOn ℝ ∞ w O ∧
      (∀ p ∈ O,
        seedMasterReducedWaves P 0 0 ψ 0 ℓ w p ∧
        radialSliceDeriv ℓ p = c.gamma/2 * p.2 * radialSliceDeriv P.fields.φ p *
          radialSliceDeriv ψ p ∧
        radialSliceDeriv w p = P.fields.k p * ℓ p ∧
        seedMasterMonopoleDefect P (fun q => q.2 * ψ q) n ℓ p = 0 ∧
        n p = seedMasterMonopoleMomentum P ψ ℓ w p ∧
        p.2 * ψ p - g p * (n p / (g p)^2) = T p) ∧
      (T =ᶠ[𝓝 (s*(R-r),r)] 0 →
        ψ =ᶠ[𝓝 (s*(R-r),r)] 0 ∧ ℓ =ᶠ[𝓝 (s*(R-r),r)] 0 ∧
        w =ᶠ[𝓝 (s*(R-r),r)] 0) := by
  intro g D t H n ψ ℓ w
  obtain ⟨O,hO,hpO,hOLow,_,_,hψ,hℓ,hw,hRows,hZero⟩ :=
    seedMasterTiltedMonopole P hχ hz L hs hT hp hMaster
  refine ⟨O,hO,hpO,hOLow,hψ,hℓ,hw,?_,?_⟩
  · intro p hp
    let Z (q : QuotientPoint) := q.2 * ψ q
    let F := radialSliceDeriv P.fields.φ
    let V := P.fields.V
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ O := hO.mem_nhds hp
    have hr : 0 < p.2 := (hOLow hp).2.2
    have hg : g p ≠ 0 := L.g_ne (hOLow hp)
    have hpChart := L.sub ⟨(hOLow hp).1,(hOLow hp).2.1⟩
    have hPos : p ∈ P.U ×ˢ (P.S ∩ Ioi (0 : ℝ)) := ⟨hpChart.1,hpChart.2,hr⟩
    have hChart := P.open_u.prod P.open_s
    obtain ⟨hD₀,_,_⟩ := seedMonopole_coefficientsSmooth P
    have hD : DifferentiableAt ℝ D p :=
      (hD₀.contDiffAt ((P.open_u.prod (P.open_s.inter isOpen_Ioi)).mem_nhds hPos)).differentiableAt
        (by simp)
    have hF : DifferentiableAt ℝ F p :=
      ((seedUpper_sliceSmooth hChart P.fields.smooth.2.2).2.contDiffAt
        (hChart.mem_nhds hpChart)).differentiableAt (by simp)
    have hψ₂ : ContDiffAt ℝ 2 ψ p := (hψ.contDiffAt hNear).of_le (by simp)
    have hwd : DifferentiableAt ℝ w p := (hw.contDiffAt hNear).differentiableAt (by simp)
    have hZ₂ : ContDiffAt ℝ 2 Z p := contDiffAt_snd.mul hψ₂
    have hZNear : Z =ᶠ[𝓝 p] H := hNear.mono fun q hq => by
      change q.2 * (H q / q.2) = H q
      rw [mul_comm, div_mul_cancel₀ _ (show 0 < q.2 from (hOLow hq).2.2).ne']
    have hRNear : radialSliceDeriv Z =ᶠ[𝓝 p] radialSliceDeriv H :=
      hZNear.eventuallyEq_nhds.mono fun _ h => seedMasterReduced_radial_congr h
    have hHMixed : radialSliceDeriv (angularSliceDeriv Z) p =
        angularSliceDeriv (radialSliceDeriv H) p := by
      rw [seedSlice_mixed hZ₂, seedMasterBackMonopole_angular_congr hRNear]
    obtain ⟨hWave,hLapse,_,hClock,hMomentum,hMasterRead⟩ := hRows p hp
    refine ⟨?_,?_,hClock,?_,hMomentum,hMasterRead⟩
    · have hProp : (fun q : QuotientPoint => q.2 * V q * radialSliceDeriv ψ q) =ᶠ[𝓝 p]
          fun q => q.2^2 * D q * radialSliceDeriv ψ q := hNear.mono fun q hq => by
        change q.2 * V q * radialSliceDeriv ψ q = q.2^2 * (V q / q.2) * radialSliceDeriv ψ q
        field_simp [(show 0 < q.2 from (hOLow hq).2.2).ne']
      have hPrincipal : radialSliceDeriv (fun q => q.2 * V q * radialSliceDeriv ψ q) p / p.2 =
          radialSliceDeriv (fun q => D q * radialSliceDeriv H q) p - radialSliceDeriv D p * ψ p := by
        rw [seedMasterReduced_radial_congr hProp, seedMasterReduced_radius_wave hD hψ₂ hr.ne']
        rw [seedMasterReduced_radial_congr (hRNear.mono fun q hq => congrArg (D q * ·) hq)]
      have hSource : radialSliceDeriv (fun q => q.2 * w q * F q) p / p.2 =
          monopoleMu P p * w p + F p * radialSliceDeriv w p := by
        have hRw : DifferentiableAt ℝ (fun q : QuotientPoint => q.2 * w q) p :=
          differentiableAt_snd.mul hwd
        rw [seedMasterReduced_radial_mul hRw hF,
          seedMasterReduced_radial_radius hwd]
        change ((w p + p.2 * radialSliceDeriv w p) * F p +
          p.2 * w p * radialSliceDeriv F p) / p.2 =
            (radialSliceDeriv F p + F p / p.2) * w p + F p * radialSliceDeriv w p
        field_simp [hr.ne']
        ring
      have hg' : 2 * radialSliceDeriv g p = P.fields.k p * F p + V p * monopoleMu P p := by
        change 2 * radialSliceDeriv (fun q => q.2 * angularSliceDeriv P.fields.φ q) p = _
        rw [seedMasterReduced_radial_radius
          (((seedUpper_sliceSmooth hChart P.fields.smooth.2.2).1.contDiffAt
            (hChart.mem_nhds hpChart)).differentiableAt (by simp))]
        exact P.scalarWave hχ hz hpChart hr
      have hPhysical : 2 * radialSliceDeriv (angularSliceDeriv Z) p =
          radialSliceDeriv (fun q => q.2 * V q * radialSliceDeriv ψ q) p / p.2 +
          radialSliceDeriv (fun q => q.2 * w q * F q) p / p.2 := by
        rw [hHMixed, hWave, hPrincipal, hSource, hClock]
        dsimp only [monopoleK, monopoleN, ψ, w]
        linear_combination ℓ p * hg'
      refine ⟨fun h => (by norm_num : ¬ ((2 : ℝ) < 0)) h |>.elim,?_⟩
      simp only [zero_mul, sub_zero, add_zero]
      change 2 * p.2 * radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => q.2 * V q * radialSliceDeriv ψ q) p +
          radialSliceDeriv (fun q => q.2 * w q * F q) p
      linear_combination (norm := (field_simp [hr.ne']; ring)) p.2 * hPhysical
    · rw [hLapse, ← hRNear.eq_of_nhds,
        seedMasterReduced_radial_radius (hψ₂.differentiableAt two_ne_zero)]
      change c.gamma/2 * F p * (ψ p + p.2 * radialSliceDeriv ψ p - ψ p) =
        c.gamma/2 * p.2 * F p * radialSliceDeriv ψ p
      ring
    · let tRead (q : QuotientPoint) := n q / (g q)^2
      let TRead (q : QuotientPoint) := Z q - g q * tRead q
      have htRead : tRead =ᶠ[𝓝 p] t := hNear.mono fun q hq =>
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (L.g_ne (hOLow hq)))
      have hTRead : TRead =ᶠ[𝓝 p] T := hNear.mono fun q hq => (hRows q hq).2.2.2.2.2
      change (g p)^2 * (ℓ p - angularSliceDeriv tRead p - monopoleS P p * tRead p) -
        D p * g p * radialSliceDeriv TRead p - seedMonopoleC₁ P p * TRead p = 0
      rw [seedMasterBackMonopole_angular_congr htRead, htRead.eq_of_nhds,
        seedMasterReduced_radial_congr hTRead, hTRead.eq_of_nhds]
      dsimp only [ℓ]
      field_simp [hg]
      ring
  · intro h
    exact (hZero h).2.2.2

end QG.Scalar.Laboratory
