import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReparam
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! From Bondi generators to the physical odd equation on the conformal cone. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The two null derivatives of the background chart and its conformal
coefficients. The angular and mass terms do not depend on the mode. -/
structure StationProbeChart (P : SeedDiamondRawInputs e z τ b) (d t : ℝ)
    (Q : QuotientPoint → QuotientPoint) (u v : QuotientPoint → ℝ) : Prop where
  axis : ∀ s ∈ Icc t d, ContDiffAt ℝ 1 Q (s,0) ∧ (Q (s,0)).1 ∈ P.U ∧ (Q (s,0)).2 = 0
  interior : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
    let a := Q p
    ContDiffAt ℝ 2 Q p ∧ a ∈ P.U ×ˢ P.S ∧ 0 < a.2 ∧
    ∃ (ρ : QuotientPoint → ℝ) (κ : ℝ),
      DifferentiableAt ℝ ρ p ∧ fderiv ℝ ρ p (1,-1) = 0 ∧
      (∀ᶠ q in 𝓝 p, fderiv ℝ Q q (1,1) = (-2*ρ q, ρ q * (P.fields.V (Q q)/(Q q).2))) ∧
      fderiv ℝ Q p (1,-1) = (0,-κ) ∧
      (1+p.2^2*u p)/p.2^2 = ρ p * κ * P.fields.k a / a.2^2 ∧
      v p = -(ρ p * κ * (3*(P.fields.k a - P.fields.V a/a.2)) / a.2^2)

/-- The same radial field works at positive radius and extends with
a cubic zero at the axis, independently for every incident variation. -/
theorem StationProbeChart.wave {P : SeedDiamondRawInputs e z τ b}
    (hχ : Completion χ) (hz : Seed c χ θ z) {d t : ℝ}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (m : ModeIndex), m.type = .odd →
        let Z := seedMasterOddField D H m (movePoints D.g D.field (A-R) V.ξ).1
        ∃ W : QuotientPoint → ℝ,
          StationWaveField d t 0 (stationWavePotential id u v m) W (fun _ r => W (d-r,r)) ∧
          ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → W p = Z (Q p) := by
  intro D J R A hR hA V H m hm Z
  let d₀ (a : QuotientPoint) := D.V a / a.2
  let K (a : QuotientPoint) := angular m * D.k a - 3 * (D.k a - d₀ a)
  obtain ⟨hZ,hEq,⟨F,hF,hFactor⟩,_⟩ :=
    P.signedGreen_seedMasterOddField hχ hz hR hA V.gauge V.bondi V.metricSmooth V.metric H m hm
  let Z₀ (a : QuotientPoint) := a.2^3 * F a
  have hAt (p : QuotientPoint) (hp : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hr : 0 < p.2) :
      Q p ∈ D.patch ∧ Z₀ =ᶠ[𝓝 (Q p)] Z := by
    obtain ⟨_,ha,hPos,_⟩ := h.interior p hp hd hr
    have hPatch : Q p ∈ D.patch := ⟨ha.1,ha.2,hPos⟩
    exact ⟨hPatch,(D.chart.1.eventually_mem hPatch).mono fun _ hx => (hFactor _ hx).symm⟩
  have hC (a : QuotientPoint) (ha : a ∈ D.patch) : ContDiffAt ℝ 2 Z a :=
    hZ.contDiffAt (D.chart.1.mem_nhds ha)
  refine ⟨Z₀ ∘ Q, ⟨?_,?_,?_,?_⟩,fun p hp hd hr => (hAt p hp hd hr).2.eq_of_nhds⟩
  · intro p hp hd hr
    obtain ⟨ha,he⟩ := hAt p hp hd hr
    exact ((hC _ ha).congr_of_eventuallyEq he).comp p (h.interior p hp hd hr).1
  · intro p hp hd hr i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    obtain ⟨hQ,_,hPos,ρ,κ,hρ,hConst,hOut,hIn,hU,hV⟩ := h.interior p hp hd hr
    obtain ⟨ha,he⟩ := hAt p hp hd hr
    have hY : Z₀ ∘ Q =ᶠ[𝓝 p] Z ∘ Q := he.comp_tendsto hQ.continuousAt
    have hWave : stationWaveResidual (stationWavePotential id u v m) (Z₀ ∘ Q) p =
        stationWaveResidual (stationWavePotential id u v m) (Z ∘ Q) p := by
      have hT : Tendsto (fun s => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hX : Tendsto (fun r => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
        (continuous_const.prodMk continuous_id).continuousAt
      unfold stationWaveResidual angularSliceDeriv radialSliceDeriv
      rw [hY.eq_of_nhds]
      exact congrArg (· + _) (congrArg₂ (· - ·)
        (hY.comp_tendsto hT).deriv.deriv_eq (hY.comp_tendsto hX).deriv.deriv_eq)
    rw [hWave]
    have hDV : DifferentiableAt ℝ P.fields.V (Q p) :=
      (P.fields.smooth.2.1.contDiffAt
        ((P.open_u.prod P.open_s).mem_nhds
          (show Q p ∈ P.U ×ˢ P.S from ⟨ha.1,ha.2.1⟩))).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ d₀ (Q p) := by
      simp only [d₀,div_eq_mul_inv]
      exact hDV.mul (differentiableAt_snd.inv hPos.ne')
    apply stationProbeReparam (V := K (Q p)/(Q p).2^2) hQ (hC _ ha) hD hρ hConst hOut hIn
    · have hE := (hEq (Q p) ha).2
      rw [div_mul_eq_mul_div]
      exact hE
    · change angular m * (1+p.2^2*u p)/p.2^2 + v p = _
      rw [mul_div_assoc,hU,hV]
      change _ = ρ p * κ * ((angular m * P.fields.k (Q p) -
        3 * (P.fields.k (Q p) - P.fields.V (Q p) / (Q p).2)) / (Q p).2^2)
      ring
  · intro s hs i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    obtain ⟨hQ,ha,h₀⟩ := h.axis s hs
    have hZ₀ : ContDiffAt ℝ 1 Z₀ (Q (s,0)) := by
      have he : Q (s,0) = ((Q (s,0)).1,0) := Prod.ext rfl h₀
      rw [he]
      exact (contDiffAt_snd.pow 3).mul (hF _ ha)
    exact ⟨hZ₀.comp _ hQ, by simp [Z₀,h₀]⟩
  · intro r _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]

end QG.Scalar.Measurements.Stations
