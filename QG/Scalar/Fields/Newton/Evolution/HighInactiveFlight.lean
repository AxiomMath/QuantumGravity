import QG.Scalar.Fields.Newton.Evolution.HighPulseFixed
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Arbitrary signed flight on an inactive free-energy band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering QG.Spectral
open QG.Scalar.Dynamics.Radiation (pulseRadialWait pulseRadialWait_apply)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- On an inactive column away from the pulse windows, the fitted radial
wait follows free flight with the inverse-order error at the band floor. -/
theorem high_inactive_flight {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}
    (R₀ : Canonical.RadialProduct.Data pack collision F) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ d > (0 : ℝ), ∀ v : x.H.E,
      (∀ s, MeasurableSet s → R₀.upper.fit.flat.P s v = x.F.charge.P s v) →
      x.F.energy.P (Icc (d/2) (2*d)) v = v →
      (∀ m, ∀ᵐ q ∂volume, x.F.wave m v q ≠ 0 → q ∉ windowSet c R₀.d.windows m) →
      ∀ t : ℝ, ‖pulseRadialWait F t v - x.F.free t v‖ ≤
        K * |t| * ((d/2)^k)⁻¹ * ‖v‖ := by
  obtain ⟨K, hK, hRadial⟩ := high_inactive_fixed_radial R₀ k
  refine ⟨K / c.hbar, div_nonneg hK c.quantum.le, ?_⟩
  intro d hd v hOutside hBand hExclude t
  let E : Spectrum x.H := x.F.energy
  let B : Spectral x.H Four := x.F.charge
  let A := R₀.upper.fit.flat
  let I := Icc (d/2) (2*d)
  let U (r : ℝ) := unitaryPhase E (waveBB r)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hStone : Stone E U := stoneOfGroup _ fun _ _ => rfl
  have hI : MeasurableSet I := measurableSet_Icc
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ I := by
    nth_rw 1 [← hBand]
    rw [projLaw E hI]
    exact ae_restrict_mem hI
  have hBound : ∀ᵐ e ∂E.law v, ‖freq e‖ ≤ (2*d) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hSupport] with e he
    have hNonneg : 0 ≤ e := (half_pos hd).le.trans he.1
    simpa only [freq, Complex.norm_real, Real.norm_of_nonneg hNonneg, Pi.one_apply, norm_one, mul_one]
      using he.2
  obtain ⟨w, hw, _⟩ := graphOfDomination freqMeas bbOne.1 (graphOne E v) (by positivity) hBound
  obtain ⟨_, hEval⟩ := cyclicMatch (fromSpectral A) ((fromSpectral B).repr v)
    (fun s hs => (hOutside s hs).trans ((fromSpectral B).indicator hs v).symm)
  have hSame {f : Four → ℂ} (hf : IsBoundedBorel f) : A.bounded f v = B.bounded f v := by
    rw [boundedEval A hf, boundedEval B hf]
    exact hEval f
  have hMarginal := transportMarginal (A := B) (D := E)
    (U := LinearIsometryEquiv.refl ℂ x.H.E) measurable_fst
    (fun s hs z => congrArg (fun T : Op x.H => T z) (x.F.totalEnergy s hs).symm)
  have hCharge (r : ℝ) : U r v = B.bounded (wave r ∘ Prod.fst) v := by
    change E.bounded (wave r) v = B.bounded (wave r ∘ Prod.fst) v
    rw [← marginalBounded B measurable_fst (waveBB r)]
    exact (transportBounded hMarginal (waveBB r) v).symm
  have hMove (r : ℝ) (s : Set Four) (hs : MeasurableSet s) : A.P s (U r v) = B.P s (U r v) := by
    have hf := bb_comp (f := wave r) (waveBB r) (measurable_fst : Measurable (Prod.fst : Four → ℝ))
    calc
      _ = A.bounded (ind s * (wave r ∘ Prod.fst)) v := by
        rw [hCharge r, ← hSame hf, ← boundedInd A hs, boundedMul A (indBB hs) hf]
      _ = B.bounded (ind s * (wave r ∘ Prod.fst)) v := hSame (bbMul (indBB hs) hf)
      _ = _ := by rw [← boundedMul B (indBB hs) hf, boundedInd B hs, ← hCharge r]
  have hBandMove (r : ℝ) : E.P I (U r v) = U r v := by
    change E.P I (E.bounded (wave r) v) = E.bounded (wave r) v
    rw [← boundedInd E hI, boundedMul E (indBB hI) (waveBB r), mul_comm,
      ← boundedMul E (waveBB r) (indBB hI), boundedInd E hI, hBand]
  have hExcludeMove (r : ℝ) (m : ℕ) :
      ∀ᵐ q ∂volume, x.F.wave m (U r v) q ≠ 0 → q ∉ windowSet c R₀.d.windows m := by
    filter_upwards [hExclude m, fock_energy_bounded_wave x.F (waveBB r) m v] with q hq hWave hNZ
    apply hq
    intro hZero
    apply hNZ
    change x.F.wave m (E.bounded (wave r) v) q = 0
    rw [hWave, hZero, smul_zero]
  let τ := -t / c.hbar
  have hGap (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ z, Graph E.operator (F.radial (U (τ*s) v)) z ∧
        ‖F.radial (U (τ*s) w)-z‖ ≤ K * ((d/2)^k)⁻¹ * ‖v‖ := by
    let r := τ*s
    have hGraph : Graph E.operator (U r v) (U r w) :=
      boundedPreserves freqMeas (waveBB r) hw
    obtain ⟨z, hz, hzN⟩ := hRadial d hd (U r v) (U r w) (hMove r) (hBandMove r) hGraph (hExcludeMove r)
    refine ⟨z, hz, ?_⟩
    change ‖F.radial (U r w)-z‖ ≤ _
    rw [norm_sub_rev]
    exact hzN.trans_eq (by rw [(U r).norm_map])
  have hEst := response_stone_wait_comparison hStone hStone F.radial hw τ hGap
  have hTime : -τ*c.hbar = t := by dsimp only [τ]; field_simp [c.quantum.ne']
  have hFlight (z : x.H.E) : U τ z = x.F.free t z := by
    change E.bounded (wave τ) z = E.bounded (forward c.hbar t) z
    rw [waveForward c.quantum, hTime]
  rw [hFlight, hFlight] at hEst
  calc
    ‖pulseRadialWait F t v-x.F.free t v‖ = ‖F.radial (x.F.free t v)-x.F.free t (F.radial v)‖ := by
      rw [← F.radial.norm_map (pulseRadialWait F t v-x.F.free t v), map_sub, pulseRadialWait_apply,
        F.radial.apply_symm_apply, norm_sub_rev]
    _ ≤ |τ| * (K * ((d/2)^k)⁻¹ * ‖v‖) := hEst
    _ = _ := by dsimp only [τ]; rw [abs_div, abs_neg, abs_of_pos c.quantum]; ring

end QG.Scalar.Fields
