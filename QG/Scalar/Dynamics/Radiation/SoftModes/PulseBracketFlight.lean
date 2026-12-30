import QG.Scalar.Dynamics.Radiation.SoftModes.PulseBracketCycle
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedFlight
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedCycle
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseFilteredLimit
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseShearModes
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneEnergy
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Sum all eight mode contributions, then integrate in signed time and
on the momentum plane. Only the sum over modes needs plane integrability. -/

noncomputable section

open Filter MeasureTheory
open scoped Interval ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Geometry
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private pulseShearVertex_zero_integrable from QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneRemoval

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem pulseBracketFlight_cycle (c : Constants) (T : ℝ) {f : Amp} (hf : Annular f) :
    ∀ᵐ p : Space3 × Space3 ∂volume,
      (∑ n : Fin 3, pulseBracketFlight c T f (planeTriple (-p) ∘ Equiv.addRight n)
        (![true,true,false] ∘ Equiv.addRight n)) =
        (pulseGapFlight c T f p + pulseGapFlight c T f p.swap) / 2 := by
  have hi (p : Space3 × Space3) :
      IntervalIntegrable (fun s => pulseGapVertex c (freeFlight s f) p) volume 0 T := by
    simp_rw [pulseGapVertex_freeFlight]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hs (s : ℝ) (k : Space3) : Screen k (freeFlight s f k) :=
    screen_smul (Complex.exp (-Complex.I * (s * ‖k‖ : ℝ))) (score_screen hf k)
  filter_upwards [planeTriple_ne_zero_ae] with p hp
  have h₂ : p.1+p.2 ≠ 0 := by
    have h : -(p.1+p.2) ≠ 0 := by simpa [planeTriple,sub_eq_add_neg,add_comm] using hp 2
    exact neg_ne_zero.mp h
  unfold pulseBracketFlight pulseGapFlight
  rw [← intervalIntegral.integral_finsetSum (fun n _ => pulseBracketMode_intervalIntegrable
    c T f (planeTriple (-p) ∘ Equiv.addRight n) (![true,true,false] ∘ Equiv.addRight n)),
    ← intervalIntegral.integral_add (hi p) (hi p.swap),← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun s _ =>
    pulseBracketMode_cycle c _ p (hp 0) (hp 1) h₂ (hs s)

private theorem pulseBracketFlight_plane (c : Constants) (T : ℝ) {f : Amp} (hf : Annular f) :
    let G (s : ℝ) (p : Space3 × Space3) :=
      ∑ b, pulseEnergyMode c (freeFlight s f) (planeTriple p) b
    IntervalIntegrable (fun s => ∫ p, G s p) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ p, G s p).re =
        pulseCubicFlight c T (fun _ => 1) (fun _ => 1) f := by
  intro G
  let F := pulseBracketFlight c T f
  let R (p : Space3 × Space3) := ∑ b, F (planeTriple p) b
  let E (p : Space3 × Space3) := ∫ s in (0:ℝ)..T, G s p
  have hS : Integrable (pulseShearFlight c T f) :=
    (pulseShearVertex_zero_integrable c hf).sub (pulseShearVertex_integrable c T hf)
  obtain ⟨_,hE,hI,hSwap⟩ := pulseModeEnergy_integral c hf T
  have he : E =ᵐ[volume] fun p => pulseShearFlight c T f p + R p := by
    filter_upwards [planeTriple_ne_zero_ae] with p hp
    dsimp only [E,G,pulseShearFlight,pulseShearVertex]
    rw [pulseBracketFlight_energy, pulseShearVertex_modes _ _ _ hp, pulseShearVertex_modes _ _ _ hp]
  have hR : Integrable R := (hE.sub hS).congr (by
    filter_upwards [he] with p hp
    change E p - pulseShearFlight c T f p = R p
    rw [hp,add_sub_cancel_left])
  have hc : (∫ p, R p) =
      (∫ p, pulseGapFlight c T f p) + conj (∫ p, pulseGapFlight c T f p) :=
    pulseBracketCycle_integral F _ hR (pulseGapFlight_integral c hf T).1
      (pulseBracketFlight_mate c T f) (pulseBracketFlight_constant c T f)
      (pulseBracketFlight_cycle c T hf)
  refine ⟨hI,?_⟩
  rw [hSwap,integral_congr_ae he,integral_add hS hR,hc]
  simp only [Complex.add_re,Complex.conj_re,pulseCubicFlight,pulsePlaneIntegral,
    Complex.ofReal_one,one_mul,two_mul]

/-- The homogeneous cubic evaluated on an arbitrary real representative
of the freely moving label. This includes negative durations and zero. -/
theorem pulse_cubicEnergy_flight (c : Constants) {f : Amp} (hf : Annular f)
    (y : ℝ → Label) (hy : ∀ s, amplitude c.hbar (y s) = freeFlight s f) (T : ℝ) :
    IntervalIntegrable (fun s => cubicEnergy c (y s)) volume 0 T ∧
    (∫ s in (0:ℝ)..T, cubicEnergy c (y s)) =
      pulseCubicFlight c T (fun _ => 1) (fun _ => 1) f := by
  have he (s : ℝ) :
      (∫ p, ∑ b, pulseEnergyMode c (freeFlight s f) (planeTriple p) b) =
        (cubicEnergy c (y s) : ℂ) := by
    rw [(pulse_cubicEnergy_fourier c (y s)).2,← hy]
    apply integral_congr_ae
    filter_upwards [planeTriple_ne_zero_ae] with p hp
    exact (pulsePhysicalCubic_modes c (y s) _ hp).symm
  have h := pulseBracketFlight_plane c T hf
  dsimp only at h
  simp_rw [he,intervalIntegral.integral_ofReal,Complex.ofReal_re] at h
  exact ⟨⟨h.1.1.re,h.1.2.re⟩,h.2⟩

end QG.Scalar.Dynamics.Radiation
