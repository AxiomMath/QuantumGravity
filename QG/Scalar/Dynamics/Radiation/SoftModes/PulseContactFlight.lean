import QG.Scalar.Dynamics.Radiation.SoftModes.PulseContactMatrix
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDual
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapFlight

/-! The common signed difference of the two scheduled primitives. The
prefix length may be taken after fixing the probe at each scale. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Scalar.Integration.RegisteredSplitting
open private pulseShear_plane_smul from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealShearDensity
open private annularSum annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {N : ℕ}
    {P : WickVertexCubeFamily N} {w : SplittingWindows N c} {B : ℕ → Op x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {L : ℝ}

def pulseShearVertex (c : Constants) (f : Amp) (z : Space3 × Space3) : ℂ :=
  cubicKernel c (white c.hbar (shiftAmp f)) (planeTriple z)

def pulseShearFlight (c : Constants) (T : ℝ) (f : Amp) (z : Space3 × Space3) : ℂ :=
  pulseShearVertex c f z - pulseShearVertex c (freeFlight T f) z

def pulsePlaneIntegral (χ : Space3 × Space3 → ℝ) (D : Amp → Space3 × Space3 → ℂ) (f : Amp) : ℝ :=
  (∫ z, (χ z : ℂ) * D f z).re

def pulseCubicFlight (c : Constants) (T : ℝ) (χ ψ : Space3 × Space3 → ℝ) (f : Amp) : ℝ :=
  pulsePlaneIntegral χ (pulseShearFlight c T) f + 2 * pulsePlaneIntegral ψ (pulseGapFlight c T) f

private theorem pulseShear_difference (A : Shear c) (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (T : ℝ) :
    pulseShearPrimitive c A.cut L f - pulseShearPrimitive c A.cut L (freeFlight T f) =
      pulsePlaneIntegral (rareShearFilter A.cut L) (pulseShearFlight c T) f := by
  rw [pulseShearPrimitive,pulseShearPrimitive,← Complex.sub_re,← integral_sub
    (pulseShearDensity_integrable A hL hf) (pulseShearDensity_integrable A hL (freeFlight_valid T hf))]
  simp only [pulsePlaneIntegral,pulseShearFlight,pulseShearVertex,pulseShearDensity,
    rareShearFilter,pulseShear_plane_smul,mul_sub]

private theorem pulseColour_contact_sum (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (hL : 0 < L) {f : Amp} (hf : Amplitude f) (M : ℕ) :
    let D := datedGapCut c W j₀ w.d
    let K (n : ℕ) (z : Space3 × Space3) :=
      (rareReturn_gapShell (lateShear c).cut D n (L⁻¹ • z) : ℂ) * pulseGapDensity c f z
    pulseColourPrimitive S (pulseContactBlock S B (Finset.range M)) L f =
      2 * (Complex.I * ∑ n ∈ Finset.range M, ∫ z, K n z).re := by
  intro D K
  let u := pulseLab L f
  let A (n : ℕ) := Complex.I * (c.hbar : ℂ) * sectorInner (S.wave 2 (datedGapPower S 2 u))
    (datedGapRow c (lateShear c).cut D n (S.wave 1 (datedGapPower S 1 u)))
  have hEq : Complex.I * (∑ n ∈ Finset.range M, ∫ z, K n z) =
      (((L^2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ Finset.range M, A n := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_inv,Complex.ofReal_pow]
    unfold A
    rw [← mul_assoc]
    exact (pulseGapDensity_ordered S c (lateShear c).cut D n hL hf).2.symm
  rw [pulseColourPrimitive,pulseContact_diagonal p hF hw hB,hEq,Complex.re_ofReal_mul]
  change (L^2)⁻¹ * (2 * (∑ n ∈ Finset.range M, A n).re) = _
  ring

theorem pulseTotalPrimitive_difference (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (hL : 0 < L) {f : Amp} (hf : Annular f) (T : ℝ) :
    ∀ᶠ M : ℕ in atTop,
      let u := pulseTotalPrimitive c (lateShear c) S (pulseContactBlock S B (Finset.range M)) L
      let cut := (lateShear c).cut
      u f - u (freeFlight T f) = pulseCubicFlight c T (rareShearFilter cut L)
        (rareGapFilter cut (datedGapCut c W j₀ w.d) L) f := by
  filter_upwards [(pulseGapFlight_prefix S c (lateShear c).cut (datedGapCut c W j₀ w.d) hL hf T).2]
    with M hM
  intro u cut
  dsimp only [u,pulseTotalPrimitive,pulseCubicFlight,cut]
  rw [add_sub_add_comm,pulseShear_difference _ hL hf.1,
    pulseColour_contact_sum p hF hw hB hL hf.1,pulseColour_contact_sum p hF hw hB hL
      (freeFlight_valid _ hf.1),← mul_sub,← Complex.sub_re,← mul_sub,hM]
  rfl

/-- The exact coefficient on every annular probe at sufficiently late
scale. The scale threshold is independent of the probe. -/
theorem pulseCoefficient_filtered (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    {a : Amp} (ha : Annular a) (T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ g : Amp, Annular g →
      let cut := (lateShear c).cut
      2 * c.hbar * (pairAmp (toAmp c (pulseCoefficient w S B (lateShear c) T a L))
        (freeFlight T g)).im = pulsePolar (pulseCubicFlight c T (rareShearFilter cut L)
          (rareGapFilter cut (datedGapCut c W j₀ w.d) L)) a g := by
  filter_upwards [eventually_gt_atTop (0:ℝ),idealPulsePrimitive_coefficient_dual P (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w S B hB (lateShear c) T ha]
    with L hL hC
  intro g hg cut
  have hSub : Annular (g-a) := by
    rw [sub_eq_add_neg]
    exact annularSum hg (annularNeg ha)
  have hD {f : Amp} (hf : Annular f) := pulseTotalPrimitive_difference p hF hw hB hL hf T
  obtain ⟨M,hM,h₁,h₂,h₃⟩ := (hC.and ((hD (annularSum hg ha)).and
    ((hD hSub).and (hD hg)))).exists
  rw [hM g hg.1,pulsePolar,pulsePolar]
  dsimp only at h₁ h₂ h₃ ⊢
  rw [h₁,h₂,h₃]

end QG.Scalar.Dynamics.Radiation
