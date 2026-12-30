import QG.Scalar.Dynamics.Einstein.Response.ResponseGapMask
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPrimitive
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDual
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapFlight
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetVelocity
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlanePolar
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseContactMatrix

/-! The exact finite middle response paired against a flown amplitude. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (middle_support)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Scattering.RadialRegistration (base)
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_add flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private pulseDual_flight_sub from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDual

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
  {w : SplittingWindows N c} {l : ℝ}

private theorem response_gap_diagonal (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (I : Finset ℕ) (hl : 0 < l) {a : Amp} (ha : Amplitude a) :
    let D := datedGapCut c W j₀ w.d
    let K (i : ℕ) (z : Space3 × Space3) :=
      (rareReturn_gapShell (lateShear c).cut D i (l⁻¹ • z) : ℂ) * pulseGapDensity c a z
    pulseColourPrimitive completedSectors (pulseContactBlock completedSectors (newtonCubicContact C w) I) l a =
      2 * (Complex.I * ∑ i ∈ I, ∫ z, K i z).re := by
  intro D K
  let S := completedSectors
  let u := pulseLab l a
  let A (i : ℕ) := Complex.I * (c.hbar : ℂ) *
    sectorInner (S.wave 2 (datedGapPower S 2 u))
      (datedGapRow c (lateShear c).cut D i (S.wave 1 (datedGapPower S 1 u)))
  have hSum : Complex.I * (∑ i ∈ I, ∫ z, K i z) =
      (((l^2)⁻¹ : ℝ) : ℂ) * ∑ i ∈ I, A i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
    unfold A
    rw [← mul_assoc]
    exact (pulseGapDensity_ordered S c (lateShear c).cut D i hl ha).2.symm
  have hDiagonal :
      (idealColourSymbol S (pulseContactBlock S (newtonCubicContact C w) I) u u).re =
        2 * (∑ i ∈ I, A i).re :=
    pulseContact_diagonal (Scattering.packets (base c)) rfl hw (newton_cubic_contacts C w) I u
  change (l^2)⁻¹ * (idealColourSymbol S (pulseContactBlock S (newtonCubicContact C w) I) u u).re = _
  rw [hDiagonal, hSum, Complex.re_ofReal_mul]
  ring

private theorem response_gap_flight (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (I : Finset ℕ) (hl : 0 < l) (T : ℝ) {a : Amp} (ha : Amplitude a) :
    let D := pulseColourPrimitive completedSectors
      (pulseContactBlock completedSectors (newtonCubicContact C w) I) l
    let χ := responseGapMask (lateShear c).cut (datedGapCut c W j₀ w.d) l I
    let G (z : Space3 × Space3) := (χ z : ℂ) * pulseGapFlight c T a z
    Integrable G ∧ D a - D (freeFlight T a) = 2 * (∫ z, G z).re := by
  intro D χ G
  let cut := (lateShear c).cut
  let gap := datedGapCut c W j₀ w.d
  let K (i : ℕ) (b : Amp) (z : Space3 × Space3) :=
    (rareReturn_gapShell cut gap i (l⁻¹ • z) : ℂ) * pulseGapDensity c b z
  have hMask (b : Amp) (z : Space3 × Space3) :
      (χ z : ℂ) * pulseGapDensity c b z = ∑ i ∈ I, K i b z := by
    simp only [χ, responseGapMask, Complex.ofReal_sum, Finset.sum_mul, K, cut, gap]
  have hEq : G =ᵐ[volume] fun z =>
      Complex.I * ((∑ i ∈ I, K i a z) - (∑ i ∈ I, K i (freeFlight T a) z)) := by
    filter_upwards [rareSplitGap_pos_ae] with z hz
    change (χ z : ℂ) * pulseGapFlight c T a z = _
    rw [← pulseGapFlight_density c T a z hz.ne', ← hMask, ← hMask]
    ring
  have hK {b : Amp} (hb : Amplitude b) (i : ℕ) : Integrable (K i b) :=
    (pulseGapDensity_ordered completedSectors c cut gap i hl hb).1
  have hSum {b : Amp} (hb : Amplitude b) : Integrable (fun z => ∑ i ∈ I, K i b z) :=
    integrable_finsetSum _ fun i _ => hK hb i
  have haT := freeFlight_valid T ha
  refine ⟨(((hSum ha).sub (hSum haT)).const_mul Complex.I).congr hEq.symm, ?_⟩
  have hIntegral : (∫ z, G z) = Complex.I *
      ((∑ i ∈ I, ∫ z, K i a z) - (∑ i ∈ I, ∫ z, K i (freeFlight T a) z)) := by
    rw [integral_congr_ae hEq, integral_const_mul, integral_sub (hSum ha) (hSum haT),
      integral_finsetSum _ (fun i _ => hK ha i), integral_finsetSum _ (fun i _ => hK haT i)]
  have hStart : D a = 2 * (Complex.I * ∑ i ∈ I, ∫ z, K i a z).re :=
    response_gap_diagonal C hw I hl ha
  have hEnd : D (freeFlight T a) = 2 * (Complex.I * ∑ i ∈ I, ∫ z, K i (freeFlight T a) z).re :=
    response_gap_diagonal C hw I hl haT
  rw [hStart, hEnd, hIntegral, mul_sub, Complex.sub_re, mul_sub]

/-- For every finite shell set the middle velocity commutator pairs exactly
with the polarized, masked signed flight density. -/
theorem response_gap_dual (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (I : Finset ℕ) (hl : 1 ≤ l) (T : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let B := broadJetVelocity C w I l
    let χ := responseGapMask (lateShear c).cut (datedGapCut c W j₀ w.d) l I
    Integrable (fun z => (χ z : ℂ) * pulsePlanePolar (pulseGapFlight c T) f g z) ∧
      2 * c.hbar * (pairAmp (freeFlight T (B f) - B (freeFlight T f)) (freeFlight T g)).im =
        2 * (∫ z, (χ z : ℂ) * pulsePlanePolar (pulseGapFlight c T) f g z).re := by
  intro B χ
  let R := pulseContactBlock completedSectors (newtonCubicContact C w) I
  let D := pulseColourPrimitive completedSectors R l
  let G (a : Amp) (z : Space3 × Space3) := (χ z : ℂ) * pulseGapFlight c T a z
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hPair {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
      2 * c.hbar * (pairAmp (B a) b).im = pulsePolar D a b := by
    have hMiddle (x : Amp) (hx : Amplitude x) (he : x = dilate l (l • a)) :
        dilate l⁻¹ (idealColourVelocity completedSectors c R hx) =ᵐ[volume]
          QG.Scalar.Dynamics.Einstein.middleSpeed C w I hl ha := by
      subst x
      exact broad_middle_block C w I hl ha
    have hLab : pulseLab l a = dilate l (l • a) := (dilate_smul_amp l (l : ℂ) a).symm
    have hNormalized :
        l⁻¹ • dilate l⁻¹ (idealColourVelocity completedSectors c R (pulseLab_valid hl₀ ha))
          =ᵐ[volume] B a := by
      change _ =ᵐ[volume] broadJetVelocity C w I l a
      rw [broad_jet_velocity_eq C w I hl ha]
      exact (hMiddle _ (pulseLab_valid hl₀ ha) hLab).const_smul (l⁻¹ : ℝ)
    rw [← realFrame_pair_congr hNormalized (EventuallyEq.rfl : b =ᵐ[volume] b)]
    exact pulseColourPrimitive_polarization completedSectors c
      (pulseContactBlock_self (newton_cubic_contacts C w) I) hl₀ ha hb
  have hValid {a : Amp} (ha : Amplitude a) : Amplitude (B a) := by
    change Amplitude (broadJetVelocity C w I l a)
    rw [broad_jet_velocity_eq C w I hl ha]
    exact line_valid (middle_support C w I hl ha).1 _
  have hfT := freeFlight_valid T hf
  have hgT := freeFlight_valid T hg
  have hPolar : 2 * c.hbar *
      (pairAmp (freeFlight T (B f) - B (freeFlight T f)) (freeFlight T g)).im =
        pulsePolar (fun a => D a - D (freeFlight T a)) f g := by
    rw [Geometry.Dirichlet.pair_sub_left (freeFlight_valid T (hValid hf)) (hValid hfT) hgT,
      flight_pair, Complex.sub_im, mul_sub, hPair hf hg, hPair hfT hgT]
    simp only [pulsePolar, flight_add, pulseDual_flight_sub]
    ring
  have hFlight {a : Amp} (ha : Amplitude a) :
      Integrable (G a) ∧ D a - D (freeFlight T a) = 2 * (∫ z, G a z).re :=
    response_gap_flight C hw I hl₀ T ha
  obtain ⟨hAdd, hAddEq⟩ := hFlight (amplitude_add hg hf)
  obtain ⟨hSub, hSubEq⟩ := hFlight (amplitude_sub hg hf)
  obtain ⟨hBase, hBaseEq⟩ := hFlight hg
  have hIntegrand :
      (fun z => (χ z : ℂ) * pulsePlanePolar (pulseGapFlight c T) f g z) =
        fun z => (G (g+f) z + G (g-f) z - 2 * G g z) / 2 := by
    funext z
    unfold pulsePlanePolar G
    ring
  refine ⟨hIntegrand ▸ ?_, ?_⟩
  · exact ((hAdd.add hSub).sub (hBase.const_mul 2)).div_const 2
  have hAddIntegral : (∫ z, G (g+f) z + G (g-f) z) =
      (∫ z, G (g+f) z) + (∫ z, G (g-f) z) :=
    integral_add hAdd hSub
  have hIntegral : (∫ z, G (g+f) z + G (g-f) z - 2 * G g z) =
      (∫ z, G (g+f) z) + (∫ z, G (g-f) z) - 2 * (∫ z, G g z) := by
    calc
      _ = (∫ z, G (g+f) z + G (g-f) z) - (∫ z, 2 * G g z) :=
        integral_sub (hAdd.add hSub) (hBase.const_mul 2)
      _ = _ := by rw [hAddIntegral, integral_const_mul]
  rw [hPolar, pulsePolar, hAddEq, hSubEq, hBaseEq, hIntegrand, integral_div, hIntegral]
  norm_num [Complex.div_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.normSq]
  ring

end QG.Scalar.Fields
