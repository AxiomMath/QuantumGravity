import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketEquation
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportEquation
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticsCompression

/-! Moving-date propagation of the literal spectrally transported belt packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Canonical.RelayBank
open private opticalPhase opticalPhase_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private packetDateDerivative_positiveBand from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketEquation
open private momentum optical_momentum_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

/-- Coefficients of the canonical `projected` wave in the original
finite belt carrier, with the unshifted flight packet before transport. -/
def beltPacket (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) : (Dits L.light.n).E :=
  opticalPhase L (L.m q) (opticsAnalysis L.light (radialLp (packet_positiveBand L hR u q)))

theorem beltPacket_representative (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    L.light.V (beltPacket L hR u q) = projected L u q := by
  let b := EuclideanSpace.basisFun (Fin L.light.n) ℂ
  let f := radialLp (packet_positiveBand L hR u q)
  have hv : opticsAnalysis L.light f =
      ∑ j : Fin L.light.n, waveGram (L.light.V (ket j)) (packet L u q) • ket j := by
    calc
      _ = ∑ j : Fin L.light.n, ⟪b j, opticsAnalysis L.light f⟫_ℂ • b j :=
        (b.sum_repr' _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change ⟪ket j, opticsAnalysis L.light f⟫_ℂ • ket j = _
        rw [opticsAnalysis_inner, show opticsSynthesis L.light (ket j) =
          radialLp (L.light.unit (ket j) (ket j)).2 from rfl, radialLp_inner]
  change L.light.V (opticalPhase L (L.m q) (opticsAnalysis L.light f)) = _
  rw [hv]
  rfl

/-- The exact difference between analyzing the frequency image of the
full packet and applying the installed free compression to its analysis. -/
def beltFreeDefect (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) : (Dits L.light.n).E :=
  let hf := packet_positiveBand L hR u q
  opticsAnalysis L.light (radialLp (optical_momentum_band hf)) -
    L.light.H (opticsAnalysis L.light (radialLp hf))

/-- The first discarded frequency graph bounds the free derivative error. -/
theorem beltFreeDefect_norm_le (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    let hf := packet_positiveBand L hR u q
    let v := opticsAnalysis L.light (radialLp hf)
    ‖beltFreeDefect L hR u q‖ ≤ Real.sqrt (∫ p : ℝ,
      ‖(p : ℂ) * (packet L u q p - L.light.V v p)‖^2) := by
  dsimp only
  let hf := packet_positiveBand L hR u q
  let v := opticsAnalysis L.light (radialLp hf)
  let a := radialLp (optical_momentum_band hf)
  let b := radialLp (optical_momentum_band (L.light.unit v v).2)
  have he : ‖a - b‖^2 = ∫ p : ℝ, ‖(p : ℂ) * (packet L u q p - L.light.V v p)‖^2 := by
    rw [L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b, radialLp_ae (optical_momentum_band hf),
      radialLp_ae (optical_momentum_band (L.light.unit v v).2)] with p hp ha hb
    change (a - b) p = a p - b p at hp
    change a p = (p : ℂ) * packet L u q p at ha
    change b p = (p : ℂ) * L.light.V v p at hb
    rw [hp, ha, hb, mul_sub]
  change ‖opticsAnalysis L.light a - L.light.H v‖ ≤ _
  rw [← opticsAnalysis_momentum L.light v, ← map_sub, ← he, Real.sqrt_sq (norm_nonneg _)]
  exact opticsAnalysis_norm_le _ _

private theorem packetDateDerivative_radial (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    radialLp (packetDateDerivative_positiveBand L hR u q) = -Complex.I •
      (radialLp (optical_momentum_band (packet_positiveBand L hR u q)) -
        price t u • radialLp (packet_positiveBand L hR u q)) := by
  let f := radialLp (packet_positiveBand L hR u q)
  let g := radialLp (optical_momentum_band (packet_positiveBand L hR u q))
  let p := price t u
  apply Lp.ext
  filter_upwards [radialLp_ae (packetDateDerivative_positiveBand L hR u q),
    Lp.coeFn_smul (-Complex.I) (g - p • f), Lp.coeFn_sub g (p • f),
    Lp.coeFn_smul p f, radialLp_ae (packet_positiveBand L hR u q),
    radialLp_ae (optical_momentum_band (packet_positiveBand L hR u q))] with k h₁ h₂ h₃ h₄ h₅ h₆
  change _ = (-Complex.I • (g - p • f)) k
  change (g - p • f) k = g k - (p • f) k at h₃
  change (p • f) k = p • f k at h₄
  change f k = packet L u q k at h₅
  change g k = (k : ℂ) * packet L u q k at h₆
  rw [h₁, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆]
  simp only [packetDateDerivative, p, smul_eq_mul, Complex.real_smul, Complex.ofReal_sub]
  ring

/-- The exact finite moving-date equation, with the actual installed
belt correction and the carrier price explicitly retained. -/
theorem beltPacket_hasDerivAt (B : Belt x H L δ) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    let v := beltPacket L hR u q
    HasDerivAt (beltPacket L hR u) (-Complex.I •
      (L.light.H v + B.generator q v - price t u • v +
        opticalPhase L (L.m q) (beltFreeDefect L hR u q))) q := by
  dsimp only
  let U := fun s => opticalPhase L (L.m s)
  let v := fun s => opticsAnalysis L.light (radialLp (packet_positiveBand L hR u s))
  let w := fun s => U s (v s)
  let D := L.light.H
  let p := price t u
  let r := beltFreeDefect L hR u q
  let dv := opticsAnalysis L.light (radialLp (packetDateDerivative_positiveBand L hR u q))
  have hv : HasDerivAt v dv q := ((opticsAnalysis L.light).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q
    (packet_radialLp_hasDerivAt L hR u q)
  have harg : dv = -Complex.I • (D (v q) - p • v q + r) := by
    dsimp only [dv]
    rw [packetDateDerivative_radial L hR u q, map_smul, map_sub]
    change -Complex.I • (_ - (opticsAnalysis L.light).restrictScalars ℝ _) = _
    rw [map_smul]
    congr 1
    change _ - p • v q = D (v q) - p • v q + (_ - D (v q))
    abel
  have he : HasDerivAt v (-Complex.I • (D (v q)) + -Complex.I • (-p • v q + r)) q := by
    convert hv using 1
    rw [harg, ← smul_add]
    congr 1
    rw [neg_smul p, sub_eq_add_neg]
    abel
  have hw := opticalMovingFrame_hasDerivAt B hR he
  change HasDerivAt w (-Complex.I •
    (D (w q) + B.generator q (w q) - p • w q + U q r)) q
  convert hw using 1
  rw [map_smul, ← smul_add, map_add, add_apply]
  change -Complex.I • _ = -Complex.I • (_ + ((U q).restrictScalars ℝ (-p • v q) + U q r))
  rw [map_smul]
  change -Complex.I • _ = -Complex.I • (_ + (-p • w q + U q r))
  congr 1
  rw [neg_smul p, sub_eq_add_neg]
  abel

end QG.Scalar.Records
