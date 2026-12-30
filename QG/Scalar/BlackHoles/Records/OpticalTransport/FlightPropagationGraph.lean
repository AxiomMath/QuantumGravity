import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltPropagation

/-! Frequency graphs of the actual installed optical group. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open Canonical.BH.Driven (Refinement)
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalPhase opticalPhase_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private opticalPhase_zero from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalPropagation
open private opticalCut_coordinates_error from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalResidual
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

/-- The whole-line graph error for the spectral group on the original
finite optics carrier, at any fixed frequency power. -/
def flightPropagationGraphError (O : Optics a) {f : Wave}
    (hf : positiveBand f) (b : ℝ) (s : ℕ) : Wave :=
  fun p => (p : ℂ)^s * (opticalTransportSpectrum a b f p -
    O.V (O.Z.bounded (forward 1 b) (opticsAnalysis O (radialLp hf))) p)

private theorem opticalBeltGraph_transfer (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) (s : ℕ) (z : (Dits O.n).E)
    (hi : Integrable (fun p => ‖opticalBeltGraphError O hR b hf s p‖^2)) :
    let v := opticalCutCoordinates O hR b hf
    let e := fun p : ℝ => (p : ℂ)^s * (opticalTransportSpectrum a b f p - O.V z p)
    Integrable (fun p => ‖e p‖^2) ∧
      (∫ p, ‖e p‖^2) ≤ 2 * (∫ p, ‖opticalBeltGraphError O hR b hf s p‖^2) +
        2 * ((3 * bandwidth R)^s)^2 * ‖v - z‖^2 := by
  dsimp only
  let v := opticalCutCoordinates O hR b hf
  let e := fun p : ℝ => (p : ℂ)^s * (opticalTransportSpectrum a b f p - O.V z p)
  let g := opticalBeltGraphError O hR b hf s
  let V := opticsSynthesis O
  let m := (3 * bandwidth R)^s
  have hm : 0 ≤ m := by
    dsimp only [m, bandwidth]
    positivity
  have hd : (V (v - z) : Wave) =ᵐ[volume] fun p => O.V v p - O.V z p := by
    rw [map_sub]
    exact (Lp.coeFn_sub (V v) (V z)).trans
      ((opticsSynthesis_ae O v).sub (opticsSynthesis_ae O z))
  have hd' : (V (v - z) : Wave) =ᵐ[volume] O.V (v - z) := opticsSynthesis_ae O _
  have hD : Integrable (fun p => ‖V (v - z) p‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hb (p : ℝ) : ‖(p : ℂ)^s * O.V (v - z) p‖ ≤ m * ‖O.V (v - z) p‖ := by
    by_cases hp : p ∈ Icc (gap d R / 4) (3 * bandwidth R)
    · have hpos : 0 ≤ p := (div_nonneg (div_nonneg d.positive.2.1.le hR.le) (by norm_num)).trans hp.1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hp.2 s) (norm_nonneg _)
    · have hz := image_eq_zero_of_notMem_tsupport (fun hx => hp (optics_radial_support O (v - z) hx))
      rw [hz, mul_zero, norm_zero, mul_zero]
  have hpt : ∀ᵐ p ∂volume, ‖e p‖^2 ≤ 2 * ‖g p‖^2 + 2 * m^2 * ‖V (v - z) p‖^2 := by
    filter_upwards [hd, hd'] with p h₁ h₂
    have he : e p = g p + (p : ℂ)^s * O.V (v - z) p := by
      rw [← h₂, h₁]
      dsimp only [e, g, opticalBeltGraphError, v]
      ring
    let x := ‖g p‖
    let y := m * ‖V (v - z) p‖
    have hn : ‖e p‖ ≤ x + y := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (h₂.symm ▸ hb p) x)
    calc
      _ ≤ (x + y)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x-y)]
      _ = _ := by dsimp only [x, y]; ring
  have hcont : Continuous e := by
    have ht : Continuous (opticalTransportSpectrum a b f) := by
      obtain ⟨F, hF⟩ := opticalTransportSpectrum_schwartz a hR b hf
      rw [← hF]
      exact F.continuous
    exact (Complex.continuous_ofReal.pow _).mul (ht.sub ((O.unit z z).2.1 0).continuous)
  have hmajor := (hi.const_mul (2 : ℝ)).add (hD.const_mul (2 * m^2))
  have hI : Integrable (fun p => ‖e p‖^2) :=
    hmajor.mono' (hcont.norm.pow 2).aestronglyMeasurable (hpt.mono fun p hp => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hp)
  refine ⟨hI, (integral_mono_ae hI hmajor hpt).trans_eq ?_⟩
  change (∫ p, 2 * ‖g p‖^2 + 2 * m^2 * ‖V (v - z) p‖^2) = _
  rw [integral_add (hi.const_mul _) (hD.const_mul _), integral_const_mul, integral_const_mul,
    ← L2_norm_sq_eq_integral, V.norm_map]

/-- The actual finite group approximates the full-line flow after every
fixed frequency power. The constant is independent of the optics rank,
the initial level, the port and the date. -/
theorem eventually_drivenFlight_propagation_graph (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R → q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let e := flightPropagationGraphError L.light (packet_positiveBand L hR u q) b s
          Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R^(-M) := by
  let N := M / 2 + s
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_drivenFlight_belt_graph_signed d U B M s
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_drivenFlight_frequency_tails_signed d U B (2*N) 0
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_drivenFlight_optical_propagation d U B N
  refine ⟨2*C₀ + 2*(3:ℝ)^(2*s)*(Real.sqrt C₁+C₂)^2, by positivity, ?_⟩
  filter_upwards [h₀, h₁, h₂, eventually_ge_atTop (1 : ℝ)] with R h₀ h₁ h₂ hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hb hq
  let hf := packet_positiveBand L hR u q
  let v := opticalCutCoordinates L.light hR b hf
  let w := opticalProjectedTransport L.light hR hf b
  let z := opticalPhase L b (opticsAnalysis L.light (radialLp hf))
  have he₁ : ‖v - w‖ ≤ Real.sqrt C₁ * R^(-N) := by
    rw [norm_sub_rev]
    exact (opticalCut_coordinates_error L.light hR hf b).trans
      (sqrt_le_scaled_rpow hC₁ hR (h₁ t hR hgap O hmass u q b hb).2)
  have he₂ : ‖w - z‖ ≤ C₂ * R^(-N) := h₂ t hR hgap O hmass u q b hb hq
  have hcoord : ‖v - z‖ ≤ (Real.sqrt C₁ + C₂) * R^(-N) :=
    (norm_sub_le_norm_sub_add_norm_sub v w z).trans ((add_le_add he₁ he₂).trans_eq (by ring))
  obtain ⟨hi, hbound⟩ := opticalBeltGraph_transfer L.light hR hf b s z
    (h₀ t hR hgap O hmass u q b hb hq).1
  refine ⟨hi, hbound.trans ?_⟩
  have hband : bandwidth R ≤ R := by
    have hl : 0 ≤ Real.log R := Real.log_nonneg hR₁
    have hl' : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
    exact (div_le_iff₀ hR).mpr (by
      simpa only [pow_two] using mul_le_mul hl' hl' hl hR.le)
  have hscale : (3 * bandwidth R)^s * ‖v - z‖ ≤
      (3 : ℝ)^s * (Real.sqrt C₁ + C₂) * R ^ (-(M/2)) := by
    calc
      _ ≤ (3 * R)^s * ((Real.sqrt C₁ + C₂) * R^(-N)) := by
        gcongr
        exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le)
      _ = _ := by
        have hpow : R ^ s * R ^ (-N) = R ^ (-(M/2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hR]
          congr 1
          dsimp only [N]
          ring
        rw [mul_pow, show (3:ℝ)^s * R^s * ((Real.sqrt C₁ + C₂) * R^(-N)) =
          (3:ℝ)^s * (Real.sqrt C₁ + C₂) * (R^s * R^(-N)) by ring, hpow]
  have hp : (R ^ (-(M/2)))^2 = R ^ (-M) := by
    calc
      _ = R ^ (-(M/2)) * R ^ (-(M/2)) := by rw [pow_two]
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  have hs : ((3 * bandwidth R)^s)^2 * ‖v - z‖^2 ≤
      (3:ℝ)^(s*2) * (Real.sqrt C₁+C₂)^2 * R^(-M) := by
    calc
      _ = ((3 * bandwidth R)^s * ‖v - z‖)^2 := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by unfold bandwidth; positivity) hscale 2
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, hp]
  calc
    _ ≤ 2 * (C₀ * R^(-M)) +
        2 * ((3:ℝ)^(s*2) * (Real.sqrt C₁+C₂)^2 * R^(-M)) := by
      rw [mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h₀ t hR hgap O hmass u q b hb hq).2 (by norm_num))
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by rw [mul_comm s 2]; ring

private theorem opticalTransportSpectrum_zero (a : Aperture d R) (f : Wave) :
    opticalTransportSpectrum a 0 f = f := by
  have h : opticalTransportCorrection a 0 f = 0 := by
    funext p
    simp [opticalTransportCorrection, aperturePullback_zero]
  funext p
  rw [opticalTransportSpectrum, h, Real.fourier_real_eq_integral_exp_smul]
  simp

/-- The ordinary moving-date column satisfies the installed free-plus-optical
equation with a rapid error and the exact carrier subtraction. The rate is
uniform on the same closed flight interval for every port. -/
theorem eventually_drivenFlight_belt_equation (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ {c : Constants} {x : Realized c} {H : ScalarModel.Null.Harmonics} {δ : ℝ}
          (belt : Canonical.RelayBank.Belt x H L δ)
          (u : t.Port) (q : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let v := beltPacket L hR u q
          ∃ e : (Dits L.light.n).E, ‖e‖ ≤ C * R^(-M) ∧
            HasDerivAt (beltPacket L hR u)
              (-Complex.I • (L.light.H v + belt.generator q v - price t u • v) + e) q := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_propagation_graph d U B (2*M) 1
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro c x H δ belt u q hq
  let r := beltFreeDefect L hR u q
  let V := opticalPhase L (L.m q)
  let hf := packet_positiveBand L hR u q
  let v := opticsAnalysis L.light (radialLp hf)
  have hzero : |(0:ℝ)| ≤ B * R := by
    rw [abs_zero]
    exact ((delayedEnergy_law t U hR).2.2 q).1.trans
      (((delayedEnergy_law t U hR).2.2 q).2.trans hmass)
  have hgraph := (h t hR hgap O hmass u q 0 hzero hq).2
  change (∫ p, ‖flightPropagationGraphError L.light hf 0 1 p‖^2) ≤ _ at hgraph
  have hphase : L.light.Z.bounded (forward 1 0) v = v := opticalPhase_zero L v
  simp only [flightPropagationGraphError, opticalTransportSpectrum_zero, pow_one,
    show opticsAnalysis L.light (radialLp hf) = v from rfl, hphase] at hgraph
  have hr : ‖r‖ ≤ Real.sqrt C * R^(-M) :=
    (beltFreeDefect_norm_le L hR u q).trans (sqrt_le_scaled_rpow hC hR hgraph)
  refine ⟨-Complex.I • V r, ?_, ?_⟩
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (V.le_opNorm r).trans (((mul_le_of_le_one_left (norm_nonneg r) (opticalPhase_norm L _))).trans hr)
  · simpa only [smul_add, V, r] using beltPacket_hasDerivAt belt hR u q

end QG.Scalar.Records
