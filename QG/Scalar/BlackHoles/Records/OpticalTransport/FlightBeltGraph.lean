import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticsCompression

/-! The rapid flight error in all fixed frequency graphs on the original
Lebesgue carrier. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalRejectedSpectrum_continuous from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalWeightedLeakage

variable {d : Mesh} {R : ℝ}

/-- The cutoff representative used before analysis in the installed radial basis. -/
def opticalCutSpectrum (a : Aperture d R) (b : ℝ) (f : Wave) : Wave :=
  fun p => (a.η p : ℂ)^1 * opticalTransportSpectrum a b f p

theorem opticalCutSpectrum_positiveBand (a : Aperture d R) (hR : 0 < R) (b : ℝ) {f : Wave}
    (hf : positiveBand f) : positiveBand (opticalCutSpectrum a b f) :=
  opticalTransportSpectrum_cut_positiveBand a hR b hf (k := 1) (by decide)

/-- The actual aperture coordinates of the transported, cutoff packet. -/
def opticalCutCoordinates {a : Aperture d R} (O : Optics a) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) : (Dits O.n).E :=
  opticsAnalysis O (radialLp (opticalCutSpectrum_positiveBand a hR b hf))

/-- The off-aperture component of the exact transported packet in the
chosen whole-line frequency graph. -/
def opticalBeltGraphError {a : Aperture d R} (O : Optics a) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) (s : ℕ) : Wave :=
  fun p => (p : ℂ)^s * (opticalTransportSpectrum a b f p -
    O.V (opticalCutCoordinates O hR b hf) p)

private theorem opticalCutSpectrum_support (a : Aperture d R) (b : ℝ) (f : Wave) :
    tsupport (opticalCutSpectrum a b f) ⊆ Icc (gap d R / 4) (3 * bandwidth R) := by
  refine (closure_mono ?_).trans a.band.2.2.2
  intro p hp
  exact fun hη => hp (by simp [opticalCutSpectrum, hη])

/-- The graph error is the sum of the full-line band rejection and a
bounded-frequency finite-aperture error. The factor is independent of
the finite rank of the optics. -/
theorem opticalBeltGraphError_sq_le {a : Aperture d R} (O : Optics a) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) (s : ℕ)
    (hi : Integrable (fun p => ‖opticalRejectedSpectrum a b f s p‖^2)) :
    let v := radialLp (opticalCutSpectrum_positiveBand a hR b hf)
    let e := opticalBeltGraphError O hR b hf s
    Integrable (fun p => ‖e p‖^2) ∧
      (∫ p, ‖e p‖^2) ≤ 2 * (∫ p, ‖opticalRejectedSpectrum a b f s p‖^2) +
        2 * ((3 * bandwidth R)^s)^2 * ‖v - opticsProjection O v‖^2 := by
  dsimp only
  let g := opticalCutSpectrum a b f
  let hg : positiveBand g := opticalCutSpectrum_positiveBand a hR b hf
  let v := radialLp hg
  let w := opticalCutCoordinates O hR b hf
  let W := O.V w
  let e := opticalBeltGraphError O hR b hf s
  let j := opticalRejectedSpectrum a b f s
  let m := (3 * bandwidth R)^s
  have hm : 0 ≤ m := pow_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le)) _
  have hV : (opticsProjection O v : Wave) =ᵐ[volume] W := by
    rw [← opticsSynthesis_analysis]
    exact opticsSynthesis_ae O w
  have hz : ((v - opticsProjection O v : _ ) : Wave) =ᵐ[volume] g - W := by
    exact (Lp.coeFn_sub _ _).trans ((radialLp_ae hg).sub hV)
  have hL : Integrable (fun p => ‖(v - opticsProjection O v) p‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hD : Integrable (fun p => ‖g p - W p‖^2) :=
    hL.congr (hz.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hnorm : (∫ p, ‖g p - W p‖^2) = ‖v - opticsProjection O v‖^2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (hz.mono fun _ h => (congrArg (fun z : ℂ => ‖z‖^2) h).symm)
  have hb (p : ℝ) : ‖(p : ℂ)^s * (g p - W p)‖ ≤ m * ‖g p - W p‖ := by
    by_cases hp : p ∈ Icc (gap d R / 4) (3 * bandwidth R)
    · have hpos : 0 ≤ p := (div_nonneg (div_nonneg d.positive.2.1.le hR.le) (by norm_num)).trans hp.1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hp.2 s) (norm_nonneg _)
    · have hg0 := image_eq_zero_of_notMem_tsupport
          (fun hx => hp (opticalCutSpectrum_support a b f hx))
      have hW0 := image_eq_zero_of_notMem_tsupport
          (fun hx => hp (optics_radial_support O w hx))
      simp [g, W, hg0, hW0]
  have he (p : ℝ) : e p = j p + (p : ℂ)^s * (g p - W p) := by
    dsimp only [e, j, g, W, opticalBeltGraphError, opticalRejectedSpectrum, opticalCutSpectrum]
    rw [Complex.ofReal_sub, Complex.ofReal_one, pow_one]
    ring
  have hpt (p : ℝ) :
      ‖e p‖^2 ≤ 2 * ‖j p‖^2 + 2 * m^2 * ‖g p - W p‖^2 := by
    let x := ‖j p‖
    let y := m * ‖g p - W p‖
    have hn : ‖e p‖ ≤ x + y := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (hb p) x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc
      _ ≤ (x + y)^2 := hsq
      _ ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
      _ = _ := by dsimp only [x, y]; ring
  have hcont : Continuous e := by
    have hj := opticalRejectedSpectrum_continuous a hR b hf s
    have hs : Continuous (fun p : ℝ => (p : ℂ)^s) := Complex.continuous_ofReal.pow _
    have hw := ((O.unit w w).2.1 0).continuous
    rw [show e = fun p => j p + (p : ℂ)^s * (g p - W p) from funext he]
    exact hj.add (hs.mul ((hg.1 0).continuous.sub hw))
  have hprice := (hi.const_mul (2 : ℝ)).add (hD.const_mul (2 * m^2))
  have hI : Integrable (fun p => ‖e p‖^2) :=
    hprice.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt p)
  refine ⟨hI, (integral_mono hI hprice hpt).trans_eq ?_⟩
  change (∫ p, 2 * ‖j p‖^2 + 2 * m^2 * ‖g p - W p‖^2) =
    2 * (∫ p, ‖j p‖^2) + 2 * m^2 * ‖v - opticsProjection O v‖^2
  rw [integral_add (hi.const_mul _) (hD.const_mul _)]
  simp only [integral_const_mul, hnorm, j]

/-- Every fixed frequency graph of the discarded full-line component
is rapidly small over the entire flight of every port. -/
theorem eventually_drivenFlight_belt_graph_signed (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R → q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let e := opticalBeltGraphError L.light hR b (packet_positiveBand L hR u q) s
          Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R ^ (-M) := by
  obtain ⟨C₀, hC₀, hcut⟩ := eventually_drivenFlight_belt_capture_signed d U B (M + 2 * s)
  obtain ⟨C₁, hC₁, hfreq⟩ := eventually_drivenFlight_frequency_tails_signed d U B M s
  refine ⟨2 * C₁ + 2 * (3 : ℝ)^(2*s) * C₀, by positivity, ?_⟩
  filter_upwards [hcut, hfreq, eventually_ge_atTop (1 : ℝ)] with R hcut hfreq hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hb' hq
  let hf := packet_positiveBand L hR u q
  obtain ⟨hi, htail⟩ := hfreq t hR hgap O hmass u q b hb'
  obtain ⟨he, hbound⟩ := opticalBeltGraphError_sq_le L.light hR b hf s hi
  refine ⟨he, hbound.trans ?_⟩
  have hV := hcut t hR hgap O hmass u q b hb' hq
  have hb : bandwidth R ≤ R := by
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR₁
    have hlog' : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
    exact (div_le_iff₀ hR).mpr (by
      simpa only [pow_two] using mul_le_mul hlog' hlog' hlog hR.le)
  have hprice : ((3 * bandwidth R)^s)^2 ≤ (3 : ℝ)^(2*s) * R^(2*s) := by
    rw [← pow_mul, mul_comm s 2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le))
      (mul_le_mul_of_nonneg_left hb (by norm_num)) _
  have hscale : R^(2*s) * R^(-(M + 2 * s)) = R^(-M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  calc
    _ ≤ 2 * (C₁ * R^(-M)) + 2 * ((3 : ℝ)^(2*s) * R^(2*s)) * (C₀ * R^(-(M + 2*s))) := by
      gcongr
      exact hV
    _ = (2 * C₁ + 2 * (3 : ℝ)^(2*s) * C₀) * R^(-M) := by
      linear_combination (2 * (3 : ℝ)^(2*s) * C₀) * hscale

/-- Graph capture at the actual route mean. -/
theorem eventually_drivenFlight_belt_graph (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let e := opticalBeltGraphError L.light hR (L.m q) (packet_positiveBand L hR u q) s
          Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R ^ (-M) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_belt_graph_signed d U B M s
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  dsimp only
  intro u q hq
  have hm := (delayedEnergy_law t U hR).2.2 q
  have hb : |L.m q| ≤ B * R := by
    change |delayedEnergy t U q| ≤ _
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans hmass
  exact h t hR hgap optics hmass u q (L.m q) hb hq

end QG.Scalar.Records
