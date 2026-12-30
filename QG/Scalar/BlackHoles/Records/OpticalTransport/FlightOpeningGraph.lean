import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpeningCapture

/-! The original sending and receiving syntheses in each fixed frequency graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank
open Canonical.BH.Driven (Refinement)
open private openingBasisLp openingProjection openingProjection_apply from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalRejectedSpectrum_continuous from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalWeightedLeakage
open private opticalCutSpectrum_support from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltGraph

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u : t.Port} {q y δ : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

/-- Smooth synthesis in the original finite radial basis stored in the opening. -/
def openingSynthesis (A : Opening x H L u q y δ) (v : WaveL2) : Wave :=
  ∑ j : Fin A.n, ⟪openingBasisLp A j, v⟫_ℂ • A.basis j

theorem openingSynthesis_ae (A : Opening x H L u q y δ) (v : WaveL2) :
    (openingProjection A v : Wave) =ᵐ[volume] openingSynthesis A v := by
  rw [openingProjection_apply]
  exact (Lp.coeFn_finsetSum _ _).trans <|
    eventuallyEq_sum fun j _ => (Lp.coeFn_smul _ _).trans
      ((radialLp_ae (A.unit j j).1).const_smul _)

private theorem openingSynthesis_continuous (A : Opening x H L u q y δ) (v : WaveL2) :
    Continuous (openingSynthesis A v) := by
  unfold openingSynthesis
  have hc (j : Fin A.n) :
      Continuous (⟪openingBasisLp A j, v⟫_ℂ • A.basis j) :=
    ((A.unit j j).1.1 0).continuous.const_smul _
  have heq : (∑ j : Fin A.n, ⟪openingBasisLp A j, v⟫_ℂ • A.basis j) =
      (fun p : ℝ => ∑ j : Fin A.n, (⟪openingBasisLp A j, v⟫_ℂ • A.basis j) p) := by
    funext p
    rw [Finset.sum_apply]
  rw [heq]
  exact continuous_finsetSum Finset.univ (fun j _ => hc j)

private theorem openingSynthesis_ae_zero_outside_band (A : Opening x H L u q y δ)
    (v : WaveL2) :
    ∀ᵐ p ∂volume, p ∉ Icc (gap d R / 4) (3 * bandwidth R) → openingSynthesis A v p = 0 := by
  have hb (i : Fin A.n) :
      ∀ᵐ p ∂volume, p ∉ Icc (gap d R / 4) (3 * bandwidth R) → A.basis i p = 0 := by
    obtain ⟨r, hr, he⟩ := A.eigen i
    filter_upwards [he] with p hp hout
    have hη : L.slit.η p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hout (L.slit.band.2.2.2 h))
    have hz : QG.Canonical.RelayBank.window L y (A.basis i) p = 0 := by
      simp [QG.Canonical.RelayBank.window, hη]
    change QG.Canonical.RelayBank.window L y (A.basis i) p = (r : ℂ) * A.basis i p at hp
    rw [hz] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left
      (Complex.ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1).ne')
  filter_upwards [ae_all_iff.2 hb] with p hp hout
  unfold openingSynthesis
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => by rw [Pi.smul_apply, hp i hout, smul_zero])

/-- The discarded full-line transported spectrum in a fixed radial frequency power. -/
def opticalOpeningGraphError (A : Opening x H L u q y δ) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) (s : ℕ) : Wave :=
  fun p => (p : ℂ)^s * (opticalTransportSpectrum L.slit b f p -
    openingSynthesis A (radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)) p)

/-- The graph error is the sum of the full-line band rejection and a
bounded-frequency finite-opening error. The factor is independent of
the rank of the installed opening. -/
theorem opticalOpeningGraphError_sq_le (A : Opening x H L u q y δ) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) (s : ℕ)
    (hi : Integrable (fun p => ‖opticalRejectedSpectrum L.slit b f s p‖^2)) :
    let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)
    let e := opticalOpeningGraphError A hR b hf s
    Integrable (fun p => ‖e p‖^2) ∧
      (∫ p, ‖e p‖^2) ≤ 2 * (∫ p, ‖opticalRejectedSpectrum L.slit b f s p‖^2) +
        2 * ((3 * bandwidth R)^s)^2 * ‖v - openingProjection A v‖^2 := by
  dsimp only
  let g := opticalCutSpectrum L.slit b f
  let hg : positiveBand g := opticalCutSpectrum_positiveBand L.slit hR b hf
  let v := radialLp hg
  let W := openingSynthesis A v
  let e := opticalOpeningGraphError A hR b hf s
  let j := opticalRejectedSpectrum L.slit b f s
  let m := (3 * bandwidth R)^s
  have hV : (openingProjection A v : Wave) =ᵐ[volume] W := openingSynthesis_ae A v
  have hz : ((v - openingProjection A v : _ ) : Wave) =ᵐ[volume] g - W := by
    exact (Lp.coeFn_sub _ _).trans ((radialLp_ae hg).sub hV)
  have hL : Integrable (fun p => ‖(v - openingProjection A v) p‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hD : Integrable (fun p => ‖g p - W p‖^2) :=
    hL.congr (hz.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hnorm : (∫ p, ‖g p - W p‖^2) = ‖v - openingProjection A v‖^2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (hz.mono fun _ h => (congrArg (fun z : ℂ => ‖z‖^2) h).symm)
  have hb : ∀ᵐ p : ℝ ∂volume, ‖(p : ℂ)^s * (g p - W p)‖ ≤ m * ‖g p - W p‖ := by
    filter_upwards [openingSynthesis_ae_zero_outside_band A v] with p hW
    by_cases hp : p ∈ Icc (gap d R / 4) (3 * bandwidth R)
    · have hpos : 0 ≤ p := (div_nonneg (div_nonneg d.positive.2.1.le hR.le) (by norm_num)).trans hp.1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hp.2 s) (norm_nonneg _)
    · have hg0 := image_eq_zero_of_notMem_tsupport
          (fun hx => hp (opticalCutSpectrum_support L.slit b f hx))
      have hW0 : W p = 0 := hW hp
      simp [g, W, hg0, hW0]
  have he (p : ℝ) : e p = j p + (p : ℂ)^s * (g p - W p) := by
    dsimp only [e, j, g, opticalOpeningGraphError, opticalRejectedSpectrum, opticalCutSpectrum]
    rw [Complex.ofReal_sub, Complex.ofReal_one, pow_one]
    ring
  have hpt : ∀ᵐ p : ℝ ∂volume,
      ‖e p‖^2 ≤ 2 * ‖j p‖^2 + 2 * m^2 * ‖g p - W p‖^2 := by
    filter_upwards [hb] with p hp
    let x := ‖j p‖
    let y := m * ‖g p - W p‖
    have hn : ‖e p‖ ≤ x + y := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right hp x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc
      _ ≤ (x + y)^2 := hsq
      _ ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
      _ = _ := by dsimp only [x, y]; ring
  have hcont : Continuous e := by
    have hj := opticalRejectedSpectrum_continuous L.slit hR b hf s
    have hs : Continuous (fun p : ℝ => (p : ℂ)^s) := Complex.continuous_ofReal.pow _
    have hw := openingSynthesis_continuous A v
    rw [show e = fun p => j p + (p : ℂ)^s * (g p - W p) from funext he]
    exact hj.add (hs.mul ((hg.1 0).continuous.sub hw))
  have hprice := (hi.const_mul (2 : ℝ)).add (hD.const_mul (2 * m^2))
  have hI : Integrable (fun p => ‖e p‖^2) :=
    hprice.mono' (hcont.norm.pow 2).aestronglyMeasurable
      (hpt.mono fun _ hp => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hI, (integral_mono_ae hI hprice hpt).trans_eq ?_⟩
  change (∫ p, 2 * ‖j p‖^2 + 2 * m^2 * ‖g p - W p‖^2) =
    2 * (∫ p, ‖j p‖^2) + 2 * m^2 * ‖v - openingProjection A v‖^2
  rw [integral_add (hi.const_mul _) (hD.const_mul _)]
  simp only [integral_const_mul, hnorm, j]

/-- Every fixed frequency graph of the discarded full-line component
is rapidly small on both pulse calendars, uniformly in the installed opening. -/
theorem eventually_drivenFlight_opening_graph (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q y : ℝ),
          ((y = 1 ∧ q ∈ Icc (relayLaunchFirst t u) (portTime t u)) ∨
           (y = 4 ∧ q ∈ Icc (relayReadFirst L u) (L.recv u))) →
          ∀ {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
            (A : Opening x H L u q y δ),
            let e := opticalOpeningGraphError A hR (L.m q) (packet_positiveBand L hR u q) s
            Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R ^ (-M) := by
  obtain ⟨C₀, hC₀, hcut⟩ := eventually_drivenFlight_opening_capture d U B (M + 2 * s)
  obtain ⟨C₁, hC₁, hfreq⟩ := eventually_drivenFlight_frequency_tails d U B M s
  refine ⟨2 * C₁ + 2 * (3 : ℝ)^(2*s) * C₀, by positivity, ?_⟩
  filter_upwards [hcut, hfreq, eventually_ge_atTop (1 : ℝ)] with R hcut hfreq hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q y hdate c x H δ A
  let hf := packet_positiveBand L hR u q
  obtain ⟨hi, htail⟩ := hfreq t hR hgap O hmass u q
  obtain ⟨he, hbound⟩ := opticalOpeningGraphError_sq_le A hR (L.m q) hf s hi
  refine ⟨he, hbound.trans ?_⟩
  have hV := hcut t hR hgap O hmass u q y hdate A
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
    _ = (2 * C₁ + 2 * (3 : ℝ)^(2*s) * C₀) * R^(-M) := by
      linear_combination (2 * (3 : ℝ)^(2*s) * C₀) * hscale

end QG.Scalar.Records
