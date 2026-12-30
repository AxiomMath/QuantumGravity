import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCappedFrameGraph
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

/-! Bounded laboratory energy moments of the exact first-kick frame. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private normAmp_strength shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

variable {c : Constants} {x : Realized c}

private theorem outgoing_centre_norm (A : Shear c) {f : Amp} (hf : Annular f) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ N ≥ (0 : ℝ), ∀ {L b : ℝ}, 1 ≤ L → L*b^2 ≤ B →
      normAmp (rareReturnOutgoingFirstKickCentre A f L b) ≤ N * Real.sqrt L := by
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨D, hD, hDrift⟩ := rareReturn_closing_two_annular_drift_bound A hδ hM
  let N₀ := normAmp f
  let N₁ := D * |(-1/c.hbar : ℝ)| * (2*N₀)^2 * B
  have hN₀ : 0 ≤ N₀ := Real.sqrt_nonneg _
  have hN₁ : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  refine ⟨Real.sqrt B*N₀ + N₁, by positivity, ?_⟩
  intro L b hL hb
  have hL₀ := zero_lt_one.trans_le hL
  let a : Amp := (L*b) • dilate L f
  let drift := (A.form (shift a)).drift (-1/c.hbar)
  have ha : Amplitude a := line_valid (dilate_valid hL₀ hf.1) _
  obtain ⟨_, _, hgBand, _, _, _⟩ := closing_nonlinear_lab_inputs hf.1 hAnn 0 hL₀
  have hLabel : a = (b : ℂ) • (L • dilate L f) := by
    change ((↑(L*b) : ℂ) • dilate L f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ) (b : ℂ)]
  have haBand (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : a k = 0 := by
    rw [hLabel]
    simp only [Pi.smul_apply, show (L • dilate L f) k = 0 from hgBand k hk, smul_zero]
  have haN : normAmp a = |L*b| * N₀ := normAmp_strength hL₀ hf.1 b
  have hAbs : |L*b| ≤ Real.sqrt B * Real.sqrt L := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    simp only [sq_abs, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hL₀.le]
    nlinarith [mul_le_mul_of_nonneg_left hb hL₀.le]
  have hdN : ‖drift‖ ≤ N₁ := by
    calc
      _ ≤ (D/L) * |(-1/c.hbar : ℝ)| * ‖shift a‖^2 :=
        (hDrift hL₀ (shift a) _ (shift_support ha haBand)).1
      _ ≤ (D/L) * |(-1/c.hbar : ℝ)| * (2*normAmp a)^2 := by
        gcongr
        exact shift_bound ha
      _ = D * |(-1/c.hbar : ℝ)| * (2*N₀)^2 * (L*b^2) := by
        simp only [haN, mul_pow, sq_abs]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum : Amplitude (a + configuration drift) := amplitude_add ha (config_valid _)
  change normAmp (a + configuration drift) ≤ _
  rw [← ampLp_norm hsum, ampLp_add ha (config_valid _)]
  calc
    _ ≤ ‖ampLp a‖ + ‖ampLp (configuration drift)‖ := norm_add_le _ _
    _ = normAmp a + ‖drift‖ := by
      rw [ampLp_norm ha, ampLp_norm (config_valid _), normAmp_configuration]
    _ ≤ (Real.sqrt B*N₀)*Real.sqrt L + N₁ :=
      add_le_add ((haN ▸ mul_le_mul_of_nonneg_right hAbs hN₀).trans_eq (by ring)) hdN
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hN₁ (Real.one_le_sqrt.mpr hL))

private theorem outgoing_scaling_absorbs_moment (S : Sectors x.H)
    {T : ℝ} (hT : 0 < T) (m : ℕ) {v z : x.H.E}
    (hz : Graph ((S.fock c.hbar).energy.power m) v z) :
    (S.fock c.hbar).energy.graphBound m (S.scaling T v)
      ((2 : ℝ)^(m : ℝ) * (‖v‖ + T⁻¹^(m : ℝ)*‖z‖)) := by
  let E := (S.fock c.hbar).energy
  let g := radialFockEnergySymbol 0 (m : ℝ)
  have he : ∀ᵐ e ∂E.law v, ‖g e‖ ≤ 1 * ‖powerSymbol m e‖ := by
    filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative v] with e he
    simp only [g, radialFockEnergySymbol, zero_add, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+e) _), one_mul]
    exact Real.rpow_le_rpow he (by linarith) (Nat.cast_nonneg m)
  obtain ⟨y, hy, hyn⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 _) (powerMeas _) hz
    zero_le_one he
  have hScale : S.scaling (T⁻¹) = (S.scaling T).symm := by
    apply LinearIsometryEquiv.ext
    intro u
    apply (S.scaling T).injective
    rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_compose hT (inv_pos.mpr hT),
      mul_inv_cancel₀ hT.ne', S.scaling_one]
  obtain ⟨u, hu, hun⟩ := rareReturn_radial_comoving_of_homogeneous c S
    (inv_pos.mpr hT) (Nat.cast_nonneg m) hy
  rw [hScale, LinearIsometryEquiv.symm_symm] at hu
  rw [one_mul] at hyn
  exact ⟨u, hu, hun.trans (by gcongr)⟩

/-- In an intermediate dilation, a label of norm at most (N t^4) and
momentum at most (M/t^5) displaces a unit energy ball. Dilating the
result by (t^3) pays its order-(m) graph cost. -/
private theorem outgoing_soft_displacement_power (S : Sectors x.H) (m : ℕ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C ≥ (0 : ℝ), ∀ {t : ℝ}, 1 ≤ t → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, g k ≠ 0 → ‖k‖ ≤ M/t^5) → normAmp g ≤ N*t^4 →
      ∀ {v : x.H.E}, (S.fock c.hbar).energy.P (Iic 1) v = v →
      (S.fock c.hbar).energy.graphBound m (S.scaling (t^3) (S.displacement g v)) (C*‖v‖) := by
  obtain ⟨D, hD, hMove⟩ := moving_displacement_power_polynomial_without_infrared S c.quantum m
  let W := c.hbar*(1+M)^(m+1)*(M+M^(1/4 : ℝ))
  let C₀ := 3 + D*(W*N) + c.hbar*M*N^2
  have hW : 0 ≤ W := by dsimp [W]; positivity [c.quantum]
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity [c.quantum]
  refine ⟨(2 : ℝ)^m * (1 + C₀^m*2^m), by positivity, ?_⟩
  intro t ht g hg hs hgN v hv
  let ω (k : Space3) := c.hbar * ‖k‖
  let E := (S.fock c.hbar).energy
  have ht₀ := zero_lt_one.trans_le ht
  have hωm : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := by dsimp [ω]; positivity [c.quantum]
  have hSupport (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ M/t^5) : r ≤ M/t ∧ r^(1/4 : ℝ) ≤ M^(1/4 : ℝ)/t := by
    have hle : r ≤ M/t^4 := hr'.trans (div_le_div_of_nonneg_left hM (by positivity)
      (by simpa only [show (5 : ℕ) = 4+1 by decide, pow_succ] using
        le_mul_of_one_le_right (pow_nonneg ht₀.le 4) ht))
    refine ⟨hle.trans (div_le_div_of_nonneg_left hM ht₀ ?_), ?_⟩
    · simpa only [pow_one] using pow_le_pow_right₀ ht (show (1 : ℕ) ≤ 4 by decide)
    · refine (Real.rpow_le_rpow hr hle (by norm_num)).trans_eq ?_
      rw [Real.div_rpow hM (pow_nonneg ht₀.le _), ← Real.rpow_natCast, ← Real.rpow_mul ht₀.le]
      norm_num
  have hω : Amplitude (weightAmp ω g) ∧
      normAmp (weightAmp ω g) ≤ (c.hbar*(M/t^5))*normAmp g :=
    closing_weighted_amplitude hg hωm (by positivity [c.quantum]) (hs.mono fun k hk hn => by
      rw [abs_of_nonneg (hω₀ k)]
      exact mul_le_mul_of_nonneg_left (hk hn) c.quantum.le)
  have hWeighted (j : ℕ) (hj : j ≤ m+1) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤ (W/t)*normAmp g := by
    apply closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight j))
      (by positivity)
    filter_upwards [hs] with k hk hn
    let r := ‖k‖
    have hr : 0 ≤ r := norm_nonneg _
    obtain ⟨hr₁, hr₂⟩ := hSupport r hr (hk hn)
    have hrM : r ≤ M := hr₁.trans (div_le_self hM ht)
    have hLabel : 0 ≤ labelWeight j k := by unfold labelWeight; positivity
    change |ω k * labelWeight j k| ≤ W/t
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) hLabel)]
    have he : r * (1+r^(-3/4 : ℝ)) = r+r^(1/4 : ℝ) := by
      by_cases hz : r = 0
      · simp [hz]
      · rw [mul_add, mul_one]
        congr 1
        calc
          _ = r^(1 : ℝ)*r^(-3/4 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne hr (Ne.symm hz))]; norm_num
    calc
      ω k * labelWeight j k = c.hbar*(1+r)^j*(r*(1+r^(-3/4 : ℝ))) := by
        dsimp only [ω, labelWeight, r]
        ring
      _ = c.hbar*(1+r)^j*(r+r^(1/4 : ℝ)) := by rw [he]
      _ ≤ c.hbar*(1+M)^(m+1)*(M/t+M^(1/4 : ℝ)/t) := by
        have hh : (1+r)^j ≤ (1+M)^(m+1) :=
          (pow_le_pow_left₀ (by positivity) (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith) hj)
        gcongr <;> positivity [c.quantum]
      _ = W/t := by dsimp only [W]; ring
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he : weightAmp ω (weightAmp (labelWeight 1) g) =
        weightAmp (fun k => ω k * labelWeight 1 k) g := by
      funext k i
      simp [weightAmp, mul_assoc]
    rw [he]
    exact (hWeighted 1 (by omega)).1
  have hStone (j : ℕ) (hj : j < m) :
      let a := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)
      Amplitude a ∧ normAmp a ≤ (W*N)*t^3 := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨ha, han⟩ := hWeighted (j+1) (by omega)
    have ha' := amplitude_smul Complex.I ha
    refine ⟨ha', ?_⟩
    rw [← ampLp_norm ha', ampLp_smul _ ha, norm_smul, Complex.norm_I, one_mul, ampLp_norm ha]
    exact han.trans ((mul_le_mul_of_nonneg_left hgN (by positivity)).trans_eq (by
      field_simp))
  have hMean : normAmp g * normAmp (weightAmp ω g) ≤ c.hbar*M*N^2*t^3 := by
    calc
      _ ≤ (c.hbar*(M/t^5))*(normAmp g)^2 := by
        rw [pow_two, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hω.2 (Real.sqrt_nonneg _)
      _ ≤ (c.hbar*(M/t^5))*(N*t^4)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgN 2)
          (by positivity [c.quantum])
      _ = _ := by field_simp
  obtain ⟨z, hz, hzn⟩ := positivePower_of_upper_support E (S.energyScale c.quantum).nonnegative
    (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 1) (v := v) (by
      change ∀ᵐ e ∂E.law v, e ∈ Iic (1 : ℝ)
      conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨y, hy, hyn⟩ := hMove hg hω.1 hω₁ ((W*N)*t^3) (by positivity) hStone hz
  have hy' : ‖y‖ ≤ (C₀*t^3)^m * ((2 : ℝ)^m*‖v‖) := by
    apply hyn.trans
    have hcost : 3 + D*(W*N*t^3) + normAmp g * normAmp (weightAmp ω g) ≤ C₀*t^3 := by
      have hthree := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 3) (one_le_pow₀ ht (n := 3))
      calc
        _ ≤ 3*t^3 + D*(W*N*t^3) + (c.hbar*M*N^2*t^3) :=
          add_le_add (add_le_add hthree le_rfl) hMean
        _ = _ := by dsimp only [C₀]; ring
    exact mul_le_mul (pow_le_pow_left₀ (by unfold normAmp; positivity) hcost m)
      (by simpa only [show (1:ℝ)+1=2 by norm_num, Real.rpow_natCast] using hzn)
      (norm_nonneg _) (by positivity)
  obtain ⟨z', hz', hzn'⟩ := outgoing_scaling_absorbs_moment S (show 0 < t^3 by positivity) m hy
  refine ⟨z', hz', hzn'.trans ?_⟩
  rw [(S.displacement g).norm_map, Real.rpow_natCast, Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ)^m * (‖v‖ + (t^3)⁻¹^m * ((C₀*t^3)^m * ((2 : ℝ)^m*‖v‖))) := by gcongr
    _ = _ := by
      rw [mul_pow, ← mul_assoc ((t^3)⁻¹^m), mul_left_comm ((t^3)⁻¹^m), ← mul_pow,
        inv_mul_cancel₀ (pow_ne_zero _ ht₀.ne'), one_pow, mul_one]
      ring

/-- Exact capped first-kick frames have uniformly bounded laboratory
moments at every fixed order throughout a bounded-count window. -/
theorem rareReturn_outgoing_capped_frame_moments (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f) {B η : ℝ}
    (hB : 0 ≤ B) (hη : η < 1/2) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B →
      ∀ {w : x.H.E}, x.F.energy.P (Iic (R*L^η)) w = w →
        x.F.energy.graphBound m (rareReturnOutgoingFirstKickFrame A S f L b w) (C*‖w‖) := by
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨N, hN, hNorm⟩ := outgoing_centre_norm A hf hB
  obtain ⟨C, hC, hMove⟩ := outgoing_soft_displacement_power S m (show 0 ≤ 2*M by positivity) hN
  refine ⟨C, hC, ?_⟩
  intro L R b hL hR hRup hb w hw
  let t := L^(1/8 : ℝ)
  let T := t^3
  let E := (S.fock c.hbar).energy
  let a := rareReturnOutgoingFirstKickCentre A f L b
  let g := dilate T⁻¹ a
  let v := (S.scaling T).symm (S.scaling L w)
  have hL₀ := zero_lt_one.trans_le hL
  have ht : 1 ≤ t := Real.one_le_rpow hL (by norm_num)
  have ht₀ := zero_lt_one.trans_le ht
  have hT : 0 < T := by dsimp only [T]; positivity
  have ht8 : t^8 = L := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have ht4 : Real.sqrt L = t^4 := by
    rw [← ht8, show (8 : ℕ) = 4*2 by decide, pow_mul, Real.sqrt_sq (pow_nonneg ht₀.le _)]
  have hT_L : T/L = (t^5)⁻¹ := by
    rw [← ht8]
    dsimp only [T]
    field_simp
  obtain ⟨ha, haS⟩ := rareReturn_outgoing_first_kick_centre_support A hf.1 hδ hM hL₀ hAnn b
  have hg := dilate_valid (inv_pos.mpr hT) ha
  have hgN : normAmp g ≤ N*t^4 := by
    simpa only [g, normAmp, dilate_pair (inv_pos.mpr hT), ← ht4] using hNorm hL hb
  have hgS : ∀ᵐ k ∂volume, g k ≠ 0 → ‖k‖ ≤ 2*M/t^5 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hT.ne')).ae haS] with k hk hne
    by_contra! h
    have hk' : 2*M/L < ‖T⁻¹ • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), mul_comm T⁻¹,
        ← div_eq_mul_inv, lt_div_iff₀ hT]
      rwa [div_mul_eq_mul_div, mul_div_assoc, hT_L, ← div_eq_mul_inv]
    have hz : a (T⁻¹ • k) = 0 := hk hk'
    exact hne (by funext i; simp [g, dilate, hz])
  have hLab : E.P (Iic (R*L^η/L)) (S.scaling L w) = S.scaling L w := by
    have h := rareReturn_reached_comoving_cap S hF hL₀ (R*L^η) (x.F.scaling L w)
    rw [LinearIsometryEquiv.symm_apply_apply, hw, hF] at h
    exact h.symm
  have hVcap : E.P (Iic (T*(R*L^η/L))) v = v := by
    have h := rareReturn_reached_comoving_cap S hF hT (T*(R*L^η/L)) (S.scaling L w)
    rw [hF, mul_div_cancel_left₀ _ hT.ne', hLab] at h
    change S.scaling T (E.P (Iic (T*(R*L^η/L))) v) = S.scaling L w at h
    exact (S.scaling T).injective (h.trans (LinearIsometryEquiv.apply_symm_apply _ _).symm)
  have hCap : T*(R*L^η/L) ≤ 1 := by
    have hReta : R*L^η ≤ L^(1/100+η : ℝ) := by
      rw [Real.rpow_add hL₀]
      exact mul_le_mul_of_nonneg_right hRup (Real.rpow_nonneg hL₀.le _)
    have hZ : L^(1/100+η : ℝ) ≤ t^5 := by
      have he : t^5 = L^(5/8 : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
        norm_num
      rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    calc
      _ = (R*L^η)*(T/L) := by ring
      _ = (R*L^η)/t^5 := by rw [hT_L, div_eq_mul_inv]
      _ ≤ _ := (div_le_one (by positivity)).mpr (hReta.trans hZ)
  have hv : E.P (Iic 1) v = v := by
    conv_lhs => rw [← hVcap]
    change (E.P (Iic 1) * E.P (Iic (T*(R*L^η/L)))) v = v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr (Iic_subset_Iic.mpr hCap)]
    exact hVcap
  obtain ⟨z, hz, hzn⟩ := hMove ht hg hgS hgN hv
  have hEq : S.scaling T (S.displacement g v) = rareReturnOutgoingFirstKickFrame A S f L b w := by
    rw [S.scaling_displacement hT hg]
    dsimp only [g, v, rareReturnOutgoingFirstKickFrame, LinearIsometryEquiv.trans_apply]
    rw [dilate_inverse hT, LinearIsometryEquiv.apply_symm_apply, hF]
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [hF, ← hEq]
    exact hz
  · simpa only [v, LinearIsometryEquiv.norm_map] using hzn

end QG.Scalar.Fields
