import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltGram
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltEquation
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPropagationGraph
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

/-! The uncut scheduled optical packets on the common dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel hiding character
open ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson
open QG.Scalar.Geometry (amplitudeSpace)
open QG.Scalar.Evaporation (mode_pair)
open private packet_gap from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
open private character character_sub_one character_integral from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private cis_add' cis_conj' from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private beltLegPoint beltLength_pos positiveBand_memLp' from
  QG.Scalar.BlackHoles.Records.OpticalTransport.PhysicalBeltLeg

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

private def packetCharacter (L : Route t) (m : ℤ) (z : ℝ) : ℂ :=
  ((L.packet (d.v * z) ^ 2 : ℝ) : ℂ) * character m z

private theorem packetValue_zero (L : Route t) {y : ℝ}
    (hy : y ∉ Ioo ((-1 : ℝ) / 2) (1 / 2)) : L.packet y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (L.shape.2.1 h)

private theorem packetCharacter_continuous (L : Route t) (m : ℤ) :
    Continuous (packetCharacter L m) := by
  have hp := (L.shape.1.1 0).continuous
  unfold packetCharacter character cis
  fun_prop

private theorem packetCharacter_period (L : Route t) (m : ℤ) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    packetCharacter L m z + packetCharacter L m (z - 1) =
      ((1 / d.v : ℝ) : ℂ) * character m z := by
  have hv := d.positive.2.2.2.2.1.1
  have hpos : 0 < d.v := by linarith
  have hzero (k : ℤ) (hk : k ∉ ({0, -1} : Finset ℤ)) :
      L.packet (d.v * z + (k : ℝ) * d.v) ^ 2 = 0 := by
    suffices hh : d.v * z + (k : ℝ) * d.v ∉ Ioo ((-1 : ℝ) / 2) (1 / 2) by
      rw [packetValue_zero L hh, zero_pow (by decide)]
    intro h
    have hk₀ : k ≠ 0 := fun h => hk (by simp [h])
    have hk₁ : k ≠ -1 := fun h => hk (by simp [h])
    rcases (show k ≤ -2 ∨ 1 ≤ k by omega) with hn | hn
    · have hn' : (k : ℝ) ≤ -2 := by exact_mod_cast hn
      have hz' := mul_le_mul_of_nonneg_left hz.2 hpos.le
      have hk' := mul_le_mul_of_nonneg_right hn' hpos.le
      linarith [h.1]
    · have hn' : (1 : ℝ) ≤ k := by exact_mod_cast hn
      have hz' := mul_nonneg hpos.le hz.1.le
      have hk' := mul_le_mul_of_nonneg_right hn' hpos.le
      linarith [h.2]
  have hs := ((L.shape.2.2 (d.v * z)).tsum_eq.symm.trans (tsum_eq_sum hzero))
  norm_num [Finset.sum_insert] at hs
  have hsum : L.packet (d.v * z) ^ 2 + L.packet (d.v * (z - 1)) ^ 2 = 1 / d.v := by
    rw [mul_sub, mul_one, sub_eq_add_neg]
    simpa only [neg_mul, one_mul, one_div] using hs.symm
  unfold packetCharacter
  rw [character_sub_one, ← add_mul, ← Complex.ofReal_add, hsum]

private theorem packetCharacter_integral (L : Route t) (m : ℤ) :
    (∫ z, packetCharacter L m z) = ((1 / d.v : ℝ) : ℂ) * (if m = 0 then 1 else 0) := by
  have hv := d.positive.2.2.2.2.1.1
  have hpos : 0 < d.v := by linarith
  have hzero (z : ℝ) (hz : z ∉ Ioc (-1 : ℝ) 1) : packetCharacter L m z = 0 := by
    have h : d.v * z ∉ Ioo ((-1 : ℝ) / 2) (1 / 2) := by
      intro h
      apply hz
      refine ⟨?_, ?_⟩
      · by_contra! hz₁
        have hz' := mul_le_mul_of_nonneg_left hz₁ hpos.le
        linarith [h.1]
      · by_contra! hz₂
        have hz' := mul_le_mul_of_nonneg_left hz₂.le hpos.le
        linarith [h.2]
    simp [packetCharacter, packetValue_zero L h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hc := packetCharacter_continuous L m
  calc
    (∫ z in Ioc (-1 : ℝ) 1, packetCharacter L m z) =
        (∫ z in (-1 : ℝ)..0, packetCharacter L m z) + ∫ z in (0 : ℝ)..1, packetCharacter L m z := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ = ∫ z in (0 : ℝ)..1, ((1 / d.v : ℝ) : ℂ) * character m z := by
      have hmove : (∫ z in (-1 : ℝ)..0, packetCharacter L m z) =
          ∫ z in (0 : ℝ)..1, packetCharacter L m (z - 1) := by
        simp [sub_eq_add_neg, intervalIntegral.integral_comp_add_right]
      have hcont : Continuous (fun z : ℝ => packetCharacter L m (z - 1)) := hc.comp (by fun_prop)
      rw [hmove, ← intervalIntegral.integral_add (hcont.intervalIntegrable (μ := volume) 0 1)
        (hc.intervalIntegrable (μ := volume) 0 1)]
      simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_fun measurableSet_Ioc fun z hz =>
        (add_comm _ _).trans (packetCharacter_period L m hz)
    _ = _ := by rw [intervalIntegral.integral_const_mul, character_integral]

private def flightRound (u : t.Port) : ℕ := u.val / t.slots

private theorem portTime_sub_of_index {u v : t.Port} (h : t.index u = t.index v) :
    portTime t v - portTime t u = (((flightRound v : ℤ) - (flightRound u : ℤ) : ℤ) : ℝ) *
      τ₀ d * R := by
  have hn (w : t.Port) : (w.val : ℝ) =
      (t.index w).val + (t.slots : ℝ) * (flightRound w : ℝ) := by
    exact_mod_cast (Nat.mod_add_div w.val t.slots).symm
  have hs : (t.slots : ℝ) ≠ 0 := by exact_mod_cast t.nonempty.ne'
  simp only [portTime, Schedule.date, Int.cast_sub, Int.cast_natCast]
  rw [hn u, hn v, h]
  field_simp
  ring

private theorem eq_of_flightRound_index {u v : t.Port} (h : t.index u = t.index v)
    (hr : flightRound u = flightRound v) : u = v := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change u.val % t.slots = v.val % t.slots at he
  have hu := Nat.mod_add_div u.val t.slots
  have hv := Nat.mod_add_div v.val t.slots
  change u.val / t.slots = v.val / t.slots at hr
  rw [he, hr, hv] at hu
  exact hu.symm

private theorem packet_pair_same_index (L : Route t) (hR : 0 < R)
    {u v : t.Port} (h : t.index u = t.index v) (q : ℝ) :
    waveGram (packet L u q) (packet L v q) = if u = v then 1 else 0 := by
  let g := gap d R
  let p := price t u
  let m : ℤ := (flightRound v : ℤ) - (flightRound u : ℤ)
  let C := g * d.v
  have hg : 0 < g := packet_gap hR
  have hv : 0 < d.v := by linarith [d.positive.2.2.2.2.1.1]
  have hC : 0 < C := mul_pos hg hv
  have hp : price t v = p := by simp [p, price, Schedule.freq, h]
  have hphase (k : ℝ) :
      cis (-(-k * Lw d R - (k - p) * (q - portTime t u))) *
        cis (-k * Lw d R - (k - p) * (q - portTime t v)) =
      character m ((k - p) / C) := by
    rw [← cis_add']
    unfold character
    congr 1
    have htime : C * (portTime t v - portTime t u) = 2 * Real.pi * (m : ℝ) := by
      rw [portTime_sub_of_index h]
      dsimp only [C, g, gap, τ₀]
      field_simp [hR.ne', hv.ne', d.positive.2.1.ne']
      ring
    apply (mul_left_cancel₀ hC.ne')
    calc
      C * _ = (k - p) * (C * (portTime t v - portTime t u)) := by ring
      _ = C * _ := by rw [htime]; field_simp
  have hpt (k : ℝ) : conj (packet L u q k) * packet L v q k =
      (g : ℂ)⁻¹ * packetCharacter L m ((k - p) / C) := by
    have hC' : d.v * ((k - p) / C) = (k - p) / g := by
      dsimp only [C]
      field_simp
    have hs : ((Real.sqrt g : ℝ) : ℂ) ^ 2 = (g : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le]
    simp only [packet, show gap d R = g from rfl, show price t u = p from rfl,
      hp, map_mul, map_div₀, Complex.conj_ofReal, cis_conj', packetCharacter, hC']
    rw [show ∀ f w a b : ℂ, f / w * a * (f / w * b) = (f / w)^2 * (a * b) by
      intros; ring, hphase, div_pow, hs, ← Complex.ofReal_pow]
    ring
  unfold waveGram
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [hpt, integral_const_mul, sub_eq_add_neg _ p]
    rw [integral_add_right_eq_self (fun k : ℝ => packetCharacter L m (k / C)),
      Measure.integral_comp_div, abs_of_pos hC, packetCharacter_integral]
    change (g : ℂ)⁻¹ * ((C : ℂ) * (((1 / d.v : ℝ) : ℂ) * (if m = 0 then 1 else 0))) = _
    have he : m = 0 ↔ u = v := by
      constructor
      · intro hm
        apply eq_of_flightRound_index h
        have hh := sub_eq_zero.mp hm
        exact_mod_cast hh.symm
      · rintro rfl
        exact sub_self _
    rw [if_congr he rfl rfl]
    push_cast [C]
    field_simp
    exact mul_div_cancel_left₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hg.ne')
      (Complex.ofReal_ne_zero.mpr hv.ne'))
  · intro k hk
    rw [image_eq_zero_of_notMem_tsupport (fun h =>
      hk ((packet_positiveBand L hR u q).2.2 h)), map_zero, zero_mul]

private theorem packet_pair_diff_frequency (L : Route t) (hR : 0 < R)
    {u v : t.Port} (h : t.freq u ≠ t.freq v) (q : ℝ) :
    waveGram (packet L u q) (packet L v q) = 0 := by
  unfold waveGram
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro k _
  by_cases hu : packet L u q k = 0
  · simp [hu]
  by_cases hv : packet L v q k = 0
  · simp [hv]
  have hg := packet_gap (d := d) hR
  have ht (w : t.Port) (hw : packet L w q k ≠ 0) :
      (-1 : ℝ) / 2 < (k - price t w) / gap d R ∧ (k - price t w) / gap d R < 1 / 2 := by
    apply L.shape.2.1
    apply subset_tsupport
    intro hzero
    exact hw (by simp [packet, hzero])
  have hU := ht u hu
  have hV := ht v hv
  have h₁ := (lt_div_iff₀ hg).mp hU.1
  have h₂ := (div_lt_iff₀ hg).mp hU.2
  have h₃ := (lt_div_iff₀ hg).mp hV.1
  have h₄ := (div_lt_iff₀ hg).mp hV.2
  rcases lt_or_gt_of_ne h with hl | hl
  · have hl' : (t.freq u : ℝ) + 1 ≤ t.freq v := by exact_mod_cast hl
    have hm := mul_le_mul_of_nonneg_right hl' hg.le
    simp only [price, massLevel] at h₁ h₂ h₃ h₄
    nlinarith
  · have hl' : (t.freq v : ℝ) + 1 ≤ t.freq u := by exact_mod_cast hl
    have hm := mul_le_mul_of_nonneg_right hl' hg.le
    simp only [price, massLevel] at h₁ h₂ h₃ h₄
    nlinarith

/-- The unprojected scheduled modes are exactly orthonormal on any common
date. Different slots use a distinct frequency or harmonic. Distinct rounds
of one slot use the Fourier coefficients of the packet partition of unity. -/
theorem scheduledFlightInput_orthonormal (c : Constants) (H : Harmonics)
    (L : Route t) (hR : 0 < R) (q : ℝ) :
    Orthonormal ℂ (fun u : t.Port =>
      beltLegPoint c H (t.lineAt u) (positiveBand_memLp' (packet_positiveBand L hR u q))) := by
  rw [orthonormal_iff_ite]
  intro u v
  rw [beltLegPoint, beltLegPoint, QG.Scalar.Geometry.amplitudePoint_inner,
    dilate_pair (beltLength_pos c), mode_pair]
  by_cases h : t.lineAt u = t.lineAt v
  · rw [ite_eq_left h]
    by_cases hf : t.freq u = t.freq v
    · have hi : t.index u = t.index v :=
        t.whole.2.1 (Set.mem_univ _) (Set.mem_univ _) (Prod.ext h hf)
      exact packet_pair_same_index L hR hi q
    · rw [packet_pair_diff_frequency L hR hf q, ite_eq_right fun e => hf (congrArg t.freq e)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg t.lineAt e)]


open QG.Canonical.BH.Driven (Refinement)
open private opticalPhase opticalPhase_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private opticalPhase_add opticalPhase_zero from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalPropagation
open private opticalTransportSpectrum_zero from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPropagationGraph
open private radialLp_norm_one from QG.Scalar.BlackHoles.Records.OpticalTransport.ActiveOpeningTransport
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

private def beltPhaseIsometry (L : Route t) (b : ℝ) : (Dits L.light.n).E →ₗᵢ[ℂ] (Dits L.light.n).E where
  toLinearMap := (opticalPhase L b).toLinearMap
  norm_map' v := by
    have contraction (s : ℝ) (w : (Dits L.light.n).E) : ‖opticalPhase L s w‖ ≤ ‖w‖ :=
      ((opticalPhase L s).le_opNorm w).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opticalPhase_norm L s))
    change ‖opticalPhase L b v‖ = ‖v‖
    refine (contraction b v).antisymm ?_
    have he := contraction (-b) (opticalPhase L b v)
    rwa [opticalPhase_add, neg_add_cancel, opticalPhase_zero] at he

private theorem beltInitialLoss_sq (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    let f := radialLp (packet_positiveBand L hR u q)
    ‖f - opticsSynthesis L.light (opticsAnalysis L.light f)‖^2 =
      ∫ k, ‖flightPropagationGraphError L.light (packet_positiveBand L hR u q) 0 0 k‖^2 := by
  dsimp only
  let hf := packet_positiveBand L hR u q
  let f := radialLp hf
  let v := opticsAnalysis L.light f
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (opticsSynthesis L.light v), radialLp_ae hf,
    opticsSynthesis_ae L.light v] with k hd hf' hv
  change ‖(f - opticsSynthesis L.light v) k‖^2 = _
  change (f - opticsSynthesis L.light v) k = f k - opticsSynthesis L.light v k at hd
  rw [hd, hf', hv]
  simp only [flightPropagationGraphError, pow_zero, one_mul, opticalTransportSpectrum_zero]
  have he : L.light.Z.bounded (forward 1 0) v = v := opticalPhase_zero L v
  rw [he]

private theorem beltPacket_gram_error (L : Route t) (hR : 0 < R) (u v : t.Port) (q : ℝ)
    {ε : ℝ}
    (hu : let f := radialLp (packet_positiveBand L hR u q)
      ‖f - opticsSynthesis L.light (opticsAnalysis L.light f)‖ ≤ ε)
    (hv : let f := radialLp (packet_positiveBand L hR v q)
      ‖f - opticsSynthesis L.light (opticsAnalysis L.light f)‖ ≤ ε) :
    ‖⟪beltPacket L hR u q, beltPacket L hR v q⟫_ℂ -
      waveGram (packet L u q) (packet L v q)‖ ≤ 2 * ε := by
  let f := radialLp (packet_positiveBand L hR u q)
  let g := radialLp (packet_positiveBand L hR v q)
  let P := (opticsSynthesis L.light).toContinuousLinearMap.comp (opticsAnalysis L.light)
  let U := beltPhaseIsometry L (L.m q)
  have hf₁ : ‖f‖ = 1 := radialLp_norm_one (packet_unitWave L hR u q)
  have hg₁ : ‖g‖ = 1 := radialLp_norm_one (packet_unitWave L hR v q)
  have hP (w : ℝ →₂[volume] ℂ) : ‖P w‖ ≤ ‖w‖ :=
    ((opticsSynthesis L.light).norm_map (opticsAnalysis L.light w)).trans_le
      (opticsAnalysis_norm_le L.light w)
  change ‖f - P f‖ ≤ ε at hu
  change ‖g - P g‖ ≤ ε at hv
  change ‖⟪U (opticsAnalysis L.light f), U (opticsAnalysis L.light g)⟫_ℂ - _‖ ≤ _
  rw [U.inner_map_map, ← (opticsSynthesis L.light).inner_map_map,
    ← radialLp_inner (packet_positiveBand L hR u q) (packet_positiveBand L hR v q)]
  change ‖⟪P f, P g⟫_ℂ - ⟪f, g⟫_ℂ‖ ≤ _
  rw [show ⟪P f, P g⟫_ℂ - ⟪f, g⟫_ℂ = ⟪P f, P g - g⟫_ℂ + ⟪P f - f, g⟫_ℂ by
    simp only [inner_sub_right, inner_sub_left]; abel]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (P f) (P g - g)).trans
    (mul_le_mul ((hP f).trans_eq hf₁) (by simpa only [norm_sub_rev] using hv)
      (norm_nonneg _) zero_le_one)
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (P f - f) g).trans
    (mul_le_mul (by simpa only [norm_sub_rev] using hu) hg₁.le (norm_nonneg _)
      ((norm_nonneg _).trans hu))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- On the original simultaneously active flight list, the actual mounted
finite columns have rapid Gram defect before any polar correction. The
constant is uniform in both ports, the common date and the finite rank. -/
theorem eventually_occupiedBelt_column_gram (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ (c : Constants) (H : Harmonics) (u v : t.Port) (q : ℝ),
          q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          q ∈ Icc (relayLaunchFirst t v) (L.recv v) →
          ‖⟪occupiedBeltLeg c H L hR u q, occupiedBeltLeg c H L hR v q⟫_ℂ -
            (if u = v then 1 else 0)‖ ≤ C * R^(-M) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_propagation_graph d U B (2*M) 0
  refine ⟨2 * √C, by positivity, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro c H u v q hu hv
  have hb : |(0 : ℝ)| ≤ B * R := by
    rw [abs_zero]
    exact ((delayedEnergy_law t U hR).2.2 q).1.trans
      (((delayedEnergy_law t U hR).2.2 q).2.trans hmass)
  have hpoint (j : t.Port) (hj : q ∈ Icc (relayLaunchFirst t j) (L.recv j)) :
      let f := radialLp (packet_positiveBand L hR j q)
      ‖f - opticsSynthesis L.light (opticsAnalysis L.light f)‖ ≤ √C * R^(-M) := by
    dsimp only
    rw [← Real.sqrt_sq (norm_nonneg (_ - _))]
    exact sqrt_le_scaled_rpow hC hR ((beltInitialLoss_sq L hR j q).trans_le
      (h t hR hgap O hmass j q 0 hb hj).2)
  simp only [occupiedBeltLeg]
  rw [physicalBeltSynthesis_inner]
  by_cases hi : t.lineAt u = t.lineAt v
  · rw [ite_eq_left hi]
    have he : waveGram (packet L u q) (packet L v q) = if u = v then 1 else 0 := by
      have hh := (orthonormal_iff_ite.mp (scheduledFlightInput_orthonormal c H L hR q)) u v
      rw [beltLegPoint, beltLegPoint, QG.Scalar.Geometry.amplitudePoint_inner,
        dilate_pair (beltLength_pos c), mode_pair, ite_eq_left hi] at hh
      exact hh
    rw [← he, mul_assoc]
    exact beltPacket_gram_error L hR u v q (hpoint u hu) (hpoint v hv)
  · rw [ite_eq_right hi, ite_eq_right fun e => hi (congrArg t.lineAt e), sub_zero, norm_zero]
    positivity

end QG.Scalar.Records
