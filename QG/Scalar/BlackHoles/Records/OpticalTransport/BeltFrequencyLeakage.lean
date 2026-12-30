import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltFrequencySpatial
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltEquation

/-! The part of the occupied free graph outside the original finite belt. -/

noncomputable section
open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven (Refinement)
open private opticalSchwartzMomentum opticalSchwartzMomentum_eq from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm
open private momentum momentum_apply optical_momentum_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticalPhase from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private lp_sq_eq from QG.Scalar.BlackHoles.Records.OpticalTransport.TransportedBeltProjection
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {a : Aperture d R}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

private theorem bandMomentum_norm_le (O : Optics a) (hR : 0 < R) (v : (Dits O.n).E) :
    ‖radialLp (optical_momentum_band (O.unit v v).2)‖ ≤ 3 * bandwidth R * ‖v‖ := by
  let w := radialLp (optical_momentum_band (O.unit v v).2)
  let z := opticsSynthesis O v
  have hB : 0 ≤ 3 * bandwidth R := by unfold bandwidth; positivity
  have h := Lp.norm_le_norm_of_ae_le (f := w) (g := (3 * bandwidth R) • z) (by
    filter_upwards [radialLp_ae (optical_momentum_band (O.unit v v).2),
      opticsSynthesis_ae O v, Lp.coeFn_smul (3 * bandwidth R) z] with p hw hz hs
    rw [hw, hs, Pi.smul_apply, hz, momentum_apply, norm_smul, Real.norm_of_nonneg hB]
    by_cases hp : p ∈ Set.Icc (gap d R / 4) (3 * bandwidth R)
    · have hp₀ : 0 ≤ p :=
        (div_nonneg (div_nonneg d.positive.2.1.le hR.le) (by norm_num)).trans hp.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp₀]
      exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)
    · have hz := image_eq_zero_of_notMem_tsupport
        (fun h => hp (optics_radial_support O v h))
      rw [hz, mul_zero, norm_zero, mul_zero])
  rwa [norm_smul, Real.norm_of_nonneg hB, (opticsSynthesis O).norm_map] at h

private theorem opticsProjection_residual_add_bound (O : Optics a) (v w : WaveL2) :
    ‖v - opticsProjection O v‖ ≤ ‖w - opticsProjection O w‖ + 2 * ‖v - w‖ := by
  simp only [← opticsSynthesis_analysis]
  let P := (opticsSynthesis O).toContinuousLinearMap.comp (opticsAnalysis O)
  change ‖v - P v‖ ≤ ‖w - P w‖ + 2 * ‖v - w‖
  rw [show v - P v = (w - P w) + ((v - w) - P (v - w)) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
  have h : ‖P (v - w)‖ ≤ ‖v - w‖ := by
    change ‖opticsSynthesis O (opticsAnalysis O (v - w))‖ ≤ _
    rw [(opticsSynthesis O).norm_map]
    exact opticsAnalysis_norm_le _ _
  linarith

private theorem beltMomentum_graph_dist (L : Route t) (hR : 0 < R)
    (u : t.Port) (q : ℝ) (G : 𝓢(ℝ, ℂ))
    (hG : (G : Wave) = opticalTransportSpectrum L.slit (L.m q) (packet L u q)) :
    let f := opticalSchwartzMomentum G
    let v := beltPacket L hR u q
    let w := radialLp (optical_momentum_band (L.light.unit v v).2)
    ‖f.toLp 2 volume - w‖^2 =
      ∫ p, ‖flightPropagationGraphError L.light (packet_positiveBand L hR u q) (L.m q) 1 p‖^2 := by
  dsimp only
  let f := opticalSchwartzMomentum G
  let v := beltPacket L hR u q
  let hw := optical_momentum_band (L.light.unit v v).2
  let w := radialLp hw
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (f.toLp 2 volume) w, (f.memLp 2 volume).coeFn_toLp,
    radialLp_ae hw] with p h₀ h₁ h₂
  change ‖(f.toLp 2 volume - w) p‖^2 = _
  change (f.toLp 2 volume - w) p = (f.toLp 2 volume) p - w p at h₀
  change (f.toLp 2 volume) p = f p at h₁
  rw [h₀, h₁, h₂, show f p = momentum (G : Wave) p from congrFun (opticalSchwartzMomentum_eq G) p,
    hG, momentum_apply, momentum_apply]
  simp only [flightPropagationGraphError, pow_one]
  rw [mul_sub]
  rfl

private theorem weightedSlit_band (a : Aperture d R) (hR : 0 < R)
    (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : 0 < m) :
    positiveBand (fun p => (a.η p : ℂ)^m * f p) := by
  have hs : (tsupport fun p => (a.η p : ℂ)^m * f p) ⊆ tsupport a.η := by
    apply closure_mono
    intro p hp hzero
    exact hp (by simp [hzero, Nat.ne_of_gt hm])
  have hI := hs.trans a.band.2.2.2
  exact ⟨fun n => ((Complex.ofRealCLM.contDiff.comp (a.band.1 n)).pow m).mul (f.smooth n),
    isCompact_Icc.of_isClosed_subset isClosed_closure hI,
    fun p hp => (div_pos (div_pos d.positive.2.1 hR) (by norm_num)).trans_le (hI hp).1⟩

set_option maxHeartbeats 2200000 in
/-- Uniform rapid norm of the free frequency outside the finite aperture
on the exact transported coefficient column throughout its flight. -/
theorem eventually_drivenFlight_belt_frequency_leak (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ (u : t.Port) (q : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let w := radialLp (optical_momentum_band (O.unit (beltPacket L hR u q)
            (beltPacket L hR u q)).2)
          ‖w - opticsProjection O w‖ ≤ C * R^(-M) := by
  let N := max M 0
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_drivenFlight_momentum_spatial_tail d U B (2*(2*N+1))
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_drivenFlight_frequency_tails d U B (2*(2*N+1)) 1
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_drivenFlight_propagation_graph d U B (2*N) 1
  let D := √C₀ + 2 * √C₁
  let T := 8 * (3 + √C₂) * D
  refine ⟨√T + 2 * √C₁ + 2 * √C₂, by positivity, ?_⟩
  filter_upwards [h₀, h₁, h₂, eventually_ge_atTop (1:ℝ)] with R h₀ h₁ h₂ hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q hq
  let b := L.m q
  let v := beltPacket L hR u q
  let w := radialLp (optical_momentum_band (O.unit v v).2)
  let hf := packet_positiveBand L hR u q
  obtain ⟨G, hG⟩ := opticalTransportSpectrum_schwartz L.slit hR b hf
  let f := opticalSchwartzMomentum G
  let hv := weightedSlit_band L.slit hR f (m := 1) (by decide)
  let hw := weightedSlit_band L.slit hR f (m := 2) (by decide)
  let z := radialLp hv
  have hF (p : ℝ) : f p = momentum (opticalTransportSpectrum L.slit b (packet L u q)) p := by
    change opticalSchwartzMomentum G p = _
    rw [show opticalSchwartzMomentum G p = momentum (G : Wave) p from
      congrFun (opticalSchwartzMomentum_eq G) p, hG]
  have hA : (∫ z in (apertureSpatialWindow d R)ᶜ, ‖Bplus (f : Wave) z‖^2) ≤
      C₀ * R^(-(2*(2*N+1))) := by
    rw [show (f : Wave) = _ from funext hF]
    exact h₀ t hR hgap O hmass u q b hq
  have hE : (∫ p, ‖(1 - (L.slit.η p : ℂ)) * f p‖^2) ≤
      C₁ * R^(-(2*(2*N+1))) := by
    have he (p : ℝ) : (1 - (L.slit.η p : ℂ)) * f p =
        opticalRejectedSpectrum L.slit b (packet L u q) 1 p := by
      rw [hF, momentum_apply, opticalRejectedSpectrum, pow_one, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    simp_rw [he]
    exact (h₁ t hR hgap O hmass u q).2
  have hη : ‖f.toLp 2 volume - z‖ ≤ √C₁ * R^(-(2*N+1)) := by
    have hs : ‖f.toLp 2 volume - z‖^2 = ∫ p, ‖(1 - (L.slit.η p : ℂ)) * f p‖^2 := by
      rw [L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (f.toLp 2 volume) z, (f.memLp 2 volume).coeFn_toLp,
        radialLp_ae hv] with p h₀ h₁ h₂
      change (f.toLp 2 volume - z) p = (f.toLp 2 volume) p - z p at h₀
      change (f.toLp 2 volume) p = f p at h₁
      change z p = (L.slit.η p : ℂ)^1 * f p at h₂
      rw [h₀, h₁, h₂, pow_one, sub_mul, one_mul]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (sqrt_le_scaled_rpow hC₁ hR (hs.trans_le hE))
  have hb : |b| ≤ B * R := by
    have hm := (delayedEnergy_law t U hR).2.2 q
    change |delayedEnergy t U q| ≤ _
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans hmass
  have hd : ‖f.toLp 2 volume - w‖ ≤ √C₂ * R^(-N) := by
    have hs := (beltMomentum_graph_dist L hR u q G hG).trans_le
      ((h₂ t hR hgap O hmass u q b hb hq).2)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (sqrt_le_scaled_rpow hC₂ hR hs)
  have hBW : bandwidth R ≤ R := by
    have hlog := Real.log_nonneg hR₁
    have hlog' := (Real.log_le_sub_one_of_pos hR).trans (by linarith : R-1 ≤ R)
    exact (div_le_iff₀ hR).mpr (by
      simpa only [pow_two] using mul_le_mul hlog' hlog' hlog hR.le)
  have hN : 0 ≤ N := le_max_right _ _
  have hRN : R^(-N) ≤ R := by
    exact (Real.rpow_le_rpow_of_exponent_le hR₁ (show -N ≤ (1 : ℝ) by linarith)).trans_eq
      (Real.rpow_one R)
  have hnorm : ‖f.toLp 2 volume‖ ≤ (3 + √C₂) * R := by
    calc
      _ ≤ ‖w‖ + ‖f.toLp 2 volume - w‖ := by
        calc
          _ = ‖(f.toLp 2 volume - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans_eq (add_comm _ _)
      _ ≤ 3 * bandwidth R * ‖v‖ + √C₂ * R^(-N) :=
        add_le_add (bandMomentum_norm_le O hR v) hd
      _ ≤ 3 * R + √C₂ * R :=
        add_le_add ((mul_le_of_le_one_right (by unfold bandwidth; positivity)
          (beltPacket_norm_le L hR u q)).trans (mul_le_mul_of_nonneg_left hBW (by norm_num)))
          (mul_le_mul_of_nonneg_left hRN (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hproj : ‖z - opticsProjection O z‖ ≤ √T * R^(-N) := by
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (sqrt_le_scaled_rpow (by positivity) hR ?_)
    have hv₁ : positiveBand (fun p => (L.slit.η p : ℂ) * f p) := by
      simpa only [pow_one] using hv
    have hp := beltSchwartz_projection_sq_le L hR f hv₁ hw
    have hvz : radialLp hv₁ = z := by
      apply Lp.ext
      have he : (fun p : ℝ => (L.slit.η p : ℂ) * f p) =ᵐ[volume]
          (fun p : ℝ => (L.slit.η p : ℂ)^1 * f p) :=
        ae_of_all _ fun p => by
          change (L.slit.η p : ℂ) * f p = (L.slit.η p : ℂ)^1 * f p
          rw [pow_one]
      exact (radialLp_ae hv₁).trans (he.trans (radialLp_ae hv).symm)
    change ‖radialLp hv₁ - opticsProjection O (radialLp hv₁)‖^2 ≤ _ at hp
    rw [hvz] at hp
    refine hp.trans ?_
    have hs₀ := sqrt_le_scaled_rpow hC₀ hR hA
    have hs₁ := sqrt_le_scaled_rpow hC₁ hR hE
    calc
      _ ≤ 8 * ((3 + √C₂) * R) * (√C₀ * R^(-(2*N+1)) + 2 * (√C₁ * R^(-(2*N+1)))) := by gcongr
      _ = T * R^(-(2*N)) := by
        dsimp only [T, D]
        have hRpow : R * R^(-(2*N+1)) = R^(-(2*N)) := by
          nth_rw 1 [← Real.rpow_one R]
          rw [← Real.rpow_add hR]
          congr 1
          ring
        linear_combination (8 * (3 + √C₂) * (√C₀ + 2 * √C₁)) * hRpow
  have hη' : ‖f.toLp 2 volume - z‖ ≤ √C₁ * R^(-N) :=
    hη.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)) (Real.sqrt_nonneg _))
  have hzw : ‖w - z‖ ≤ (√C₂ + √C₁) * R^(-N) := by
    rw [show w - z = (w - f.toLp 2 volume) + (f.toLp 2 volume - z) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev w, add_mul]
    exact add_le_add hd hη'
  refine (opticsProjection_residual_add_bound O w z).trans ?_
  calc
    _ ≤ √T * R^(-N) + 2 * ((√C₂ + √C₁) * R^(-N)) := by gcongr
    _ = (√T + 2*√C₁ + 2*√C₂) * R^(-N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg (le_max_left _ _))) (by positivity)

end QG.Scalar.Records

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Canonical.BH.Driven (Refinement)
open QG.Canonical.RelayBank

/-- The simultaneous occupied belt column satisfies the true free graph
and the moving optical equation. The norm bound covers every in-flight
leg on the same date and is linear in their total number. -/
theorem eventually_occupiedBeltColumn_equation (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
          (G : Belt x H L δ) {n : ℕ} (u : Fin n → t.Port) (q : ℝ),
          (∀ j, q ∈ Icc (relayLaunchFirst t (u j)) (L.recv (u j))) →
          let v := fun j => occupiedBeltLeg c H L hR (u j) q
          let S := fun j => physicalBeltSynthesis c H (t.lineAt (u j)) O
          let a := fun j => S j (G.generator q (beltPacket L hR (u j) q) -
            price t (u j) • beltPacket L hR (u j) q)
          let K := ∑ j, occupiedProduct x n (Function.update v j (a j))
          ∃ A r : x.H.E,
            Graph x.F.energy.operator (occupiedBeltColumn x H L hR u q) (c.mass • A) ∧
            HasDerivAt (occupiedBeltColumn x H L hR u) (-Complex.I • (A + K) + r) q ∧
            ‖r‖ ≤ n * (C * R^(-M)) := by
  classical
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_drivenFlight_belt_equation d U B M
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_drivenFlight_belt_frequency_leak d U B M
  refine ⟨C₀ + C₁, by positivity, ?_⟩
  filter_upwards [h₀, h₁] with R h₀ h₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro c x H δ G n u q hq
  choose e he using fun j => h₀ t hR hgap O hmass G (u j) q (hq j)
  obtain ⟨A, r, hA, hr, hb⟩ := occupiedBeltColumn_equation G hR u q e (fun j => (he j).2)
  refine ⟨A, r, hA, hr, hb.trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin n, (C₀ * R^(-M) + C₁ * R^(-M)) := by
      refine Finset.sum_le_sum fun j _ => add_le_add (he j).1 ?_
      dsimp only [occupiedBeltLeak]
      rw [physicalBeltFrequency_projection_error]
      exact h₁ t hR hgap O hmass (u j) q (hq j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul]

end QG.Scalar.Records
