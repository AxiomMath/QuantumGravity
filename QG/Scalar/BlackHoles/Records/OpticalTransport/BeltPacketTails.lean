import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketTails
import QG.Scalar.BlackHoles.Records.OpticalTransport.InstalledApertureProjection

/-! The original optical belt captures the freely moving packet with a
bound uniform in its finite spectral rank. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

open private slitWeighted_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowBasis
open private opticalBplus_memLp opticalBplusLp opticalBplusLp_norm from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

private theorem belt_profile_ae (L : Route t) {f : Wave} (hf : positiveBand f) :
    (apertureSpatialRestriction L.slit (radialLp hf) : Wave) =ᵐ[volume]
      (apertureSpatialWindow d R).indicator (Bplus (fun k => (L.slit.η k : ℂ) * f k)) := by
  have h := apertureSpatialRestriction_apply_ae L.slit (radialLp hf)
  have he : Bplus (fun k => (L.slit.η k : ℂ) * radialLp hf k) =
      Bplus (fun k => (L.slit.η k : ℂ) * f k) := by
    funext z
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [radialLp_ae hf] with k hk
    rw [hk]
  rw [apertureSpatialWave, he] at h
  exact h

private theorem belt_spatial_norm_le (L : Route t) {f : Wave} (hf : positiveBand f) :
    ‖apertureSpatialRestriction L.slit (radialLp hf)‖ ≤ ‖radialLp hf‖ := by
  let g := fun k => (L.slit.η k : ℂ) * f k
  have hg : positiveBand g := slitWeighted_band L hf
  have hcut : ‖apertureSpatialRestriction L.slit (radialLp hf)‖ ≤ ‖opticalBplusLp hg‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [belt_profile_ae L hf, (opticalBplus_memLp hg).coeFn_toLp] with z hz hG
    change ‖apertureSpatialRestriction L.slit (radialLp hf) z‖ ≤ ‖opticalBplusLp hg z‖
    rw [hz, show opticalBplusLp hg z = Bplus g z from hG]
    by_cases hx : z ∈ apertureSpatialWindow d R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  rw [opticalBplusLp_norm] at hcut
  refine hcut.trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [radialLp_ae hg, radialLp_ae hf] with k hkg hk
  rw [hkg, hk]
  change ‖(L.slit.η k : ℂ) * f k‖ ≤ ‖f k‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (L.slit.band.2.1 k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (L.slit.band.2.1 k).2

private theorem belt_defect_sq_le (L : Route t) (hR : 0 < R) {f : Wave} (hf : positiveBand f) :
    let v := radialLp hf
    ‖v - apertureOperator L.slit v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖apertureSpatialRestriction L.slit v‖ ^ 2 := by
  dsimp only
  let v := radialLp hf
  let S := apertureSpatialRestriction L.slit
  let w := apertureOperator L.slit v
  have hw : w = S.adjoint (S v) := rfl
  have hfw := aperture_positiveBand L.slit hR (Lp.memLp v)
  have hwLp : radialLp hfw = w :=
    Lp.ext ((radialLp_ae hfw).trans (apertureOperator_apply_ae L.slit hR v).symm)
  have hSw := belt_spatial_norm_le L hfw
  rw [hwLp] at hSw
  change ‖S w‖ ≤ ‖w‖ at hSw
  have hww : ⟪w, w⟫_ℂ = ⟪S v, S w⟫_ℂ :=
    calc
      _ = ⟪S.adjoint (S v), w⟫_ℂ := congrArg (fun w' => ⟪w', w⟫_ℂ) hw
      _ = _ := S.adjoint_inner_left w (S v)
  have hs : ‖w‖ ^ 2 ≤ ‖S v‖ * ‖w‖ := by
    calc
      _ = ‖⟪w, w⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖w‖ ^ 2 = ‖(↑‖w‖ : ℂ) ^ 2‖
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖S v‖ * ‖S w‖ := by rw [hww]; exact norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hSw (norm_nonneg _)
  have hn : ‖w‖ ≤ ‖S v‖ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg (S v)) h)]
  have hquad : (⟪v,w⟫_ℂ).re = ‖S v‖ ^ 2 :=
    (S.apply_norm_sq_eq_inner_adjoint_right v).symm
  change ‖v - w‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖S v‖ ^ 2
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hquad]
  nlinarith [pow_le_pow_left₀ (norm_nonneg w) hn 2]

/-- The squared residual before the spectral projection of a freely
propagating packet is bounded by the actual missing spatial mass. -/
theorem belt_rawPacket_defect_sq_le (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    let v := radialLp (packet_positiveBand L hR u q)
    ‖v - apertureOperator L.slit v‖ ^ 2 ≤
      ∫ z in (apertureSpatialWindow d R)ᶜ, ‖Bplus (packet L u q) z‖ ^ 2 := by
  dsimp only
  let f := packet L u q
  let hf : positiveBand f := packet_positiveBand L hR u q
  let v := radialLp hf
  let S := apertureSpatialRestriction L.slit
  let W := apertureSpatialWindow d R
  have hW : MeasurableSet W := measurableSet_Ioc
  have hgate : (S v : Wave) =ᵐ[volume] W.indicator (Bplus f) := by
    have h := belt_profile_ae L hf
    simpa only [hf, f, packet_slit_eq L hR u q] using h
  have hS : ‖S v‖ ^ 2 = ∫ z in W, ‖Bplus f z‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral, ← integral_indicator hW]
    apply integral_congr_ae
    filter_upwards [hgate] with z hz
    rw [hz]
    by_cases hx : z ∈ W
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hBp : MemLp (Bplus f) 2 volume := opticalBplus_memLp hf
  have hB := (memLp_two_iff_integrable_sq_norm hBp.aestronglyMeasurable).mp hBp
  have hF : ∫ z, ‖Bplus f z‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := opticalBplusLp_norm hf
    rw [← h, L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hBp.coeFn_toLp] with z hz
    rw [show opticalBplusLp hf z = _ from hz]
  have h := integral_add_compl hW hB
  rw [← hS, hF] at h
  have hR' := belt_defect_sq_le L hR hf
  exact hR'.trans (by linarith)

/-- The rejected part of the original belt projection, in the installed
basis, has the full packet moment bound whenever the center stays a
distance r from both belt endpoints. -/
theorem belt_rawPacket_projection_sq_le (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ)
    (N : ℕ) {r : ℝ} (hr : 0 < r)
    (hlo : Lw d R / 2 + r ≤ Lw d R + (q - portTime t u))
    (hhi : Lw d R + (q - portTime t u) + r ≤ 6 * Lw d R) :
    let v := radialLp (packet_positiveBand L hR u q)
    ‖v - opticsProjection L.light v‖ ^ 2 ≤
      4 * (∫ z : ℝ, ‖z‖ ^ N * ‖Bplus (fun a => (L.packet a : ℂ)) z‖ ^ 2) /
        (gap d R * r) ^ N := by
  dsimp only
  let v := radialLp (packet_positiveBand L hR u q)
  let z₀ := Lw d R + (q - portTime t u)
  have hp := opticsProjection_error L.light hR v
  have hsub : (apertureSpatialWindow d R)ᶜ ⊆ {z : ℝ | r ≤ |z - z₀|} := by
    intro z hz
    by_contra hb
    change ¬ r ≤ |z - z₀| at hb
    have h := abs_lt.mp (lt_of_not_ge hb)
    apply hz
    change Lw d R / 2 < z ∧ z ≤ 6 * Lw d R
    dsimp only [z₀] at h
    constructor <;> linarith
  have hB : MemLp (Bplus (packet L u q)) 2 volume :=
    opticalBplus_memLp (packet_positiveBand L hR u q)
  have hBi := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hdiff := (belt_rawPacket_defect_sq_le L hR u q).trans
    ((setIntegral_mono_set hBi.integrableOn (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)).trans
      (packet_spatial_tail_le L hR u q N hr))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
  norm_num only [mul_pow, Nat.reducePow, OfNat.ofNat_ne_zero] at hsq
  rw [mul_div_assoc]
  exact hsq.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))

end QG.Scalar.Records
