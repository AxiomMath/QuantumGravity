import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QG.Scalar.Fields.Peierls.WaitPhaseDensity

/-! Entrance comparisons on the whole physical amplitude screen. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private annularSpace amp_zero_of_annular_tests from QG.Scalar.Fields.Reconstruction.ReadingBasis
private theorem annularLog_four_div_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => rareReturn_annularLog δ L ^ 4 / L) atTop (𝓝 0) := by
  let a := 1 + 2 / δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : Tendsto (fun L : ℝ => 2 + a * L) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 (tendsto_id.const_mul_atTop ha)
  have hh : Tendsto (fun L : ℝ => Real.log (2 + a*L)^2 / (2+a*L)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hL
  have hR : Tendsto (fun L : ℝ => 2 * L⁻¹ + a) atTop (𝓝 a) := by
    simpa only [mul_zero,zero_add] using
      (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).add_const a
  have ht := hh.mul hR
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (1 : ℝ))] with L hp hlog
  change 1 ≤ Real.log (2+a*L) at hlog
  have hs : 1 ≤ Real.sqrt (Real.log (2+a*L)) := by
    simpa using Real.sqrt_le_sqrt hlog
  have hb : 2+a*L ≠ 0 := (by positivity : 0 < 2+a*L).ne'
  change Real.log (2+a*L)^2 / (2+a*L) * (2*L⁻¹+a) =
    (max 1 (Real.sqrt (Real.log (2+a*L))))^4 / L
  rw [max_eq_right hs, show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (zero_le_one.trans hlog)]
  field_simp [hp.ne',hb]

private theorem dilated_annular_wick_moment {c : Constants} (A : Shear c)
    {f : Amp} (hf : Annular f) (B : WhiteBasis) :
    Tendsto (fun L => Real.sqrt ((A.form (shift (dilate L f))).moment B)) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,C,hC,hcost⟩ := rareReturn_flight_wick_cost A hf
  have ht := (annularLog_four_div_tendsto hδ).const_mul (3*C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hh := hcost hL 0 L⁻¹ B
  rw [mul_inv_cancel₀ hL.ne', one_smul, abs_one, one_pow, abs_of_pos (inv_pos.mpr hL)] at hh
  have hg : freeFlight 0 (dilate L f) = dilate L f := by
    funext k i
    simp [freeFlight]
  rw [hg] at hh
  exact hh.trans_eq (by ring)



/-- The smooth annular screen is dense in the Lebesgue amplitude norm. -/
theorem annular_approx_amp {f : Amp} (hf : Amplitude f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Annular g ∧ normAmp (f - g) < ε := by
  let V := annularSpace.comap screenSpace.subtype
  have hV : Dense (V : Set screenSpace) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    apply (Submodule.topologicalClosure_eq_top_iff (K := V)).2
    apply (Submodule.eq_bot_iff _).2
    intro v hv
    have hPair (g : Amp) (hg : Annular g) : (pairAmp g (frameRep v)).re = 0 := by
      let u : screenSpace := ⟨ampLp g, ampLp_mem_screenSpace hg.1⟩
      have hu : u ∈ V := ⟨g, hg, rfl⟩
      have he := (Submodule.mem_orthogonal _ _).mp hv u hu
      change (⟪ampLp g, (v : RealFrameAmbient)⟫_ℂ).re = 0 at he
      rw [← ampLp_inner hg.1 (screen_valid v), screen_rep]
      exact he
    apply Subtype.ext
    rw [← screen_rep v]
    exact ampLp_congr (screen_valid v) zero_amplitude
      (amp_zero_of_annular_tests (screen_valid v) hPair) |>.trans ampLp_zero
  let v : screenSpace := ⟨ampLp f, ampLp_mem_screenSpace hf⟩
  obtain ⟨u, hu, hud⟩ := Metric.mem_closure_iff.mp (hV v) ε hε
  obtain ⟨g, hg, hgu⟩ : ∃ g, Annular g ∧ ampLp g = (u : RealFrameAmbient) := hu
  refine ⟨g, hg, ?_⟩
  rw [← ampLp_norm (amplitude_sub hf hg.1), ampLp_sub hf hg.1, hgu]
  change dist (ampLp f) (u : RealFrameAmbient) < ε at hud
  simpa only [dist_eq_norm] using hud

private theorem wick_moment_le_of_sub (P Q : WickForm) (B : WhiteBasis) :
    P.moment B ≤ 2 * (Q.moment B + (P.sub Q).moment B) := by
  have hHS := (P.hs B).tsum_le_tsum
    (g := fun j : ℕ × ℕ => 2 * (Q.matrix B j.1 j.2 ^ 2 + ((P.sub Q).matrix B j.1 j.2) ^ 2))
    (fun j => by
      change P.B (B j.1) (B j.2) ^ 2 ≤
        2 * (Q.B (B j.1) (B j.2) ^ 2 + (P.B (B j.1) (B j.2) - Q.B (B j.1) (B j.2)) ^ 2)
      nlinarith [sq_nonneg (P.B (B j.1) (B j.2) - 2 * Q.B (B j.1) (B j.2))])
    (((Q.hs B).add ((P.sub Q).hs B)).mul_left 2)
  simp only [WickForm.matrix] at hHS
  rw [tsum_mul_left, (Q.hs B).tsum_add ((P.sub Q).hs B)] at hHS
  have hLin : ‖P.L‖ ^ 2 ≤ 2 * (‖Q.L‖ ^ 2 + ‖(P.sub Q).L‖ ^ 2) := by
    have h' := norm_add_le Q.L (P.L - Q.L)
    rw [show Q.L + (P.L - Q.L) = P.L by abel] at h'
    change ‖P.L‖ ≤ ‖Q.L‖ + ‖(P.sub Q).L‖ at h'
    nlinarith only [pow_le_pow_left₀ (norm_nonneg P.L) h' 2,
      sq_nonneg (‖Q.L‖ - ‖(P.sub Q).L‖)]
  have hConst : P.r ^ 2 ≤ 2 * (Q.r ^ 2 + (P.sub Q).r ^ 2) := by
    change P.r ^ 2 ≤ 2 * (Q.r ^ 2 + (P.r - Q.r) ^ 2)
    nlinarith [sq_nonneg (P.r - 2 * Q.r)]
  simp only [WickForm.moment, WickForm.matrix]
  linarith only [hHS,hLin,hConst]

set_option maxHeartbeats 1200000 in
set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 512 in
private theorem form_sub_moment_le {c : Constants} (A : Shear c) (B : WhiteBasis)
    {R : ℝ} {d e : realFrameSpace} (hd : ‖d‖ ≤ R) (he : ‖e‖ ≤ R) :
    ((A.form d).sub (A.form e)).moment B ≤
      (18 * (contractionCost A.C / 2 ^ A.cut.first) + (6 * ‖A.A‖ * R)^2 +
        (3 * ‖A.A‖ * R^2)^2) * ‖d-e‖^2 := by
  have hR : 0 ≤ R := (norm_nonneg d).trans hd
  have hHS := A.form_hs B (d-e)
  simp_rw [← A.form_sub_matrix B d e] at hHS
  have hBil (u v : realFrameSpace) : ‖A.A u v‖ ≤ ‖A.A‖ * ‖u‖ * ‖v‖ :=
    ((A.A u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.A.le_opNorm u) (norm_nonneg v))
  have hTri (u v w : realFrameSpace) : ‖A.A u v w‖ ≤ ‖A.A‖ * ‖u‖ * ‖v‖ * ‖w‖ :=
    ((A.A u v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hBil u v) (norm_nonneg w))
  have hAdd : A.A d d - A.A e e = A.A (d-e) d + A.A e (d-e) := by
    ext v
    simp only [map_sub, sub_apply, add_apply]
    ring
  have hL : ‖((A.form d).sub (A.form e)).L‖ ≤ 6 * ‖A.A‖ * R * ‖d-e‖ := by
    change ‖(3 : ℝ) • A.A d d - (3 : ℝ) • A.A e e‖ ≤ _
    rw [← smul_sub, hAdd, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have h₁ := (hBil (d-e) d).trans
      (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖A.A‖ * ‖d-e‖))
    have h₂ := (hBil e (d-e)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _))
    calc
      _ ≤ 3 * (‖A.A (d-e) d‖ + ‖A.A e (d-e)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 3 * (‖A.A‖ * ‖d-e‖ * R + ‖A.A‖ * R * ‖d-e‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
      _ = _ := by ring
  have hr : ‖((A.form d).sub (A.form e)).r‖ ≤ 3 * ‖A.A‖ * R^2 * ‖d-e‖ := by
    change ‖A.A d d d - A.A e e e‖ ≤ _
    rw [show A.A d d d - A.A e e e =
        A.A (d-e) d d + A.A e (d-e) d + A.A e e (d-e) by
      simp only [map_sub, sub_apply]
      ring]
    refine (norm_add_le (A.A (d-e) d d + A.A e (d-e) d) (A.A e e (d-e))).trans ?_
    refine (add_le_add_left (norm_add_le (A.A (d-e) d d) (A.A e (d-e) d)) _).trans ?_
    calc
      _ ≤ _ := add_le_add (add_le_add (hTri _ _ _) (hTri _ _ _)) (hTri _ _ _)
      _ ≤ (‖A.A‖ * ‖d-e‖ * R * R + ‖A.A‖ * R * ‖d-e‖ * R) +
          ‖A.A‖ * R * R * ‖d-e‖ := by gcongr
      _ = _ := by ring
  have hLL := pow_le_pow_left₀ (norm_nonneg ((A.form d).sub (A.form e)).L) hL 2
  have hrr := pow_le_pow_left₀ (norm_nonneg ((A.form d).sub (A.form e)).r) hr 2
  rw [Real.norm_eq_abs, sq_abs] at hrr
  unfold WickForm.moment
  calc
    _ ≤ 2 * (9 * (contractionCost A.C / 2 ^ A.cut.first) * ‖d-e‖^2) +
        (6 * ‖A.A‖ * R * ‖d-e‖)^2 + (3 * ‖A.A‖ * R^2 * ‖d-e‖)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHS (by norm_num)) hLL) hrr
    _ = _ := by ring

private theorem normAmp_dilate {L : ℝ} (hL : 0 < L) (f : Amp) :
    normAmp (dilate L f) = normAmp f := by
  simp only [normAmp, dilate_pair hL]

private theorem shift_dilate_sub_le {L : ℝ} (hL : 0 < L) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ‖shift (dilate L f) - shift (dilate L g)‖ ≤ 2 * normAmp (f-g) := by
  rw [← shift_sub (dilate_valid hL hf) (dilate_valid hL hg),
    show dilate L f - dilate L g = dilate L (f-g) by
      funext k i
      simp [dilate, mul_sub]]
  exact (shift_bound (dilate_valid hL (amplitude_sub hf hg))).trans_eq
    (by rw [normAmp_dilate hL])

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 512 in
/-- The dilated Wick moment vanishes for every fixed physical L² probe.
The approximation is controlled by the true shear contraction bound. -/
theorem marked_amplitude_wick_moment {c : Constants} (A : Shear c) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f) :
    Tendsto (fun L => (A.form (shift (dilate L f))).moment B) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let N := normAmp f
  let R := 2 * (N+1)
  let C := 18 * (contractionCost A.C / 2 ^ A.cut.first) + (6 * ‖A.A‖ * R)^2 +
    (3 * ‖A.A‖ * R^2)^2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity [contractionCost_nonneg A.C]
  let δ := min 1 (Real.sqrt (ε / (16 * (C+1))))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos_of_pos (by positivity))
  obtain ⟨g,hg,hfg⟩ := annular_approx_amp hf hδ
  have hfg₀ : 0 ≤ normAmp (f-g) := Real.sqrt_nonneg _
  have hδ₁ : normAmp (f-g) ≤ 1 := hfg.le.trans (min_le_left ..)
  have hδ₂ : normAmp (f-g)^2 ≤ ε / (16 * (C+1)) := by
    refine (pow_le_pow_left₀ hfg₀ (hfg.le.trans (min_le_right ..)) 2).trans_eq ?_
    exact Real.sq_sqrt (by positivity)
  have hgR : normAmp g ≤ N+1 := by
    change normAmp g ≤ normAmp f + 1
    rw [← ampLp_norm hg.1, ← ampLp_norm hf]
    have hh : ‖ampLp f - ampLp g‖ ≤ 1 := by
      rwa [← ampLp_sub hf hg.1, ampLp_norm (amplitude_sub hf hg.1)]
    have hh' := norm_sub_le (ampLp f) (ampLp f - ampLp g)
    rw [sub_sub_cancel] at hh'
    exact hh'.trans (add_le_add_right hh _)
  have hAnn := (dilated_annular_wick_moment A hg B).pow 2
  simp only [Real.sq_sqrt (WickForm.moment_nonneg _ _), zero_pow (by decide : 2 ≠ 0)] at hAnn
  filter_upwards [eventually_gt_atTop (0 : ℝ), hAnn.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
    with L hL hAnnL
  let d := shift (dilate L f)
  let e := shift (dilate L g)
  have hd : ‖d‖ ≤ R := by
    refine (shift_bound (dilate_valid hL hf)).trans ?_
    rw [normAmp_dilate hL]
    dsimp [N, R]
    linarith
  have he : ‖e‖ ≤ R := by
    refine (shift_bound (dilate_valid hL hg.1)).trans ?_
    rw [normAmp_dilate hL]
    exact mul_le_mul_of_nonneg_left hgR (by norm_num)
  have hsub : ((A.form d).sub (A.form e)).moment B ≤ ε/4 := by
    calc
      _ ≤ C * ‖d-e‖^2 := form_sub_moment_le A B hd he
      _ ≤ C * (2 * normAmp (f-g))^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (shift_dilate_sub_le hL hf hg.1) 2) hC
      _ = (4*C) * normAmp (f-g)^2 := by ring
      _ ≤ (4*C) * (ε / (16 * (C+1))) := mul_le_mul_of_nonneg_left hδ₂ (by positivity)
      _ ≤ ε/4 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16*(C+1))]
        nlinarith only [hε]
  change (A.form e).moment B < ε/4 at hAnnL
  change dist ((A.form d).moment B) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg (WickForm.moment_nonneg _ _)]
  exact (wick_moment_le_of_sub (A.form d) (A.form e) B).trans_lt (by linarith)

end QG.Scalar.Fields
