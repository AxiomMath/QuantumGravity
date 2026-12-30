import QG.ScalarModel.Particle
import QG.Scalar.Scattering.Products.PoleVacuumSingle
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
import QG.Scalar.Integration.Calibration.ReceiverAnnularDecay

/-! Uniform estimates for the vacuum derivative of a cut displacement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

private theorem cut_derivative_le_of_wick {c : Constants} {x : Realized c}
    (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Amplitude f) {y : x.H.E}
    (hy : HasDerivAt (fun t : ℝ => A.W S B (t • f) S.vac) y 0)
    {K : ℝ → ℝ} {k : ℝ} (hK : Tendsto K (𝓝[≠] (0 : ℝ)) (𝓝 k))
    (hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Real.sqrt ((A.form (t • shift f)).moment B) ≤ K t * |t|) :
    ‖y - p.single f‖ ≤ k * c.hbar⁻¹ := by
  have hStone := (generators_spec A S B hf).2
  obtain ⟨v, hv, hsingle⟩ := ordinary_single_graph p S hF hf hStone
  have hOrd := (hStone.2 S.vac v).mpr hv
  rw [hsingle] at hOrd
  let q (t : ℝ) := A.W S B (t • f) S.vac - S.displacement (t • f) S.vac
  have hq : HasDerivAt q (y - p.single f) 0 := hy.sub hOrd
  have hq₀ : q 0 = 0 := by
    simp only [q, zero_smul, A.W_zero, S.displacement_zero, sub_self]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hq
  simp only [hq₀, zero_add, sub_zero] at hq
  apply le_of_tendsto_of_tendsto hq.norm (hK.mul_const c.hbar⁻¹)
  filter_upwards [hbound, self_mem_nhdsWithin] with t ht ht₀
  have htpos := abs_pos.mpr (show t ≠ 0 from ht₀)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ htpos]
  change ‖A.W S B (t • f) S.vac - S.displacement (t • f) S.vac‖ ≤ _
  have hd : shift (t • f) = t • shift f := shift_smul t hf
  rw [A.W_apply, ← map_sub, LinearIsometryEquiv.norm_map, Shear.twist, hd]
  calc
    _ ≤ Real.sqrt ((A.form (t • shift f)).moment B) * |(-1 / c.hbar)| :=
      (A.form _).vac_bound S B _
    _ = Real.sqrt ((A.form (t • shift f)).moment B) * c.hbar⁻¹ := by
      rw [neg_div, abs_neg, one_div, abs_of_pos (inv_pos.mpr c.quantum)]
    _ ≤ (K t * |t|) * c.hbar⁻¹ :=
      mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr c.quantum.le)
    _ = _ := by ring

private theorem shift_inBand {a b : ℝ} {f : Amp} (hf : Amplitude f)
    (hband : inBand a b f) : inBand a b (frameRep (shift f)) := by
  have hreflect := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hband
  filter_upwards [shift_rep hf, hband, hreflect] with k hk hk₁ hk₂ h
  rw [hk]
  have h₁ := hk₁ h
  have h₂ := hk₂ (by simpa only [norm_neg] using h)
  funext i
  by_cases hi : i = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hi, h₁, h₂]

/-- On an annulus shrinking like the inverse dilation, the derivative
correction on the vacuum has a uniform inverse-power bound. -/
theorem cut_derivative_annular {c : Constants} {x : Realized c}
    (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (a b : ℝ) (ha : 0 < a) (hb : a < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ f : Amp, Amplitude f → inBand (a / L) (b / L) f →
      ∀ y, HasDerivAt (fun t : ℝ => A.W S B (t • f) S.vac) y 0 →
        ‖y - p.single f‖ ≤ L ^ (-1 + ε) * normAmp f := by
  obtain ⟨C, hC, hCost⟩ := rareReturn_annular_wick_cost A ha (ha.trans hb).le
  let D := 18 * C * c.hbar⁻¹
  have hlimit := (QG.Scalar.Integration.receiverAnnularLog_div_rpow_tendsto ha hε 4).const_mul D
  rw [mul_zero] at hlimit
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with L hL hLog
  let R := rareReturn_annularLog a L
  let M := C * R^4 / L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hRh : D * R^4 / L ≤ L ^ (-1 + ε) := by
    have hpow : 0 < L^ε := Real.rpow_pos_of_pos hL _
    have hDR : D * R^4 ≤ L^ε := by
      have hdiv : D * R^4 / L^ε ≤ 1 := by rw [mul_div_assoc]; exact hLog.le
      simpa only [one_mul] using (div_le_iff₀ hpow).mp hdiv
    rw [show -1 + ε = ε - 1 by ring, Real.rpow_sub hL, Real.rpow_one]
    exact div_le_div_of_nonneg_right hDR hL.le
  intro f hf hband y hy
  let d := shift f
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖t • d‖ < 1 := by
    have hcont : Continuous (fun t : ℝ => ‖t • d‖) :=
      (continuous_id.smul continuous_const).norm
    have ht : Tendsto (fun t : ℝ => ‖t • d‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_smul, norm_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hdy := cut_derivative_le_of_wick p A S B hF hf hy
    (K := fun _ => M * (9 * ‖d‖)) (k := M * (9 * ‖d‖)) tendsto_const_nhds ?_
  · calc
      _ ≤ M * (9 * ‖d‖) * c.hbar⁻¹ := hdy
      _ ≤ M * (9 * (2 * normAmp f)) * c.hbar⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (shift_bound hf) (by norm_num)) hM)
          (inv_nonneg.mpr c.quantum.le)
      _ = (D * R^4 / L) * normAmp f := by dsimp only [M, D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRh (Real.sqrt_nonneg _)
  · filter_upwards [hnear] with t ht
    have hbandt : inBand (a / L) (b / L) (t • f) := by
      filter_upwards [hband] with k hk hkout
      change t • f k = 0
      rw [hk hkout, smul_zero]
    have hs : inBand (a / L) (b / L) (frameRep (t • d : realFrameSpace)) := by
      have hshift : shift (t • f) = t • d := shift_smul t hf
      rw [← hshift]
      exact shift_inBand (line_valid hf t) hbandt
    have hsq : ‖t • d‖ ^ 2 ≤ ‖t • d‖ := by
      simpa only [pow_two] using mul_le_of_le_one_right (norm_nonneg (t • d)) ht.le
    have hcube : ‖t • d‖ ^ 3 ≤ ‖t • d‖ ^ 2 := by
      simpa only [pow_succ] using mul_le_of_le_one_right (sq_nonneg ‖t • d‖) ht.le
    calc
      _ ≤ M * (5 * ‖t • d‖ + 3 * ‖t • d‖^2 + ‖t • d‖^3) := hCost hL _ B hs
      _ ≤ M * (9 * ‖t • d‖) := mul_le_mul_of_nonneg_left (by linarith only [hsq, hcube]) hM
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]; ring

private theorem lateShear_contraction_budget (c : Constants) :
    contractionCost (lateShear c).C / 2 ^ (lateShear c).cut.first ≤
      c.hbar^2 / (36 * 4096) := by
  let A := lateShear c
  let e := c.hbar^2 / 36
  let n := ⌈max (2 * c.hbar) (contractionCost A.C / e)⌉₊
  have he : 0 < e := by dsimp [e]; positivity [c.quantum]
  have hfirst : A.cut.first = 300 + n := by
    change (lateShear c).cut.first = firstIndex c.hbar A.C e
    rw [(lateShear_spec c).1]
    rfl
  have hnpow : (n : ℝ) ≤ 2^n := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) n
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    linarith
  have hCeil : contractionCost A.C / e ≤ (n : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hC : contractionCost A.C ≤ e * 2^n := by
    rw [mul_comm e]
    exact (div_le_iff₀ he).mp (hCeil.trans hnpow)
  have hTwo : (4096 : ℝ) ≤ 2^300 := by
    calc
      _ = (2 : ℝ)^12 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  change contractionCost A.C / 2^A.cut.first ≤ _
  rw [hfirst, pow_add]
  calc
    _ ≤ (e * 2^n) / (2^300 * 2^n) := div_le_div_of_nonneg_right hC (by positivity)
    _ = e / 2^300 := by field_simp
    _ ≤ e / 4096 := div_le_div_of_nonneg_left he.le (by norm_num) hTwo
    _ = _ := by dsimp [e]; ring

/-- The chosen late shear perturbs the ordinary vacuum derivative by
at most one thirty-second of the amplitude norm, uniformly in the label. -/
theorem cut_derivative_small {c : Constants} {x : Realized c}
    (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (f : Amp) (hf : Amplitude f) (y : x.H.E)
    (hy : HasDerivAt (fun t : ℝ => (lateShear c).W S B (t • f) S.vac) y 0) :
    ‖y - p.single f‖ ≤ (1/32 : ℝ) * normAmp f := by
  let A := lateShear c
  let d := shift f
  let M := contractionCost A.C / 2^A.cut.first
  have hM : 0 ≤ M := div_nonneg (contractionCost_nonneg _) (by positivity)
  let F (t : ℝ) := 18 * M * ‖d‖^2 + t^2 * ‖(A.form d).L‖^2 + t^4 * (A.form d).r^2
  have hFnon (t : ℝ) : 0 ≤ F t := by dsimp only [F]; positivity
  let K (t : ℝ) := Real.sqrt (F t)
  have hlim : Tendsto K (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt (18 * M) * ‖d‖)) := by
    have hcont : Continuous K := by dsimp only [K, F]; fun_prop
    have h0 : K 0 = Real.sqrt (18 * M) * ‖d‖ := by
      simp only [K, F, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
        zero_mul, add_zero]
      rw [Real.sqrt_mul (show 0 ≤ 18 * M by positivity), Real.sqrt_sq (norm_nonneg d)]
    rw [← h0]
    exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have hW (t : ℝ) : Real.sqrt ((A.form (t • d)).moment B) ≤ K t * |t| := by
    have hmatrix (i j : ℕ) : (A.form (t • d)).matrix B i j = t * (A.form d).matrix B i j :=
      (A.moment_coeff t d (B i) (B j)).1
    obtain ⟨hlin, hcub⟩ := (A.moment_coeff t d d d).2
    have hnorm : ‖(A.form (t • d)).L‖ = t^2 * ‖(A.form d).L‖ := by
      rw [hlin]
      have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E →L[ℝ] ℝ) :
          ‖t^2 • v‖ = t^2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      exact h _
    have hm : (A.form (t • d)).moment B ≤ F t * t^2 := by
      rw [WickForm.moment, hnorm, hcub]
      simp_rw [hmatrix, mul_pow, tsum_mul_left]
      have hHS := mul_le_mul_of_nonneg_left (A.form_hs B d) (sq_nonneg t)
      change t^2 * _ ≤ t^2 * (9 * M * ‖d‖^2) at hHS
      dsimp only [F]
      nlinarith only [hHS]
    exact (Real.sqrt_le_sqrt hm).trans_eq
      (by rw [Real.sqrt_mul (hFnon t), Real.sqrt_sq_eq_abs])
  have hD := cut_derivative_le_of_wick p A S B hF hf hy hlim (Eventually.of_forall hW)
  have hSqrt : Real.sqrt (18 * M) ≤ c.hbar / 64 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity [c.quantum], ?_⟩
    have hbudget : M ≤ c.hbar^2 / (36 * 4096) := lateShear_contraction_budget c
    linarith only [hbudget, sq_nonneg c.hbar]
  calc
    _ ≤ (Real.sqrt (18 * M) * ‖d‖) * c.hbar⁻¹ := hD
    _ ≤ (c.hbar / 64 * (2 * normAmp f)) * c.hbar⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hSqrt (shift_bound hf) (norm_nonneg _) (by positivity [c.quantum]))
        (inv_nonneg.mpr c.quantum.le)
    _ = _ := by field_simp [c.quantum.ne']; ring

end QG.Scalar.Scattering
