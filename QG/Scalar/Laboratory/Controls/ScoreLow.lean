import QG.Scalar.Laboratory.Controls.ScoreAmplitude
import QG.Scalar.Laboratory.Controls.ScoreNorms
import QG.Scalar.Laboratory.Controls.ScoreScale
import QG.Boson.LegActions

/-! Single-mode estimates for the zero angular tone. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Boson Boson.Labels

/-- An untagged aperture mode occupies an annulus in the rescaled momentum. -/
theorem apertureLow_support {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) {i : Fin d} (hi : Z.tag i = none) {k : Space3}
    (hk : Z.f i ((physicalS j * c.length)⁻¹ • k) ≠ 0) :
    1 / Z.R ≤ ‖k‖ ∧ ‖k‖ ≤ Z.R := by
  let b := physicalS j * c.length
  have hb : 0 < b := apertureLength_pos c j
  have hR : 0 < Z.R := lt_of_lt_of_le zero_lt_one Z.finite.1
  have ht := Z.finite.2 i
  rw [hi] at ht
  obtain ⟨hu, _, hl⟩ := ht.2 (b⁻¹ • k) hk
  have hu' : ‖b • (b⁻¹ • k) - (tone none * physicalS j * carrier j) • axis 2‖ ≤ Z.R := hu
  have hl' : 1 ≤ Z.R * physicalS j * (c.length * ‖b⁻¹ • k‖) := hl
  have hnorm : b * ‖b⁻¹ • k‖ = ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), ← mul_assoc,
      mul_inv_cancel₀ hb.ne', one_mul]
  constructor
  · apply (div_le_iff₀ hR).mpr
    calc
      1 ≤ Z.R * physicalS j * (c.length * ‖b⁻¹ • k‖) := hl'
      _ = (b * ‖b⁻¹ • k‖) * Z.R := by unfold b; ring
      _ = ‖k‖ * Z.R := by rw [hnorm]
  · simpa only [tone, zero_mul, zero_smul, sub_zero, smul_inv_smul₀ hb.ne'] using hu'

/-- Reflection preserves the same annulus for every component of an untagged mode. -/
theorem apertureLow_mate_support {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) {i : Fin d} (hi : Z.tag i = none) {k : Space3}
    (hk : realMate (Z.f i) ((physicalS j * c.length)⁻¹ • k) ≠ 0) :
    1 / Z.R ≤ ‖k‖ ∧ ‖k‖ ≤ Z.R := by
  have hn : Z.f i ((physicalS j * c.length)⁻¹ • (-k)) ≠ 0 := by
    intro h
    apply hk
    funext a
    have ha := congrFun h a
    simpa only [realMate, smul_neg, Pi.zero_apply, map_zero] using
      congrArg (starRingEnd ℂ) ha
  simpa only [norm_neg] using apertureLow_support Z hi hn

private theorem component_eLpNorm_bound {f : Amp} (hf : Amplitude f) (a : Component) :
    eLpNorm (fun k => f k a) 2 volume ≤ ENNReal.ofReal (normAmp f) := by
  calc
    eLpNorm (fun k => f k a) 2 volume ≤ eLpNorm (packFrame f) 2 volume :=
      eLpNorm_mono (hf.1 a).aestronglyMeasurable
        (fun k => PiLp.norm_apply_le (packFrame f k) a)
    _ = ‖ampLp f‖ₑ := by
      rw [Lp.enorm_def, ampLp, dite_eq_left hf]
      exact (eLpNorm_congr_ae (packFrame_memLp f hf).coeFn_toLp).symm
    _ = ENNReal.ofReal (normAmp f) := by rw [← ofReal_norm, ampLp_norm hf]

private def combinedFourierNorm (g : Space3 → ℂ) : ℝ≥0∞ :=
  eLpNorm g 1 volume + eLpNorm g 2 volume

private def lowBall (R : ℝ) : ℝ≥0∞ :=
  1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ)

private def lowCoefficient (h R : ℝ) (s : ℕ) : ℝ :=
  (Real.sqrt (1 + R^2))^s * (Real.sqrt (2 * h) / 2) * Real.sqrt R * R

/-- The explicit common coefficient for a single branch of the low Fourier
row, including the closed-ball factor from the L¹ estimate. -/
def scoreLowConstant (c : Constants) (R : ℝ) (s : ℕ) : ℝ≥0∞ :=
  lowBall R * ENNReal.ofReal (lowCoefficient c.hbar R s / c.length)

theorem scoreLowConstant_lt_top (c : Constants) (R : ℝ) (s : ℕ) :
    scoreLowConstant c R s < ⊤ := by
  have hV : volume (Metric.closedBall (0 : Space3) R) < ⊤ := measure_closedBall_lt_top
  exact ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV.ne⟩)
    ENNReal.ofReal_lt_top

private theorem scoreLowJacobian {b : ℝ} (hb : 0 < b) (D : ℝ) (hD : 0 ≤ D) :
    ENNReal.ofReal ((b ^ 3)⁻¹ * Real.sqrt b * D) * ENNReal.ofReal (b ^ (3/2 : ℝ)) =
      ENNReal.ofReal (D / b) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : Real.sqrt b * b ^ (3/2 : ℝ) = b ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, show (1/2 : ℝ) + 3/2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  calc
    _ = (b ^ 3)⁻¹ * (Real.sqrt b * b ^ (3/2 : ℝ)) * D := by ring
    _ = _ := by rw [hp]; field_simp

private theorem scoreLow_weighted {c : Constants} {j : ℕ} {R : ℝ} {s : ℕ}
    {F M : Space3 → ℂ} (hf : MemLp F 2 volume) (hm : AEStronglyMeasurable M volume)
    (hs : ∀ k, F ((physicalS j * c.length)⁻¹ • k) ≠ 0 → ‖k‖ ≤ R)
    (hM : ∀ k, F ((physicalS j * c.length)⁻¹ • k) ≠ 0 →
      ‖M k‖ ≤ ((physicalS j * c.length)^3)⁻¹ * Real.sqrt (physicalS j * c.length) *
        lowCoefficient c.hbar R s)
    (hR : 1 ≤ R) :
    combinedFourierNorm (fun k => M k * F ((physicalS j * c.length)⁻¹ • k)) ≤
      scoreLowConstant c R s * (eLpNorm F 2 volume * ENNReal.ofReal ((physicalS j)⁻¹)) := by
  let b := physicalS j * c.length
  have hb : 0 < b := apertureLength_pos c j
  have hS : 0 < physicalS j := pow_pos (by norm_num) _
  have hq := c.quantum
  have hD : 0 ≤ lowCoefficient c.hbar R s := by unfold lowCoefficient; positivity
  obtain ⟨h₂, h₁⟩ := scoreMultiplier_norms (0 : Space3) hb hf hm
    (fun k hk => hs k (by simpa only [add_zero] using hk))
    (fun k hk => hM k (by simpa only [add_zero] using hk))
  have hjac : ENNReal.ofReal (((physicalS j * c.length)^3)⁻¹ * Real.sqrt (physicalS j * c.length) *
      lowCoefficient c.hbar R s) * ENNReal.ofReal (b ^ (3/2 : ℝ)) =
      ENNReal.ofReal (lowCoefficient c.hbar R s / b) := scoreLowJacobian hb _ hD
  simp only [add_zero, hjac] at h₂ h₁
  unfold combinedFourierNorm scoreLowConstant lowBall
  have hsep : ENNReal.ofReal (lowCoefficient c.hbar R s / b) =
      ENNReal.ofReal (lowCoefficient c.hbar R s / c.length) * ENNReal.ofReal ((physicalS j)⁻¹) := by
    have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    rw [← ENNReal.ofReal_mul (div_nonneg hD hlen.le)]
    congr 1
    unfold b
    field_simp
  exact (add_le_add h₁ h₂).trans_eq (by rw [hsep]; ring)

private def lowQWeight (h b : ℝ) (s : ℕ) (k : Space3) : ℝ :=
  (bracket k)^s * (b^3)⁻¹ * (Real.sqrt (2*h) / 2) * (Real.sqrt ‖b⁻¹ • k‖)⁻¹

private def lowPWeight (h b : ℝ) (s : ℕ) (k : Space3) : ℝ :=
  (bracket k)^s * (b^3)⁻¹ * b * (Real.sqrt (2*h) / 2) * Real.sqrt ‖b⁻¹ • k‖

private theorem lowWeight_bounds {h b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (s : ℕ)
    (k : Space3) (hk : 1 / R ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
    lowQWeight h b s k ≤ (b^3)⁻¹ * Real.sqrt b * lowCoefficient h R s ∧
    lowPWeight h b s k ≤ (b^3)⁻¹ * Real.sqrt b * lowCoefficient h R s ∧
    ∀ m : Axis, ‖k m‖ * lowQWeight h b s k ≤ (b^3)⁻¹ * Real.sqrt b * lowCoefficient h R s := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hkp : 0 < ‖k‖ := (one_div_pos.mpr hRp).trans_le hk.1
  have hbr : (bracket k)^s ≤ (Real.sqrt (1 + R^2))^s := by
    unfold bracket
    gcongr
    exact hk.2
  have hroot : Real.sqrt ‖b⁻¹ • k‖ = (Real.sqrt b)⁻¹ * Real.sqrt ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
      Real.sqrt_mul (inv_nonneg.mpr hb.le), Real.sqrt_inv]
  have hq : (Real.sqrt ‖k‖)⁻¹ ≤ Real.sqrt R := by
    rw [← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr hRp) hk.1
  have hp : Real.sqrt ‖k‖ ≤ Real.sqrt R := Real.sqrt_le_sqrt hk.2
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hs₂ : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
    apply (mul_inv_eq_iff_eq_mul₀ hs).2
    rw [← pow_two, Real.sq_sqrt hb.le]
  have hQ : lowQWeight h b s k ≤ (b^3)⁻¹ * Real.sqrt b *
      ((Real.sqrt (1 + R^2))^s * (Real.sqrt (2*h) / 2) * Real.sqrt R) := by
    unfold lowQWeight
    rw [hroot, mul_inv, inv_inv]
    calc
      _ = (b^3)⁻¹ * Real.sqrt b *
          ((bracket k)^s * (Real.sqrt (2*h) / 2) * (Real.sqrt ‖k‖)⁻¹) := by ring
      _ ≤ _ := by gcongr
  have hP : lowPWeight h b s k ≤ (b^3)⁻¹ * Real.sqrt b *
      ((Real.sqrt (1 + R^2))^s * (Real.sqrt (2*h) / 2) * Real.sqrt R) := by
    unfold lowPWeight
    rw [hroot]
    calc
      _ = (b^3)⁻¹ * (b * (Real.sqrt b)⁻¹) *
          ((bracket k)^s * (Real.sqrt (2*h) / 2) * Real.sqrt ‖k‖) := by ring
      _ ≤ _ := by rw [hs₂]; gcongr
  unfold lowCoefficient
  set D := (b^3)⁻¹ * Real.sqrt b *
      ((Real.sqrt (1 + R^2))^s * (Real.sqrt (2*h) / 2) * Real.sqrt R) with hD
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hR' : (b^3)⁻¹ * Real.sqrt b *
      ((Real.sqrt (1 + R^2))^s * (Real.sqrt (2*h) / 2) * Real.sqrt R * R) = D * R := by
    rw [hD]
    ring
  rw [hR']
  refine ⟨hQ.trans (le_mul_of_one_le_right hD₀ hR), hP.trans (le_mul_of_one_le_right hD₀ hR), ?_⟩
  intro m
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le k m).trans hk.2) hD₀)

private theorem lowMode_branch {c : Constants} {j : ℕ} {R : ℝ} {s : ℕ}
    {F : Space3 → ℂ} (hf : MemLp F 2 volume) (hR : 1 ≤ R)
    (hF : ∀ k, F ((physicalS j * c.length)⁻¹ • k) ≠ 0 → 1 / R ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    (σ : ℂ) (hσ : ‖σ‖ = 1) (m : Axis) :
    let b := physicalS j * c.length
    let ξ := fun k : Space3 => b⁻¹ • k
    let Q := fun k => (lowQWeight c.hbar b s k : ℂ) * F (ξ k)
    let P := fun k => (σ * (lowPWeight c.hbar b s k : ℂ)) * F (ξ k)
    let D := fun k => (Complex.I * (k m : ℂ) * (lowQWeight c.hbar b s k : ℂ)) * F (ξ k)
    let B := scoreLowConstant c R s * (eLpNorm F 2 volume * ENNReal.ofReal ((physicalS j)⁻¹))
    combinedFourierNorm Q ≤ B ∧ combinedFourierNorm P ≤ B ∧ combinedFourierNorm D ≤ B := by
  let b := physicalS j * c.length
  have hb : 0 < b := apertureLength_pos c j
  have hQ : Measurable (fun k => lowQWeight c.hbar b s k) := by unfold lowQWeight bracket; fun_prop
  have hP : Measurable (fun k => lowPWeight c.hbar b s k) := by unfold lowPWeight bracket; fun_prop
  have hq : Measurable (fun k => (lowQWeight c.hbar b s k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hQ
  have hp : Measurable (fun k => σ * (lowPWeight c.hbar b s k : ℂ)) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp hP)
  have hd : Measurable (fun k : Space3 => Complex.I * (k m : ℂ) * (lowQWeight c.hbar b s k : ℂ)) :=
    (measurable_const.mul (by fun_prop)).mul hq
  have hq₀ (k : Space3) : 0 ≤ lowQWeight c.hbar b s k := by unfold lowQWeight bracket; positivity
  have hp₀ (k : Space3) : 0 ≤ lowPWeight c.hbar b s k := by unfold lowPWeight bracket; positivity
  have hs (k : Space3) (hk : F (b⁻¹ • k) ≠ 0) := (hF k hk).2
  refine ⟨scoreLow_weighted hf hq.aestronglyMeasurable hs ?_ hR,
    scoreLow_weighted hf hp.aestronglyMeasurable hs ?_ hR,
    scoreLow_weighted hf hd.aestronglyMeasurable hs ?_ hR⟩
  · intro k hk
    rw [Complex.norm_real, Real.norm_of_nonneg (hq₀ k)]
    exact (lowWeight_bounds hb hR s k (hF k hk)).1
  · intro k hk
    rw [norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀ k)]
    exact (lowWeight_bounds hb hR s k (hF k hk)).2.1
  · intro k hk
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hq₀ k)]
    exact (lowWeight_bounds hb hR s k (hF k hk)).2.2 m

private theorem scoreLow_sum {f g u : Space3 → ℂ} {B : ℝ≥0∞}
    (hu : u =ᵐ[volume] f + g) (hF : combinedFourierNorm f ≤ B) (hG : combinedFourierNorm g ≤ B) :
    combinedFourierNorm u ≤ 2 * B := by
  unfold combinedFourierNorm at *
  rw [eLpNorm_congr_ae hu, eLpNorm_congr_ae hu]
  calc
    _ ≤ (eLpNorm f 1 volume + eLpNorm g 1 volume) +
        (eLpNorm f 2 volume + eLpNorm g 2 volume) :=
      add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le (by norm_num))
    _ = (eLpNorm f 1 volume + eLpNorm f 2 volume) +
        (eLpNorm g 1 volume + eLpNorm g 2 volume) := by ac_rfl
    _ ≤ B + B := add_le_add hF hG
    _ = _ := (two_mul _).symm

/-- A single untagged mode has an inverse-mesh bound for all three weighted
zero-tone Fourier rows. The derivative is the multiplier of the zero-slope
modulation derivative. Both reflected branches are included. -/
theorem apertureLow_weighted_rows {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) {i : Fin d} (hi : Z.tag i = none) (u : Label)
    (z : ℂ) (hu : amplitude c.hbar u = z • Z.f i) (s : ℕ) (a : Component) (m : Axis) :
    let b := physicalS j * c.length
    let Q := fun k => ((bracket k)^s : ℝ) * transform (fun p => sliceComponent a u.1 (b • p)) k
    let P := fun k => ((bracket k)^s : ℝ) * transform (fun p => b * sliceComponent a u.2 (b • p)) k
    let D := fun k => Complex.I * (k m : ℂ) * Q k
    let B := 2 * (scoreLowConstant c Z.R s * (‖z‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹)))
    (eLpNorm Q 1 volume + eLpNorm Q 2 volume ≤ B) ∧
    (eLpNorm P 1 volume + eLpNorm P 2 volume ≤ B) ∧
    (eLpNorm D 1 volume + eLpNorm D 2 volume ≤ B) := by
  let b := physicalS j * c.length
  let f : Amp := z • Z.f i
  let F := fun k => f k a
  let G := fun k => realMate f k a
  let B := scoreLowConstant c Z.R s * (‖z‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹))
  have hb : 0 < b := apertureLength_pos c j
  have hA : Amplitude (Z.f i) := (Z.finite.2 i).1.1
  have hf : Amplitude f := amplitude_smul z hA
  have hg : Amplitude (realMate f) := mate_valid hf
  have hfi : normAmp (Z.f i) = 1 := by simp [normAmp, Z.basis]
  have hfn : normAmp f = ‖z‖ := by
    rw [← ampLp_norm hf, show f = z • Z.f i from rfl, ampLp_smul z hA,
      norm_smul, ampLp_norm hA, hfi, mul_one]
  have hgn : normAmp (realMate f) = ‖z‖ := by
    unfold normAmp
    rw [mate_pair, Complex.conj_re, ← normAmp, hfn]
  have hFs (k : Space3) (hk : F (b⁻¹ • k) ≠ 0) : 1 / Z.R ≤ ‖k‖ ∧ ‖k‖ ≤ Z.R :=
    apertureLow_support Z hi (fun h => hk (by
      change z * Z.f i (b⁻¹ • k) a = 0
      rw [congrFun h a, Pi.zero_apply, mul_zero]))
  have hGs (k : Space3) (hk : G (b⁻¹ • k) ≠ 0) : 1 / Z.R ≤ ‖k‖ ∧ ‖k‖ ≤ Z.R :=
    apertureLow_mate_support Z hi (fun h => hk (by
      have he := congrFun h a
      change conj (Z.f i (-(b⁻¹ • k)) a) = 0 at he
      have hv := (map_eq_zero_iff _ (starRingEnd ℂ).injective).1 he
      change conj (z * Z.f i (-(b⁻¹ • k)) a) = 0
      rw [hv, mul_zero, map_zero]))
  have hFbound : eLpNorm F 2 volume ≤ ‖z‖ₑ := by
    rw [← ofReal_norm, ← hfn]
    exact component_eLpNorm_bound hf a
  have hGbound : eLpNorm G 2 volume ≤ ‖z‖ₑ := by
    rw [← ofReal_norm, ← hgn]
    exact component_eLpNorm_bound hg a
  obtain ⟨hFQ, hFP, hFD⟩ :=
    lowMode_branch (c := c) (j := j) (s := s) (hf.1 a) Z.finite.1 hFs (-Complex.I)
      (by simp) m
  obtain ⟨hGQ, hGP, hGD⟩ :=
    lowMode_branch (c := c) (j := j) (s := s) (hg.1 a) Z.finite.1 hGs Complex.I
      Complex.norm_I m
  have hF' : scoreLowConstant c Z.R s * (eLpNorm F 2 volume * ENNReal.ofReal ((physicalS j)⁻¹)) ≤ B :=
    by dsimp [B]; gcongr
  have hG' : scoreLowConstant c Z.R s * (eLpNorm G 2 volume * ENNReal.ofReal ((physicalS j)⁻¹)) ≤ B :=
    by dsimp [B]; gcongr
  dsimp only at hFQ hFP hFD hGQ hGP hGD ⊢
  refine ⟨scoreLow_sum ?_ (hFQ.trans hF') (hGQ.trans hG'),
    scoreLow_sum ?_ (hFP.trans hF') (hGP.trans hG'),
    scoreLow_sum ?_ (hFD.trans hF') (hGD.trans hG')⟩
  all_goals
    filter_upwards [ae_iff.mpr (by simp : volume {k : Space3 | ¬k ≠ 0} = 0)] with k hk
    have hξ : b⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero hb.ne') hk
    obtain ⟨hqu, hpu⟩ := scoreSliceFourier_dilate hb u a k
    obtain ⟨hq, hp⟩ := amplitude_slice_quadratures c.quantum u hξ a
    change amplitude c.hbar u = f at hu
    rw [hu] at hq hp
    dsimp only [b] at hqu hpu hq hp
    rw [Pi.add_apply]
    first | rw [hqu, hq] | rw [hpu, hp]
    simp only [lowQWeight, lowPWeight, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring

end QG.Scalar.Laboratory
