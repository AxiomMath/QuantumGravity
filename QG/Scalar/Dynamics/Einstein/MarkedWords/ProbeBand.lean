import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeRegion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

/-! Exact probe locality between nested polynomial annuli. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private shift_preserves_zeros shearKick_commutes_of_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

set_option autoImplicit false

private theorem probeBand_annuli {c : Constants} {C α β η : ℝ}
    (hC : 1 ≤ C) (hη : 0 < η) (hβ : η < β) (hα : β < α) :
    ∀ᶠ d : ℝ in atTop, ∃ δ > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∃ L > (0 : ℝ),
      probeBand c C d α β = {k | δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L} ∧
      impulseAnnulus δ R L ⊆ probeBand c C d (α+η) (β-η) := by
  have hC₀ := zero_lt_one.trans_le hC
  have hβ₀ := hη.trans hβ
  have hα₀ := hβ₀.trans hα
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let R := C / c.length
  let K := 2 + 2*(1+R)*c.length
  let Q := 3 + 2*C*c.length
  have hR : 0 ≤ R := div_nonneg hC₀.le hc.le
  have hK : 0 < K := by dsimp only [K]; positivity
  have hQ : 1 ≤ Q := by dsimp only [Q]; linarith [show 0 ≤ 2*C*c.length by positivity]
  have hQ₀ := zero_lt_one.trans_le hQ
  have hLog := (isLittleO_log_rpow_atTop hη).bound (show 0 < (2*K*α)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2*K*(1+Real.log Q))] with d hd hLogD hLarge
  have hd₀ := zero_lt_one.trans_le hd
  let L := d^β
  let δ := d^(β-α) / (C*c.length)
  let H := rareReturn_annularLog δ L
  let e := 2 + (1 + 2/δ)*L
  have hL : 0 < L := Real.rpow_pos_of_pos hd₀ _
  have hδ : 0 < δ := div_pos (Real.rpow_pos_of_pos hd₀ _) (mul_pos hC₀ hc)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hPowα := Real.one_le_rpow hd hα₀.le
  have hδL : δ/L = d^(-α)/(C*c.length) := calc
    _ = (d^(β-α)/d^β)/(C*c.length) := by dsimp only [δ, L]; ring
    _ = _ := by rw [← Real.rpow_sub hd₀, show β-α-β = -α by ring]
  have hLδ : L/δ = C*c.length*d^α := calc
    _ = (C*c.length)*(d^β/d^(β-α)) := by
      dsimp only [δ, L]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hd₀ (β-α))]
    _ = _ := by rw [← Real.rpow_sub hd₀, show β-(β-α) = α by ring]
  have hRDiv : R/L = (C*d^(-β))/c.length := by
    dsimp only [R, L]
    rw [Real.rpow_neg hd₀.le]
    ring
  have he : 1 ≤ e := by dsimp only [e]; linarith [show 0 ≤ (1+2/δ)*L by positivity]
  have heBound : e ≤ Q*d^α := calc
    _ = 2 + L + 2*(L/δ) := by dsimp only [e]; ring
    _ ≤ 2*d^α + d^α + 2*(C*c.length*d^α) := by
      rw [hLδ]
      exact add_le_add (add_le_add (show (2 : ℝ) ≤ 2*d^α by linarith only [hPowα])
        (Real.rpow_le_rpow_of_exponent_le hd hα.le)) le_rfl
    _ = _ := by dsimp only [Q]; ring
  have hLogE : Real.log e ≤ Real.log Q + α * Real.log d := by
    have hh := Real.log_le_log (zero_lt_one.trans_le he) heBound
    rwa [Real.log_mul hQ₀.ne' (Real.rpow_pos_of_pos hd₀ α).ne', Real.log_rpow hd₀] at hh
  have hLog₀ := Real.log_nonneg he
  have hHBound : H ≤ 1 + Real.log Q + α * Real.log d := by
    refine (show H ≤ 1 + Real.log e from max_le (by linarith)
      ((Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩)).trans ?_
    linarith only [hLogE]
  have hdη : 0 ≤ d^η := Real.rpow_nonneg hd₀.le _
  have hLogD' : Real.log d ≤ (2*K*α)⁻¹ * d^η := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hdη] using hLogD)
  have hSmall : K*α*Real.log d ≤ d^η / 2 := calc
    _ ≤ (K*α)*((2*K*α)⁻¹ * d^η) :=
      mul_le_mul_of_nonneg_left hLogD' (mul_nonneg hK.le hα₀.le)
    _ = _ := by field_simp [hK.ne', hα₀.ne']
  have hStretch : K*H ≤ d^η := calc
    _ ≤ K*(1 + Real.log Q + α * Real.log d) := mul_le_mul_of_nonneg_left hHBound hK.le
    _ ≤ _ := by nlinarith only [hSmall, hLarge]
  have hLowerStretch : 2*H ≤ d^η :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; exact le_add_of_nonneg_right (by positivity)) hH.le).trans hStretch
  have hUpperStretch : (2*(1+R)*c.length)*H ≤ d^η :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hH.le).trans hStretch
  refine ⟨δ, hδ, R, hR, L, hL, ?_, ?_⟩
  · ext k
    change (d^(-α)/C ≤ c.length*‖k‖ ∧ c.length*‖k‖ ≤ C*d^(-β)) ↔
      δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L
    rw [hδL, hRDiv, ← div_div, div_le_iff₀ hc, le_div_iff₀ hc, mul_comm ‖k‖ c.length]
  · intro k hk
    change δ/(2*L*H) ≤ ‖k‖ ∧ ‖k‖ ≤ 2*(1+R)*H/L at hk
    change d^(-(α+η))/C ≤ c.length*‖k‖ ∧ c.length*‖k‖ ≤ C*d^(-(β-η))
    constructor
    · calc
        _ = (d^(-α)/C)/d^η := by
          rw [show -(α+η) = -α-η by ring, Real.rpow_sub hd₀]
          ring
        _ ≤ (d^(-α)/C)/(2*H) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by norm_num) hH) hLowerStretch
        _ = c.length*(δ/(2*L*H)) := by
          rw [show δ/(2*L*H) = (δ/L)/(2*H) by ring, hδL]
          field_simp [hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hk.1 hc.le
    · calc
        _ ≤ c.length*(2*(1+R)*H/L) := mul_le_mul_of_nonneg_left hk.2 hc.le
        _ = ((2*(1+R)*c.length)*H)/L := by ring
        _ ≤ d^η/L := div_le_div_of_nonneg_right hUpperStretch hL.le
        _ = d^(-(β-η)) := by
          rw [show L = d^β by rfl, ← Real.rpow_sub hd₀, show η-β = -(β-η) by ring]
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hd₀.le _) hC

private theorem probeBand_zero_contract {c : Constants} {C α β η : ℝ}
    (hC : 1 ≤ C) (hη : 0 < η) (hβ : η < β) (hα : β < α) :
    ∀ᶠ d : ℝ in atTop,
      let V := probeBand c C d α β
      let W := probeBand c C d (α+η) (β-η)
      V ⊆ W ∧ ∀ f g : Amp, Amplitude f → Amplitude g →
        (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
        (∀ᵐ k ∂volume, k ∈ W → g k = 0) →
        ∀ u, (lateShear c).A (shift f) u (shift g) = 0 := by
  filter_upwards [probeBand_annuli (c := c) hC hη hβ hα] with d hAnn V W
  obtain ⟨δ, hδ, R, hR, L, hL, hV, hW⟩ := hAnn
  have hInner : V ⊆ impulseAnnulus δ R L := fun k hk =>
    impulseAnnulus_contains hδ hR hL (hV ▸ hk)
  refine ⟨hInner.trans hW, fun f g hf hg hfV hgW u => ?_⟩
  have hVSym (k : Space3) : -k ∈ Vᶜ ↔ k ∈ Vᶜ := by simp [V, probeBand, frequency]
  have hWSym (k : Space3) : -k ∈ W ↔ k ∈ W := by simp [W, probeBand, frequency]
  have hShiftF := shift_preserves_zeros hf hVSym hfV
  have hShiftG := shift_preserves_zeros hg hWSym hgW
  obtain ⟨_, _, hContract⟩ := rareReturn_annular_linear_contraction (lateShear c) hδ hR
  have hSupported : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (shift f) k = 0 :=
    hShiftF.mono fun k hk hOut => hk (fun hIn =>
      hOut (show k ∈ {p : Space3 | δ/L ≤ ‖p‖ ∧ ‖p‖ ≤ R/L} from hV ▸ hIn))
  exact (hContract hL (shift f) whiteBasis hSupported).2 u (shift g)
    (hShiftG.mono fun k hk hIn => hk (hW hIn))

/-- A probe in the inner annulus commutes with all displacements outside
the larger polynomial annulus. -/
theorem probeBand_local {c : Constants} {C α β η : ℝ}
    (hC : 1 ≤ C) (hη : 0 < η) (hβ : η < β) (hα : β < α) :
    ∀ᶠ d : ℝ in atTop, ∀ f : Amp, Amplitude f →
      (∀ᵐ k ∂volume, k ∉ probeBand c C d α β → f k = 0) →
      ProbeLocal c f (probeBand c C d (α+η) (β-η)) := by
  filter_upwards [probeBand_zero_contract (c := c) hC hη hβ hα] with d hSep f hf hfV
  intro t g hg hgW v
  have hScale : Amplitude (t • f) := line_valid hf t
  have hScaleV : ∀ᵐ k ∂volume, k ∉ probeBand c C d α β → (t • f) k = 0 :=
    hfV.mono fun k hk hOut => by simp [hk hOut]
  exact shearKick_commutes_of_support hScale hg
    (hScaleV.mono fun k hk hOut => hk fun hin => hOut (hSep.1 hin)) hgW
    (fun u => ((lateShear c).swap₂ _ _ _).trans (hSep.2 _ _ hScale hg hScaleV hgW u)) v

/-- A probe outside the larger annulus commutes with displacements in the
inner annulus. -/
theorem probeBand_local_compl {c : Constants} {C α β η : ℝ}
    (hC : 1 ≤ C) (hη : 0 < η) (hβ : η < β) (hα : β < α) :
    ∀ᶠ d : ℝ in atTop, ∀ f : Amp, Amplitude f →
      (∀ᵐ k ∂volume, k ∈ probeBand c C d (α+η) (β-η) → f k = 0) →
      ProbeLocal c f (probeBand c C d α β)ᶜ := by
  filter_upwards [probeBand_zero_contract (c := c) hC hη hβ hα] with d hSep f hf hfW
  intro t g hg hgV v
  have hScale : Amplitude (t • f) := line_valid hf t
  have hScaleW : ∀ᵐ k ∂volume, k ∈ probeBand c C d (α+η) (β-η) → (t • f) k = 0 :=
    hfW.mono fun k hk hIn => by simp [hk hIn]
  refine shearKick_commutes_of_support hScale hg
    (hScaleW.mono fun k hk hOut => hk (hSep.1 (by simpa using hOut))) hgV (fun u => ?_) v
  exact ((lateShear c).swap₁ _ _ _).trans
    (((lateShear c).swap₂ _ _ _).trans (hSep.2 _ _ hg hScale hgV hScaleW u))

end QG.Scalar.Dynamics.Radiation
