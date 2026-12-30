import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCarrierChart
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorInfrared
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickGradient

/-! The common-input Weyl estimate for the compact and dated precursor planes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Approximation QG.Oscillator QG.Spectral
open QG.Scalar.Fields QG.Scalar.Laboratory

namespace QG.Scalar.Binding.ReceiptPrecursorWeylRate

open ReceiptPrecursorAxis (datedAxis lowerEdge_pos axis_valid axis_unit)
open ReceiptPrecursorCompactPair (canonicalPosition canonicalMomentum canonical_shift exchange
  rawPairing weylScale)
open ReceiptPrecursorCarrierChart (datedOrdinaryAction ordinaryAction_apply)
open ReceiptPrecursorSwapComparison (exchangeSign ordinaryWeyl_difference_graph)
open ReceiptWickGradient (linearPart ray_increment_action)
open private zeta zeta_sq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCarrierChart
open private transform_zero from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompact

variable {c : Constants} {θ R : ℝ}

/-- The normalized position amplitude of the actual compact Weyl plane. -/
def compactPositionAmp (c : Constants) (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R) : Amp :=
  amplitude c.hbar (canonicalPosition c H hθ hR)

private def compactMomentumAmp (c : Constants) (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R) : Amp :=
  amplitude c.hbar (canonicalMomentum c H hθ hR)

private def compactAmp (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R)
    (t : PhaseSpace (1 + 0)) : Amp :=
  t.fst 0 • compactPositionAmp c H hθ hR + t.snd 0 • compactMomentumAmp c H hθ hR

private def datedAmp (H : Harmonics) (hR : 0 < R) (t : PhaseSpace (1 + 0)) : Amp :=
  zeta t • datedAxis c H hR

private theorem compactAmp_valid (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R)
    (t : PhaseSpace (1 + 0)) : Amplitude (compactAmp (c := c) H hθ hR t) :=
  amplitude_add (line_valid (amplitude_valid c.quantum _) _) (line_valid (amplitude_valid c.quantum _) _)

private theorem datedAmp_valid (H : Harmonics) (hR : 0 < R) (t : PhaseSpace (1 + 0)) :
    Amplitude (datedAmp (c := c) H hR t) :=
  amplitude_smul _ (axis_valid H (lowerEdge_pos c hR))

private theorem abs_fst_le (t : PhaseSpace (1 + 0)) : |t.fst 0| ≤ ‖t‖ :=
  (PiLp.norm_apply_le t.fst 0).trans (WithLp.norm_fst_le _ t)

private theorem abs_snd_le (t : PhaseSpace (1 + 0)) : |t.snd 0| ≤ ‖t‖ :=
  (PiLp.norm_apply_le t.snd 0).trans (WithLp.norm_snd_le _ t)

private theorem datedAmp_norm (H : Harmonics) (hR : 0 < R) (t : PhaseSpace (1 + 0)) :
    normAmp (datedAmp (c := c) H hR t) ≤ ‖t‖ := by
  have ha : Amplitude (datedAxis c H hR) := axis_valid H (lowerEdge_pos c hR)
  have hn : normAmp (datedAxis c H hR) = 1 := by simp [normAmp, datedAxis, axis_unit]
  rw [datedAmp, ← ampLp_norm (amplitude_smul (zeta t) ha), ampLp_smul _ ha, norm_smul,
    ampLp_norm ha, hn, mul_one]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [zeta_sq]
  linarith [sq_nonneg ‖t‖]

private theorem real_smul_amp (a : ℝ) (f : Amp) : a • f = (a : ℂ) • f := by
  funext k i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem datedAmp_coords (H : Harmonics) (hR : 0 < R) (t : PhaseSpace (1 + 0)) :
    datedAmp (c := c) H hR t = t.fst 0 • (weylScale • datedAxis c H hR) +
      t.snd 0 • (weylScale • (Complex.I • datedAxis c H hR)) := by
  simp only [datedAmp, zeta, weylScale, real_smul_amp, Complex.ofReal_inv, smul_smul, ← add_smul]
  congr 1
  ring

private theorem two_axis_difference (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R)
    (t : PhaseSpace (1 + 0)) :
    compactAmp (c := c) H hθ hR t - datedAmp (c := c) H hR t =
      (-t.fst 0) • (weylScale • datedAxis c H hR - compactPositionAmp c H hθ hR) +
      (-t.snd 0) • (weylScale • (Complex.I • datedAxis c H hR) - compactMomentumAmp c H hθ hR) := by
  rw [datedAmp_coords, compactAmp]
  simp only [smul_sub, neg_smul]
  abel

private theorem weightAmp_axial (w : Space3 → ℝ) (a b : ℝ) (f g : Amp) :
    weightAmp w (a • f + b • g) = a • weightAmp w f + b • weightAmp w g := by
  funext k i
  simp only [weightAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem normAmp_weight_le {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 1) f)) :
    normAmp f ≤ normAmp (weightAmp (labelWeight 1) f) := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (amplitude_integrable hf hf), ← integral_re (amplitude_integrable hw hw)]
  apply Real.sqrt_le_sqrt
  apply integral_mono (amplitude_integrable hf hf).re (amplitude_integrable hw hw).re
  intro k
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw₁ : 1 ≤ labelWeight 1 k := by
    unfold labelWeight
    rw [pow_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hfi : ‖f k i‖ ≤ ‖weightAmp (labelWeight 1) f k i‖ := by
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hw₁)]
    exact le_mul_of_one_le_left (norm_nonneg _) hw₁
  simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) hfi 2

private theorem weighted_label_rate (c : Constants) (H : Harmonics) (hθ : 0 < θ) (j : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ t : PhaseSpace (1 + 0),
        let e := weightAmp (labelWeight 1) (compactAmp (c := c) H hθ hR t - datedAmp (c := c) H hR t)
        Amplitude e ∧ normAmp e ≤ (2 * D / R ^ j) * ‖t‖ := by
  obtain ⟨D, hD, hRate⟩ := ReceiptPrecursorInfrared.canonical_labelWeight_rapid c H hθ 1 j
  refine ⟨D, hD, fun R hR hR₁ hLarge hPair t => ?_⟩
  let eQ := weightAmp (labelWeight 1) (weylScale • datedAxis c H hR - compactPositionAmp c H hθ hR)
  let eP := weightAmp (labelWeight 1) (weylScale • (Complex.I • datedAxis c H hR) - compactMomentumAmp c H hθ hR)
  obtain ⟨⟨hq, hnq⟩, ⟨hp, hnp⟩⟩ : (Amplitude eQ ∧ normAmp eQ ≤ D / R ^ j) ∧
      (Amplitude eP ∧ normAmp eP ≤ D / R ^ j) := hRate R hR hR₁ hLarge hPair
  dsimp only
  rw [two_axis_difference, weightAmp_axial]
  change Amplitude ((-t.fst 0) • eQ + (-t.snd 0) • eP) ∧
    normAmp ((-t.fst 0) • eQ + (-t.snd 0) • eP) ≤ _
  rw [real_smul_amp (-t.fst 0) eQ, real_smul_amp (-t.snd 0) eP]
  let hq' := amplitude_smul ((-t.fst 0 : ℝ) : ℂ) hq
  let hp' := amplitude_smul ((-t.snd 0 : ℝ) : ℂ) hp
  refine ⟨amplitude_add hq' hp', ?_⟩
  rw [← ampLp_norm (amplitude_add hq' hp'), ampLp_add hq' hp', ampLp_smul _ hq, ampLp_smul _ hp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, ampLp_norm hq, ampLp_norm hp]
  calc
    _ ≤ ‖t‖ * (D / R ^ j) + ‖t‖ * (D / R ^ j) := add_le_add
      (mul_le_mul (abs_fst_le t) hnq (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_le_mul (abs_snd_le t) hnp (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem compactMomentum_shift (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R) :
    shift (compactMomentumAmp c H hθ hR) = 0 := by
  unfold compactMomentumAmp canonicalMomentum
  rw [shift_label_smul c.quantum]
  have hz : commutingShift (ReceiptPrecursorCompact.momentumLabel c H hθ hR) = 0 := by
    funext k i
    rcases i with ⟨i,j⟩ | ⟨⟩
    · change fourierSlice ((0 : TT), ReceiptPrecursorCompact.momentumData c H hθ hR) k (tt i j) = 0
      change transform (⇑(0 : Test)) k = 0
      exact transform_zero k
    · change ‖k‖ * fourierSlice (0 : Slice) k sc = 0
      simp [fourierSlice_zero]
  rw [shift_zero_of_commuting c.quantum hz, smul_zero]

private theorem compact_shift (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R)
    (t : PhaseSpace (1 + 0)) :
    shift (compactAmp (c := c) H hθ hR t) = t.fst 0 • shift (compactPositionAmp c H hθ hR) := by
  have hq : Amplitude (compactPositionAmp c H hθ hR) := amplitude_valid c.quantum _
  have hp : Amplitude (compactMomentumAmp c H hθ hR) := amplitude_valid c.quantum _
  rw [compactAmp, shift_add (line_valid hq _) (line_valid hp _), real_smul_amp (t.fst 0),
    real_smul_amp (t.snd 0), shift_smul _ hq, shift_smul _ hp, compactMomentum_shift, smul_zero, add_zero]


private theorem action_delta {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (P : WickForm) {u y : H.E} (hy : Graph (P.stoneSpectrum S b).operator u y) (τ : ℝ) :
    ‖P.action S b τ u - u‖ ≤ |τ| * ‖y‖ := by
  let F (s : ℝ) := P.action S b (s * τ) u
  have hd (s : ℝ) : HasDerivAt F (τ • (Complex.I • P.action S b (s * τ) y)) s := by
    have hs : HasDerivAt (fun s : ℝ => s * τ) τ s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const τ
    exact ((stoneAlong (P.stone_action S b) hy (s * τ)).2).scomp s hs
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := F) (f' := fun s => τ • (Complex.I • P.action S b (s * τ) y))
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs])
  simpa only [F, one_mul, zero_mul, WickForm.action_zero] using hb

/-- On the ordinary input, the three coefficients of the exact compact
position-ray shear are controlled at the physical time. -/
structure ShearColumnBound {H : Hilbert} (A : Shear c) (S : Sectors H) (b : WhiteBasis)
    (f : Amp) (u : H.E) (κ : ℝ) : Prop where
  quadratic : ∃ y, Graph ((A.form (shift f)).quadraticPart.stoneSpectrum S b).operator u y ∧
    |(-1 : ℝ) / c.hbar| * ‖y‖ ≤ κ
  linear : ∃ y, Graph ((linearPart (A.form (shift f))).stoneSpectrum S b).operator u y ∧
    |(-1 : ℝ) / c.hbar| * ‖y‖ ≤ κ
  scalar : |((-1 : ℝ) / c.hbar) * (A.form (shift f)).r| * ‖u‖ ≤ κ

/-- The weighted quadratic and linear graph controls supply the two
generator columns using their order-zero operator norms. -/
theorem shearColumnBound_of_graphControl {H : Hilbert} (A : Shear c) (S : Sectors H)
    (b : WhiteBasis) (f : Amp) {u z : H.E} {κ : ℝ} (Kq Kl : ℕ → ℝ)
    (hu : Graph ((S.fock c.hbar).energy.power 1) u z)
    (hq : (A.form (shift f)).quadraticPart.GraphControl S b (S.fock c.hbar).energy Kq)
    (hl : (linearPart (A.form (shift f))).GraphControl S b (S.fock c.hbar).energy Kl)
    (hqB : |(-1 : ℝ) / c.hbar| * (Kq 0 * ‖z‖) ≤ κ)
    (hlB : |(-1 : ℝ) / c.hbar| * (Kl 0 * ‖z‖) ≤ κ)
    (hrB : |((-1 : ℝ) / c.hbar) * (A.form (shift f)).r| * ‖u‖ ≤ κ) :
    ShearColumnBound A S b f u κ := by
  have he := (Boson.Removal.graphInverse_iff (S.energyScale c.quantum).nonnegative 1 u z).mp
    (by simpa only [Nat.cast_one] using hu)
  obtain ⟨Q, _, _, hQ, _, _, hQGraph, _, _⟩ := hq 0
  obtain ⟨L, _, _, hL, _, _, hLGraph, _, _⟩ := hl 0
  refine ⟨⟨Q z, ?_, ?_⟩, ⟨L z, ?_, ?_⟩, hrB⟩
  · rw [he]
    exact hQGraph z
  · exact (mul_le_mul_of_nonneg_left ((Q.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) (abs_nonneg _)).trans hqB
  · rw [he]
    exact hLGraph z
  · exact (mul_le_mul_of_nonneg_left ((L.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (abs_nonneg _)).trans hlB

private theorem shear_delta {H : Hilbert} (A : Shear c) (S : Sectors H) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) {u : H.E} {κ : ℝ} (h : ShearColumnBound A S b f u κ)
    (s : ℝ) : ‖A.twist S b (s • shift f) u - u‖ ≤ κ * (|s| + |s| ^ 2 + |s| ^ 3) := by
  let P := A.form (shift f)
  let τ := (-1 : ℝ) / c.hbar
  let Q := P.quadraticPart.action S b (τ * s)
  let M := (linearPart P).action S b (τ * s ^ 2)
  let γ := wave τ (s ^ 3 * P.r)
  have ht : A.twist S b (s • shift f) u = γ • M (Q u) := by
    rw [Shear.twist, ← shift_smul s hf]
    exact ray_increment_action A b S hf s τ u
  obtain ⟨yq, hyq, hq⟩ := h.quadratic
  obtain ⟨yl, hyl, hl⟩ := h.linear
  have hQ : ‖Q u - u‖ ≤ κ * |s| := by
    refine (action_delta S b _ hyq (τ * s)).trans ?_
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hM : ‖M u - u‖ ≤ κ * |s| ^ 2 := by
    refine (action_delta S b _ hyl (τ * s ^ 2)).trans ?_
    rw [abs_mul, abs_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg (abs_nonneg _) _)
  have hγ : ‖γ - 1‖ * ‖u‖ ≤ κ * |s| ^ 3 := by
    have he : ‖γ - 1‖ ≤ |τ * (s ^ 3 * P.r)| := by
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
    rw [show τ * (s ^ 3 * P.r) = τ * P.r * s ^ 3 by ring, abs_mul, abs_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.scalar (pow_nonneg (abs_nonneg _) _)
  rw [ht]
  calc
    _ ≤ ‖γ • M (Q u) - M (Q u)‖ + ‖M (Q u) - u‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ κ * |s| ^ 3 + (‖M (Q u) - M u‖ + ‖M u - u‖) := by
      apply add_le_add _ (norm_sub_le_norm_sub_add_norm_sub ..)
      rw [show γ • M (Q u) - M (Q u) = (γ - 1) • M (Q u) by rw [sub_smul, one_smul],
        norm_smul, M.norm_map, Q.norm_map]
      exact hγ
    _ ≤ κ * |s| ^ 3 + (κ * |s| + κ * |s| ^ 2) := by
      rw [← map_sub, M.norm_map]
      exact add_le_add (le_refl _) (add_le_add hQ hM)
    _ = _ := by ring

private theorem ordinary_sectors_eq {x : Realized c} {A : Shear c} {S : Sectors x.H}
    {b : WhiteBasis} (hx : x.θ.boundary = A.boundary S b) : faceFockSectors x.F = S := by
  change faceFockSectors x.θ.boundary.fock = S
  rw [hx]
  cases S
  rfl

private theorem compactAction_apply {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    (H : Harmonics) (hθ : 0 < θ) (hR : 0 < R) (hp : rawPairing c H hθ hR ≠ 0)
    (t : PhaseSpace (1 + 0)) (u : x.H.E) :
    (physicalPlane A S b hx w (canonical_shift c H hθ hR hp)).W t (x.J u) =
      x.J (S.displacement (compactAmp (c := c) H hθ hR t)
        (A.twist S b (t.fst 0 • shift (compactPositionAmp c H hθ hR)) u)) := by
  change w.W (planeAmp (fun _ : Fin 1 => compactPositionAmp c H hθ hR)
    (fun _ => compactMomentumAmp c H hθ hR) t) (x.J u) = _
  rw [show planeAmp (fun _ : Fin 1 => compactPositionAmp c H hθ hR)
      (fun _ => compactMomentumAmp c H hθ hR) t = compactAmp (c := c) H hθ hR t by
        rw [planeAmp, Fin.sum_univ_one]; rfl]
  rw [field_action x A S b hx w (compactAmp_valid H hθ hR t), A.W_apply, compact_shift]

private theorem datedAction_apply {x : Realized c} {A : Shear c} {S : Sectors x.H}
    {b : WhiteBasis} (hx : x.θ.boundary = A.boundary S b) (H : Harmonics) (hR : 0 < R)
    (t : PhaseSpace (1 + 0)) (u : x.H.E) :
    (datedOrdinaryAction x H hR).W t (x.J u) = x.J (S.displacement (datedAmp (c := c) H hR t) u) := by
  have he := ordinaryAction_apply x.F (datedAxis c H hR)
    (axis_valid H (lowerEdge_pos c hR)) (axis_unit H (lowerEdge_pos c hR)) x.J.symm t (x.J u)
  change (datedOrdinaryAction x H hR).W t (x.J u) = _ at he
  rw [LinearIsometryEquiv.symm_symm, x.J.symm_apply_apply, ordinary_sectors_eq hx] at he
  exact he

private theorem powers_le_cube (r : ℝ) (hr : 0 ≤ r) :
    r ≤ (1+r)^3 ∧ r^2 ≤ (1+r)^3 ∧ r^3 ≤ (1+r)^3 := by
  have h₁ : 1 ≤ 1 + r := by linarith
  have h₂ : r ≤ 1 + r := by linarith
  have h : r ^ 1 ≤ (1 + r) ^ 1 := pow_le_pow_left₀ hr h₂ 1
  exact ⟨(by simpa only [pow_one] using h.trans (pow_le_pow_right₀ h₁ (by decide : 1 ≤ 3))),
    (pow_le_pow_left₀ hr h₂ 2).trans (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 3)),
    pow_le_pow_left₀ hr h₂ 3⟩

/-- Exact installed Weyl actions on a common vector. The compact label error
is rapid in the ordinary first-energy graph, and the only extra cost is the
controlled position-ray Wick correction. -/
theorem weyl_rate {x : Realized c} (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (H : Harmonics)
    (hθ : 0 < θ) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ hp : rawPairing c H hθ hR ≠ 0,
      ∀ (u z : x.H.E) (κ : ℝ), Graph ((S.fock c.hbar).energy.power 1) u z →
      ShearColumnBound A S b (compactPositionAmp c H hθ hR) u κ → ∀ t : PhaseSpace (1 + 0),
      ‖(physicalPlane A S b hx w (canonical_shift c H hθ hR hp)).W t (x.J u) -
        (datedOrdinaryAction x H hR).W t (x.J u)‖ ≤
        (C / R ^ j * (‖z‖ + ‖u‖) + 3 * κ) * (1 + ‖t‖) ^ 3 := by
  obtain ⟨D, hD, hLabel⟩ := weighted_label_rate c H hθ j
  obtain ⟨B, hB, hOrd⟩ := ordinaryWeyl_difference_graph S c.quantum
  let C := 2 * D * (B + 1)
  refine ⟨C, by dsimp [C]; positivity, fun R hR hR₁ hR₂ hp₁ hp u z κ hu hShear t => ?_⟩
  let f := compactAmp (c := c) H hθ hR t
  let g := datedAmp (c := c) H hR t
  let d := 2 * D / R ^ j
  let p := (1 + ‖t‖) ^ 3
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hShear.scalar
  have hf : Amplitude f := compactAmp_valid H hθ hR t
  have hg : Amplitude g := datedAmp_valid H hR t
  obtain ⟨he, hne⟩ := hLabel R hR hR₁ hR₂ hp₁ t
  have hnd : normAmp (f - g) ≤ d * ‖t‖ := (normAmp_weight_le (amplitude_sub hf hg) he).trans hne
  have hng : normAmp g ≤ ‖t‖ := datedAmp_norm H hR t
  obtain ⟨ht₁, ht₂, ht₃⟩ := powers_le_cube ‖t‖ (norm_nonneg _)
  have hO : ‖S.displacement f u - S.displacement g u‖ ≤ C / R ^ j * (‖z‖ + ‖u‖) * p := by
    refine (hOrd hf hg he hu).trans ?_
    calc
      _ ≤ B * (d * ‖t‖) * ‖z‖ + ‖t‖ * (d * ‖t‖) * ‖u‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hne hB.le) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul hng hnd (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = d * ((B * ‖z‖) * ‖t‖ + ‖u‖ * ‖t‖ ^ 2) := by ring
      _ ≤ d * ((B * ‖z‖) * p + ‖u‖ * p) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht₁ (by positivity))
          (mul_le_mul_of_nonneg_left ht₂ (norm_nonneg _))) hd
      _ ≤ d * (((B + 1) * (‖z‖ + ‖u‖)) * p) := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ (by dsimp [p]; positivity)) hd
        nlinarith [mul_nonneg hB.le (norm_nonneg u), norm_nonneg z]
      _ = _ := by dsimp [C, d]; ring
  have hS : ‖A.twist S b (t.fst 0 • shift (compactPositionAmp c H hθ hR)) u - u‖ ≤ 3 * κ * p := by
    refine (shear_delta A S b (amplitude_valid c.quantum _) hShear (t.fst 0)).trans ?_
    have h₁ := (abs_fst_le t).trans ht₁
    have h₂ := (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le t) 2).trans ht₂
    have h₃ := (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le t) 3).trans ht₃
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hκ).trans_eq (by ring)
  rw [compactAction_apply w A S b hx H hθ hR hp, datedAction_apply hx, ← map_sub, x.J.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.displacement f u) _).trans ?_
  rw [← map_sub (S.displacement f), (S.displacement f).norm_map]
  exact (add_le_add hS hO).trans_eq (by dsimp only [p]; ring)


/-- The localized signed swap and the recorded dated precursor satisfy the
same common-input comparison after the finite Gaussian moment is taken. -/
theorem exchange_rate {x : Realized c} (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (H : Harmonics) (hθ : 0 < θ) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR →
      ∃ U : Unitary x.H x.H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧ ∀ (u z : x.H.E) (κ : ℝ),
        Graph ((S.fock c.hbar).energy.power 1) u z →
        ShearColumnBound A S b (compactPositionAmp c H hθ hR) u κ →
        let a := datedAxis c H hR
        let ha := axis_valid H (lowerEdge_pos c hR)
        let hn := axis_unit H (lowerEdge_pos c hR)
        let ε := C / R ^ j * (‖z‖ + ‖u‖) + 3 * κ
        ‖U (x.J u) - ReceiptPrecursor.fieldPrecursor x a ha hn (x.J u)‖ ≤
          (1 + ReceiptPrecursorExchangeKernel.atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
            (ε * 3 ^ (3 : ℕ)) * ReceiptPrecursorExchangeKernel.gaussianExchangeMoment 3) := by
  obtain ⟨C, hC, hW⟩ := weyl_rate w A S b hx H hθ j
  obtain ⟨n, hn⟩ := dense_axes
  let B : Resolution 1 0 := splitResolution n hn 1 0
  let J : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B J
  refine ⟨C, hC, fun R hR hR₁ hR₂ hp => ?_⟩
  have hp' : rawPairing c H hθ hR ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  obtain ⟨U, hSupport, hInv, hU⟩ :=
    ReceiptPrecursorSwapComparison.local_signed_exchange B J ht w A S b hx H hθ hR hp'
  refine ⟨U, hSupport, hInv, fun u z κ hu hShear => ?_⟩
  have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hShear.scalar
  exact ReceiptPrecursorCarrierChart.dated_exchange_difference B J ht x H hR
    (physicalPlane A S b hx w (canonical_shift c H hθ hR hp')) U hU (x.J u) 3 _
    (by positivity) (hW R hR hR₁ hR₂ hp hp' u z κ hu hShear)

end QG.Scalar.Binding.ReceiptPrecursorWeylRate
