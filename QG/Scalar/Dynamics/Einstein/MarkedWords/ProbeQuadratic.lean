import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellStretch
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale

/-! Comoving quadratic insertion at the full probe weight. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Removal
open private stretched_shell_support from QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem probe_shell_price (cut : ShearCut) {J ε : ℝ} (hJ : 0 < J)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {K : Shell 3 → ℂ},
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ {L : ℝ}, 1 ≤ L → ∀ k : Shell 3,
      ‖rareReturn_dilatedShell L K k‖ * probeRemovalWeight m (k 1) * probeRemovalWeight m (k 2) ≤
        C * (L^ε/L) * probeRemovalWeight (2*m+2) (k 0) * probePlaneEnvelope (k 1) := by
  obtain ⟨D,hD,h⟩ := shellStretch_power (2*m+10) hε
  refine ⟨12*J*D, by positivity, ?_⟩
  intro K hRatio hZero L hL k
  have hL₀ := zero_lt_one.trans_le hL
  let r := ‖k 0‖
  have hE : 0 ≤ probePlaneEnvelope (k 1) := by unfold probePlaneEnvelope; positivity
  by_cases hz : K (fun j => L⁻¹ • k j) = 0
  · simp only [rareReturn_dilatedShell, hz, mul_zero, norm_zero, zero_mul]
    unfold probeRemovalWeight removalWeight
    positivity
  have hr : 0 < r := (stretched_shell_support cut hL₀ k fun he => hz (hZero _ he)).1
  have hR : 0 ≤ legLoss r := zero_le_one.trans (le_max_left _ _)
  refine (weighted_dilated_shell cut hJ hRatio hZero m hL k).trans ?_
  apply mul_le_mul_of_nonneg_right _ hE
  calc
    _ ≤ 12*J/L * (D*L^ε*legLoss r) * ((1+r)^(2*m+2)*legLoss r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h hr hL) (by positivity))
        (by positivity)
    _ = 12*J*D * (L^ε/L) * ((1+r)^(2*m+2) * legLoss r ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (legLoss_sq hr)
      (by positivity)) (by positivity)

private theorem probe_plane_price (cut : ShearCut) {J ε : ℝ} (hJ : 0 < J)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {K : Shell 3 → ℂ}, Measurable K →
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ {L : ℝ}, 1 ≤ L → ∀ a : Component,
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (probeRemovalWeight (2*m+2)) f) →
      let g := dilate L⁻¹ (frameRep (shift (dilate L f)))
      let F := firstLeg a (rareReturn_dilatedShell L K) g
      MemLp F 2 volume ∧ MemLp (costPlane m F) 2 volume ∧
        (∫ p, ‖costPlane m F p‖ ^ 2) ≤
          (C * (L^ε/L) * normAmp (weightAmp (probeRemovalWeight (2*m+2)) f))^2 := by
  obtain ⟨D,hD,hd⟩ := probe_shell_price cut hJ hε m
  obtain ⟨A,hA,ha⟩ := weighted_probe_plane m (2*m+2)
  refine ⟨2*A*D, by positivity, ?_⟩
  intro K hK hRatio hZero L hL a f hf hw g F
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL₀) (frameRep_real _).1
  obtain ⟨hgw, hgn⟩ := undilated_shift_weight hL₀ hf (2*m+2) hw
  obtain ⟨hF,hCost,hPrice⟩ := ha a (by positivity : 0 ≤ D * (L^ε/L))
    (rareReturn_dilatedShell_measurable L hK) (hd hRatio hZero hL) hg hgw
  refine ⟨hF, hCost, hPrice.trans (pow_le_pow_left₀
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_ _)⟩
  exact (mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ A * (D * (L^ε/L)))).trans_eq (by ring)

/-- The two retained leg weights are absorbed into the original probe budget
on the contracted leg, down to zero frequency. -/
theorem probe_quadratic_graph {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp}, Probe c f →
      ((A.form (shift (dilate L f))).quadraticPart.pullback
        (dilationFrame (zero_lt_one.trans_le hL))).GraphControl S B (S.jointEnergy c.hbar 1)
          (fun m => C m * (L^ε/L) * normAmp (weightAmp (probeRemovalWeight (2*(m+1)+2)) f)) := by
  obtain ⟨J, K, hJ, hK, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hControl⟩ := WickForm.graphControl_of_weighted_planes_on_scale c.quantum S
    (S.jointScale c.quantum zero_le_one)
  choose D hD hPlane using fun m : ℕ => probe_plane_price A.cut (by positivity : 0 < 3*J) hε (m+1)
  refine ⟨fun m => C m * D m, fun m => mul_pos (hC m) (hD m), ?_⟩
  intro L hL f hf
  have hL₀ := zero_lt_one.trans_le hL
  let d := shift (dilate L f)
  let g := dilate L⁻¹ (frameRep d)
  let K₀ (i : Spins 3) (k : Shell 3) := (3 : ℂ) * K k i
  let F (i : Spins 3) := firstLeg (i 0) (rareReturn_dilatedShell L (K₀ i)) g
  let P := (A.form d).quadraticPart.pullback (dilationFrame hL₀)
  have hK₀ (i : Spins 3) : Measurable (K₀ i) := measurable_const.mul (hK i)
  have hR (i : Spins 3) (k : Shell 3) :
      ‖K₀ i k‖ ≤ 3*J * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) := by
    simp only [K₀, norm_mul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (hRatio k i) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
  have hz (i : Spins 3) (k : Shell 3) (he : A.cut.weight k = 0) : K₀ i k = 0 := by
    simp only [K₀, hZero k i he, mul_zero]
  let M (m : ℕ) := D m * (L^ε/L) * normAmp (weightAmp (probeRemovalWeight (2*(m+1)+2)) f)
  have hM (m : ℕ) : 0 ≤ M m :=
    mul_nonneg (mul_nonneg (hD m).le (by positivity)) (Real.sqrt_nonneg _)
  have hCosts (m : ℕ) (i : Spins 3) :=
    hPlane m (hK₀ i) (hR i) (hz i) hL (i 0) hf.1 (probeRemoval_of_probe _ hf)
  have hP (u v : realFrameSpace) : P.B u v = ∑ i : Spins 3, (∫ p, F i p *
      frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    change (A.form d).B (dilationFrame hL₀ u) (dilationFrame hL₀ v) = _
    rw [A.form_B, hEval, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← rareReturn_dilated_pair_symbol hL₀ (K₀ i) (i 0) (i 1) (i 2) (frameRep d) u v]
    have he : (∫ p, spinTriple (i 0) (i 1) (i 2) (K₀ i) (frameRep d)
        (frameRep (dilationFrame hL₀ u)) (frameRep (dilationFrame hL₀ v)) p) =
        (3 : ℂ) * ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep d)
          (frameRep (dilationFrame hL₀ u)) (frameRep (dilationFrame hL₀ v)) p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      simp only [spinTriple, K₀]
      ring
    rw [he]
    simp [Complex.mul_re]
  have h := hControl B P F M (by simp [P, WickForm.pullback, WickForm.quadraticPart]) rfl
    hM hP (fun i => (hCosts 0 i).1) (fun m i => (hCosts m i).2.1) (fun m i => (hCosts m i).2.2)
  convert h using 2
  dsimp only [M]
  ring

end QG.Scalar.Dynamics.Einstein
