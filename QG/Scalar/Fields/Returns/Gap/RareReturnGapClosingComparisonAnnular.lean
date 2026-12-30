import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonDisplacement
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonDrift

/-! Propagation through the exact restored annular displacement and the installed map. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem closing_weighted_amplitude {f : Amp} (hf : Amplitude f)
    {w : Space3 → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ᵐ k ∂volume, f k ≠ 0 → |w k| ≤ B) :
    Amplitude (weightAmp w f) ∧ normAmp (weightAmp w f) ≤ B * normAmp f := by
  let F := (B : ℂ) • f
  let g := weightAmp w f
  have hF : Amplitude F := amplitude_smul _ hf
  have hBound : ∀ᵐ k ∂volume, ∀ i, ‖g k i‖ ≤ ‖F k i‖ := by
    filter_upwards [hW] with k hk i
    by_cases hz : f k = 0
    · simp [g, F, weightAmp, hz]
    · change ‖(w k : ℂ) • f k i‖ ≤ ‖(B : ℂ) • f k i‖
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hk hz) (norm_nonneg _)
  have hg : Amplitude g := by
    refine ⟨fun i => (hF.1 i).mono ?_ (hBound.mono fun k hk => hk i), ?_⟩
    · exact hw.complex_ofReal.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (w k : ℂ) hk
  refine ⟨hg, ?_⟩
  have hMono : normAmp g ≤ normAmp F := by
    unfold normAmp pairAmp
    rw [← RCLike.re_eq_complex_re,
      ← integral_re (amplitude_integrable hg hg), ← integral_re (amplitude_integrable hF hF)]
    apply Real.sqrt_le_sqrt
    apply integral_mono_ae (amplitude_integrable hg hg).re (amplitude_integrable hF hF).re
    filter_upwards [hBound] with k hk
    simp only [RCLike.re_eq_complex_re, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hk i) 2
  refine hMono.trans_eq ?_
  rw [← ampLp_norm hF, ampLp_smul _ hf, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hB, ampLp_norm hf]

/-- A supported comoving label yields an explicit polynomial displacement
bound at every integer energy order. The only dependence on the label
is through its unweighted norm and its two annular radii. -/
theorem rareReturn_closing_annular_displacement_power {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
      ∀ {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
        let W := (1+R)^m * (1+r^(-3/4 : ℝ))
        (S.fock h).energy.graphBound m (S.displacement g v)
          ((3 + C*(h*R*W*normAmp g) + h*R*(normAmp g)^2)^m * ‖z‖) := by
  obtain ⟨C, hC, hPoly⟩ := moving_displacement_power_polynomial S hh m
  refine ⟨C, hC, ?_⟩
  intro r R hr hR g hg hSupport v z hz W
  let ω (k : Space3) := h*‖k‖
  let W₁ := (1+R)^1 * (1+r^(-3/4 : ℝ))
  have hωm : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := mul_nonneg hh.le (norm_nonneg _)
  have hLabel (j : ℕ) (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
      labelWeight j k ≤ (1+R)^j * (1+r^(-3/4 : ℝ)) := by
    dsimp only [labelWeight]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) j)
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num)) 1)
      (by positivity) (by positivity)
  have hSome : ∀ᵐ k ∂volume, g k ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    hSupport.mono fun _ h hg' => by by_contra hz; exact hg' (h hz)
  have hg₁ : Amplitude (weightAmp (labelWeight 1) g) := (closing_weighted_amplitude hg
    (LabelBounds.measurable_labelWeight 1) (show 0 ≤ W₁ by dsimp [W₁]; positivity)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (by dsimp [labelWeight]; positivity)]
      exact hLabel 1 k (hk hnz))).1
  obtain ⟨hω, hNω⟩ := closing_weighted_amplitude hg hωm (mul_nonneg hh.le hR)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (hω₀ k)]
      exact mul_le_mul_of_nonneg_left (hk hnz).2 hh.le)
  have hWeighted (j : ℕ) (hj : j ≤ m) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤ h*R*W*normAmp g := by
    apply closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight j))
      (by dsimp [W]; positivity)
    filter_upwards [hSome] with k hk hnz
    change |ω k * labelWeight j k| ≤ h * R * W
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) _
      (by dsimp [labelWeight]; positivity) (by positivity)
    exact (hLabel j k (hk hnz)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hj) (by positivity))
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he : weightAmp ω (weightAmp (labelWeight 1) g) =
        weightAmp (fun k => ω k * labelWeight 1 k) g := by funext k i; simp [weightAmp, mul_assoc]
    rw [he]
    exact (closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight 1))
      (show 0 ≤ h*R*W₁ by dsimp [W₁]; positivity) (hSome.mono fun k hk hnz => by
        change |ω k * labelWeight 1 k| ≤ h * R * W₁
        rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) (hLabel 1 k (hk hnz))
          (by dsimp [labelWeight]; positivity) (by positivity))).1
  have hB : 0 ≤ h*R*W*normAmp g := by dsimp [W, normAmp]; positivity
  have hStone (j : ℕ) (hj : j < m) :
      let f := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)
      Amplitude f ∧ normAmp f ≤ h*R*W*normAmp g := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨hf, hfN⟩ := hWeighted (j+1) (Nat.succ_le_of_lt hj)
    have hIf := amplitude_smul Complex.I hf
    refine ⟨hIf, ?_⟩
    rw [← ampLp_norm hIf, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf]
    exact hfN
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ h*R*(normAmp g)^2 := by
    calc
      _ ≤ ‖pairAmp g (weightAmp ω g)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp g * normAmp (weightAmp ω g) := pair_bound hg hω
      _ ≤ normAmp g * (h*R*normAmp g) := mul_le_mul_of_nonneg_left hNω (by dsimp [normAmp]; positivity)
      _ = _ := by ring
  obtain ⟨y, hy, hN⟩ := hPoly hg hg₁ hω hω₁ _ hB hStone hz
  refine ⟨y, hy, hN.trans ?_⟩
  gcongr

variable {c : Constants} {x : Realized c}

/-- Restore the original laboratory displacement with strength `b²` and
apply the installed identification. The incoming graph is in comoving
coordinates at the finite order selected by assignment. The laboratory
to comoving loss is explicit. -/
theorem rareReturn_closing_registered_displacement {f : Factors x} (hAssigned : Assigned x f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    ∃ (m : ℕ) (K C : ℝ), 0 < K ∧ 0 < C ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ (b : ℝ) {r R : ℝ}, 0 < r → 0 ≤ R →
        ∀ {X : Amp}, Amplitude X →
        let g := (L*b^2) • (L⁻¹ • dilate L⁻¹ X)
        let W := (1+R)^m * (1+r^(-3/4 : ℝ))
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
        ∀ {v z : x.H.E}, Graph (x.F.energy.power m) ((x.F.scaling L).symm v) z →
          x.F.energy.graphBound p ((x.F.scaling L).symm (x.energyMap
            (x.J (S.displacement (((b^2 : ℝ) : ℂ) • X) v))))
            ((max 1 L)^p * (K * ((3 + C*(c.hbar*R*W*normAmp g) +
              c.hbar*R*(normAmp g)^2)^m * ‖z‖))) := by
  obtain ⟨m, K, hK, hMap⟩ := rareReturn_closing_registered_scaled_map hAssigned S hF hp
  obtain ⟨C, hC, hDispl⟩ := rareReturn_closing_annular_displacement_power S c.quantum m
  refine ⟨m, K, C, hK, hC, ?_⟩
  intro L hL b r R hr hR X hX g W hBand v z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid (line_valid (dilate_valid (inv_pos.mpr hL₀) hX) _) _
  let D := (S.scaling L).symm
  let v' := S.displacement (((b^2 : ℝ) : ℂ) • X) v
  let P := (3 + C*(c.hbar*R*W*normAmp g) + c.hbar*R*(normAmp g)^2)^m
  rw [hF] at hz
  have hMove : D v' = S.displacement g (D v) := rareReturn_closing_displacement_scale S hL₀ b hX v
  obtain ⟨u, hu, huN⟩ := hDispl hr hR hg hBand hz
  change Graph ((S.fock c.hbar).energy.power m) (S.displacement g (D v)) u at hu
  rw [← hMove] at hu
  have hu' : Graph (x.F.energy.power m) ((x.F.scaling L).symm v') u := by
    rw [hF]
    exact hu
  obtain ⟨y, hy, hyN⟩ := hMap hL hu'
  refine ⟨y, hy, hyN.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show ‖u‖ ≤ P * ‖z‖ from huN) hK.le) (by positivity)

/-- On the closing label itself the strength in the polynomial bound is
exactly `L*b²`. Both radii and the upper bound on the size of the
normalized label come from the two transported quadratic drift labels. -/
theorem rareReturn_closing_registered_drift {f : Factors x} (hAssigned : Assigned x f)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p δ M : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (K C C₀ : ℝ), 0 < K ∧ 0 < C ∧ 0 < C₀ ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ (_B : WhiteBasis) (g q : Amp) (t τ b N : ℝ), 0 ≤ N →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
        ‖shift g‖ ≤ L*N → ‖shift q‖ ≤ L*N →
        let H := rareReturn_annularLog δ L
        let r := δ/(2*H)
        let R := 2*(1+M)*H
        let W := (1+R)^m * (1+r^(-3/4 : ℝ))
        let F := L*b^2 * (C₀ * H^4 * |τ| * N^2)
        let X := configuration ((A.form (shift q)).drift (-τ)) +
          freeFlight t (configuration ((A.form (shift g)).drift τ))
        ∀ {v z : x.H.E}, Graph (x.F.energy.power m) ((x.F.scaling L).symm v) z →
          x.F.energy.graphBound p ((x.F.scaling L).symm (x.energyMap
            (x.J (S.displacement (((b^2 : ℝ) : ℂ) • X) v))))
            ((max 1 L)^p * (K * ((3 + C*(c.hbar*R*W*F) + c.hbar*R*F^2)^m * ‖z‖))) := by
  obtain ⟨m, K, C, hK, hC, hCarry⟩ := rareReturn_closing_registered_displacement hAssigned S hF hp
  obtain ⟨C₀, hC₀, hDrift⟩ := rareReturn_closing_normalized_drift A hδ hM
  refine ⟨m, K, C, C₀, hK, hC, hC₀, ?_⟩
  intro L hL B g q t τ b N hN hg hq hNg hNq H r R W F X v z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hX, hf, hBand, hSize⟩ := hDrift hL₀ B g q t τ N hN hg hq hNg hNq
  let f₀ := L⁻¹ • dilate L⁻¹ X
  let s := L*b^2
  have hs : 0 ≤ s := mul_nonneg hL₀.le (sq_nonneg b)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hF₀ : 0 ≤ F := by dsimp [F]; positivity
  have hB : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → (s • f₀) k = 0 := by
    filter_upwards [hBand] with k hk hk'
    have hz' : f₀ k = 0 := hk hk'
    simp [hz']
  have hG : normAmp (s • f₀) ≤ F := by
    change Amplitude f₀ at hf
    change normAmp f₀ ≤ C₀ * H^4 * |τ| * N^2 at hSize
    have hg₀ := line_valid hf s
    change Amplitude (((s : ℝ) : ℂ) • f₀) at hg₀
    change normAmp (((s : ℝ) : ℂ) • f₀) ≤ F
    rw [← ampLp_norm hg₀, ampLp_smul _ hf, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hs, ampLp_norm hf]
    exact mul_le_mul_of_nonneg_left hSize hs
  obtain ⟨u, hu, huN⟩ := hCarry hL b hr hR hX hB hz
  refine ⟨u, hu, huN.trans ?_⟩
  gcongr
  all_goals try dsimp [normAmp]
  all_goals positivity [c.quantum]

end QG.Scalar.Fields
