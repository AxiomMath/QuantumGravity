import QG.Scalar.Measurements.Area.Modular.AreaWickJointDisplacementRows
import QG.Scalar.Measurements.Area.Modular.AreaWickJointContraction
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingHalfGraph
import QG.Scalar.Measurements.Area.Modular.AreaWickHalfShift
import QG.Scalar.Measurements.Area.Modular.AreaWickScalarPrice
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! The first-order row estimate for the literal comoving Weyl vacuum difference. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private areaWick_thirdMoment_le from QG.Scalar.Measurements.Area.Modular.AreaWickScalarPrice
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

private theorem areaWick_transverse_drift (P : WickForm) (hP : P.L = 0)
    {f : Amp} (hf : Amplitude f) {u : realFrameSpace} (hu : configuration u =ᵐ[volume] f) :
    (P.translated (shift (Complex.I • f))).drift 1 = (-4 : ℝ) • riesz (P.B u) := by
  have huv : Complex.I • configuration u =ᵐ[volume] Complex.I • f :=
    hu.mono fun k hk => by simp only [Pi.smul_apply, hk]
  have hs : shift (Complex.I • configuration u) = (2 : ℝ) • u := by
    apply ext_inner_left ℝ
    intro v
    rw [shift_inner v (amplitude_smul _ (config_valid u)), pair_smul_right, config_pair,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact (real_inner_smul_right v u (2 : ℝ)).symm
  rw [← shift_congr (amplitude_smul _ (config_valid u)) (amplitude_smul _ hf) huv, hs]
  simp only [WickForm.drift, WickForm.translated, hP, zero_add, map_smul]
  change (-1 : ℝ) • riesz ((2 : ℝ) • ((2 : ℝ) •
    (P.B u : realFrameSpace →L[ℝ] ℝ))) = _
  have he := riesz_smul (P.B u : realFrameSpace →L[ℝ] ℝ) 2
  have hTwo := riesz_smul ((2 : ℝ) • (P.B u : realFrameSpace →L[ℝ] ℝ)) 2
  have hScale (z : realFrameSpace) :
      (-1 : ℝ) • ((2 : ℝ) • ((2 : ℝ) • z)) = (-4 : ℝ) • z := by
    simp only [smul_smul]
    norm_num
    exact (neg_smul (4 : ℝ) z).symm
  exact (congrArg ((-1 : ℝ) • ·) (hTwo.trans (congrArg ((2 : ℝ) • ·) he))).trans (hScale _)

/-- The actual transverse linear labels are square summable with the
one-outgoing-leg physical kernel rate. The incident cost is the ordinary
comoving momentum weight, without an infrared factor. -/
theorem areaWick_actual_contraction_rows {c : Constants} (A : Shear c) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace) (b : WhiteBasis),
      (∀ i, Amplitude (areaWickJointMode b i)) →
      let f := dilate L⁻¹ (frameRep d)
      X 2 f →
      let Q := (A.form d).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))
      let D (i : ℕ) := normAmp (configuration
        ((Q.translated (shift (Complex.I • areaWickJointMode b i))).drift 1))^2
      Summable D ∧ (∑' i, D i) ≤
        C * ((1 + Real.log L)^5 / L^2) * normAmp (xWeight 2 f)^2 := by
  obtain ⟨K, hK, hKernel⟩ := areaWick_actual_outgoing_halfEnergy A
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨16 * 9 * n^2 * K * 4, by positivity, ?_⟩
  intro L hL d b hf
  dsimp only
  intro h₂
  let f := dilate L⁻¹ (frameRep d)
  let Q := (A.form d).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))
  have hQ : Q.L = 0 := by simp [Q, WickForm.pullback, WickForm.quadraticPart]
  obtain ⟨F, hB, hF⟩ := hKernel hL d h₂
  obtain ⟨u, hu, hS, hHS⟩ := areaWick_weighted_contraction_rows b hf Q hB
    (fun a => (hF a false).1)
  let D (i : ℕ) := normAmp (configuration
    ((Q.translated (shift (Complex.I • areaWickJointMode b i))).drift 1))^2
  change Summable D ∧ (∑' i, D i) ≤ _
  have he : D = fun i => 16 * ‖riesz (Q.B (u i))‖^2 := by
    funext i
    dsimp only [D]
    rw [areaWick_transverse_drift Q hQ (hf i) (hu i), normAmp_configuration,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  rw [he]
  refine ⟨hS.mul_left 16, ?_⟩
  rw [tsum_mul_left]
  have hL₀ := zero_lt_one.trans_le hL
  have hFvalid := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  let Δ := K * (1 + Real.log L)^5 / L^2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity [Real.log_nonneg hL]
  let m := normAmp (xWeight 2 f)
  have hOut (a : Spins 3) :
      (∫ q : Space3 × Space3, ‖Real.sqrt (1 + ‖q.1‖) • F a q‖^2) ≤ Δ * (2 * m)^2 :=
    (hF a false).2.trans
      (mul_le_mul_of_nonneg_left (areaWick_thirdMoment_le hFvalid h₂ (a 0)) hΔ)
  calc
    _ ≤ 16 * (9 * n * ∑ a : Spins 3, ∫ q : Space3 × Space3,
        ‖Real.sqrt (1 + ‖q.1‖) • F a q‖^2) :=
      mul_le_mul_of_nonneg_left hHS (by norm_num)
    _ ≤ 16 * (9 * n * ∑ _ : Spins 3, Δ * (2 * m)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun a _ => hOut a) (by positivity)) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [Δ, m]
      ring

/-- On the regular domain, the literal column is controlled by the bare
column and the summed transverse linear labels. The first graph outputs
certify membership and do not enter the constant. -/
theorem areaWick_comoving_column_of_rows {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B b : WhiteBasis)
    (hModes : ∀ i, Amplitude (areaWickJointMode b i) ∧
      Amplitude (weightAmp (labelWeight 1) (areaWickJointMode b i)))
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) {ε K : ℝ} :
    let E := S.jointEnergy 1 1
    let d := shift (dilate L f)
    let Q := (A.form d).quadraticPart.pullback (dilationFrame hL)
    let g := (1/2 : ℂ) • f
    let gW := weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g
    let t := -1 / c.hbar
    let r := (A.form d).r / 4
    let v := S.displacement g S.vac
    let w := wave t r • Q.action S B t v - v
    let p (i : ℕ) := configuration ((Q.translated (shift (Complex.I • areaWickJointMode b i))).drift 1)
    Amplitude gW →
    (∃ y, Graph (E.power 1) w y) →
    (∃ y, Graph (E.power 1) (areaComovingWeylDefect A S B L f) y) →
    ‖areaComovingWeylDefect A S B L f‖ ≤ ε →
    Summable (fun i => normAmp (p i)^2) →
    (∑' i, normAmp (p i)^2) ≤ K →
    E.graphBound (1/2) (areaComovingWeylDefect A S B L f)
      (Real.sqrt ((2 + 12 * normAmp gW^2) * ε^2 +
        t^2 * ((1 + 2 * normAmp g)^2 * K))) := by
  intro E d Q g gW t r v w p hgW ⟨y, hy⟩ ⟨y', hy'⟩ hε hSumm hK
  have hg : Amplitude g := amplitude_smul _ hf
  have hSplit : areaComovingWeylDefect A S B L f = S.displacement g w :=
    areaWick_comoving_half_shift A S B hL hf
  rw [hSplit, LinearIsometryEquiv.norm_map] at hε
  rw [hSplit] at hy' ⊢
  have hE : E.nonnegative := (S.jointScale zero_lt_one zero_le_one).nonnegative
  have hQ₁ : Q.L = 0 := by simp [Q, WickForm.pullback, WickForm.quadraticPart]
  have hQ₂ : Q.r = 0 := rfl
  let f₁ := areaWickJointMode b
  choose X hX using fun i => ordinaryStone_exists S (hModes i).1
  choose Y hY using fun i => ordinaryStone_exists S (amplitude_smul Complex.I (hModes i).1)
  choose Z hZ using fun i => ordinaryStone_exists S (config_valid
    ((Q.translated (shift (Complex.I • f₁ i))).drift 1))
  obtain ⟨G, hG, hGS⟩ := areaWick_joint_label_rows b hgW
  let D (i : ℕ) := (1 + 2 * normAmp g)^2 * normAmp (p i)^2
  have hIn (i : ℕ) : ∃ a b d, Graph (X i).operator v a ∧ Graph (Y i).operator v b ∧
      Graph (Z i).operator v d ∧ ‖d‖^2 ≤ D i := by
    obtain ⟨a, ha, _⟩ := areaWick_displaced_linear_graph_norm S (hModes i).1 hg (hX i)
    obtain ⟨b, hb, _⟩ := areaWick_displaced_linear_graph_norm S
      (amplitude_smul _ (hModes i).1) hg (hY i)
    obtain ⟨q, hq, hqN⟩ := areaWick_displaced_linear_graph_norm S (config_valid _) hg (hZ i)
    refine ⟨a, b, q, ha, hb, hq, ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) hqN 2).trans_eq (mul_pow ..)
  have hD : Summable D := hSumm.mul_left _
  have hD' : (∑' i, D i) ≤ (1 + 2 * normAmp g)^2 * K := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
  obtain ⟨z, hz, hzN⟩ :=
    areaWick_phase_difference_halfGraph_of_rows S B Q hQ₁ hQ₂ t r hg f₁
      (fun i => (hModes i).1) (fun i => areaWick_jointMode_shift_zero b i (hModes i).1)
      X Y Z hX hY hZ hE (y := y) hy hε hGS hIn hD
      (areaWick_joint_annihilation_rows_of_graph S b X Y hModes hX hY hy)
  obtain ⟨q, hq, hqN⟩ :=
    areaWick_displacement_jointHalfGraph_of_rows S b X Y hModes hX hY hg hgW hy hy' hz
  refine ⟨q, hq, hqN.trans (Real.sqrt_le_sqrt ?_)⟩
  have hG₀ : 0 ≤ G := hGS.tsum_eq ▸ tsum_nonneg fun _ => sq_nonneg _
  have hs : 0 ≤ (1 + 2 * G) * ε^2 + t^2 / 2 * ∑' i, D i := by
    have hDS : 0 ≤ ∑' i, D i := tsum_nonneg fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    positivity
  have hzN₂ := pow_le_pow_left₀ (norm_nonneg _) hzN 2
  rw [Real.sq_sqrt hs] at hzN₂
  have hε₂ := pow_le_pow_left₀ (norm_nonneg _) hε 2
  have hG₂ := mul_le_mul_of_nonneg_right hG (sq_nonneg ε)
  have hD₂ := mul_le_mul_of_nonneg_left hD' (sq_nonneg t)
  have hW := mul_le_mul_of_nonneg_left hε₂ (sq_nonneg (normAmp gW))
  linarith

end QG.Scalar.Laboratory
