import QG.Scalar.Measurements.Area.Modular.AreaWickColumnBare
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointDisplacement

/-! The uniform half-graph rate on labels with a regular graph domain. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private areaWick_plainWeight_le_labelWeight from QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointDisplacement

private theorem areaWick_jointDisplacement_firstGraph {H : Hilbert} (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hW : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) g))
    {v y : H.E} (hy : Graph ((S.jointEnergy 1 1).power 1) v y) :
    ∃ z, Graph ((S.jointEnergy 1 1).power 1) (S.displacement g v) z := by
  let ω := areaWickJointLeg
  let a := Complex.I • weightAmp ω g
  have hω : Amplitude (weightAmp ω g) := by
    have he : ω = fun k => ‖k‖ + 1 := by
      funext k
      simp [ω, areaWickJointLeg]
    rw [he]
    simpa only [pow_one] using (areaWick_plainWeight_le_labelWeight hg 1 (hW 1)).1
  have hω₁ : weightAmp ω (weightAmp (labelWeight 1) g) = weightAmp (labelWeight 2) g := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, labelWeight, ω, areaWickJointLeg, one_mul,
      pow_one, add_comm ‖k‖ 1, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hWa : Amplitude (weightAmp (labelWeight 1) a) := by
    have he : weightAmp (labelWeight 1) a =
        Complex.I • weightAmp ω (weightAmp (labelWeight 1) g) := by
      funext k i
      simp only [a, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, hω₁]
    exact amplitude_smul _ (hW 2)
  obtain ⟨_, _, hPrice⟩ := rareReturn_reached_displacement_joint_power S zero_lt_one 1
  obtain ⟨z, hz, _⟩ := hPrice hg (hW 1) hω (hω₁.symm ▸ hW 2)
    (normAmp (weightAmp (labelWeight 1) a)) (Real.sqrt_nonneg _)
    (fun j hj => by
      have he : j = 0 := by omega
      subst j
      exact ⟨hWa, le_rfl⟩)
    (by simpa only [Nat.cast_one] using hy)
  exact ⟨z, by simpa only [Nat.cast_one] using hz⟩

private theorem areaWick_halfLabel_budget {f : Amp} (hf : Amplitude f)
    (hX : X 2 f) {M : ℝ} (hN : normAmp (xWeight 2 f) ≤ M) :
    let g := (1/2 : ℂ) • f
    normAmp f ≤ M ∧ normAmp g ≤ M ∧
      Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g) ∧
      normAmp (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g) ≤ M := by
  intro g
  have hF : normAmp f ≤ M := by
    have h := (QG.Scalar.Geometry.lower_X (by decide : (0 : ℕ) ≤ 2) hX).2
    have h0 : xWeight 0 f = f := by funext k; simp [xWeight, weightedAmp]
    rw [xNorm, h0] at h
    exact h.trans hN
  have hNorm : normAmp g ≤ M := by
    change normAmp ((1/2 : ℂ) • f) ≤ M
    rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul, ampLp_norm hf]
    have he : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
    rw [he]
    have hn : 0 ≤ normAmp f := Real.sqrt_nonneg _
    linarith only [hn, hF]
  let w (k : Space3) := Real.sqrt (areaWickJointLeg k) / 2
  have hw : Measurable w := by unfold w areaWickJointLeg; fun_prop
  have hDom (k : Space3) : |w k| ≤ 1 * bracket k^2 := by
    rw [abs_of_nonneg (by dsimp [w]; positivity), one_mul]
    have hb : bracket k ^ 2 = 1 + ‖k‖^2 := Real.sq_sqrt (by positivity)
    have ht : areaWickJointLeg k ≤ (2 * (1 + ‖k‖^2))^2 := by
      simp only [areaWickJointLeg, one_mul]
      nlinarith [sq_nonneg (‖k‖ - 1), sq_nonneg (‖k‖^2)]
    have hp := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity)] at hp
    rw [hb]
    dsimp only [w]
    linarith
  have hEq : weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g = weightedAmp f w := by
    funext k i
    simp only [g, w, weightAmp, weightedAmp, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  obtain ⟨hGW, hGWn⟩ := QG.Scalar.Geometry.weighted_amplitude_of_X hX hw hDom
  have hGW₂ : normAmp (weightedAmp f w) ≤ normAmp (xWeight 2 f) := by
    simpa only [one_mul, xNorm] using hGWn
  exact ⟨hF, hNorm, hEq.symm ▸ hGW, hEq.symm ▸ hGW₂.trans hN⟩

/-- Uniform estimate on all regular labels with only the ordinary
order-two momentum norm in the quantitative constant. -/
theorem areaWick_comoving_column_regular_rate {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      X 2 f → normAmp (xWeight 2 f) ≤ M →
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f)) →
      (S.jointEnergy 1 1).graphBound (1/2) (areaComovingWeylDefect A S B L f)
        (C * (Real.sqrt ((1 + Real.log L)^5) / L)) := by
  let E := S.jointEnergy 1 1
  have hS := S.jointScale zero_lt_one zero_le_one
  obtain ⟨C₀, hC₀, hBare⟩ := areaWick_comoving_column_bare_bound A S B M hM
  obtain ⟨C₁, hC₁, hContr⟩ := areaWick_actual_contraction_rows A
  obtain ⟨_, _, hCtrl⟩ := areaWick_quadratic_graphControl A S B zero_lt_one hS
  obtain ⟨b, hModes⟩ := areaWick_exists_joint_modes
  let t := -1 / c.hbar
  let R := (2 + 12 * M^2) * C₀^2 + t^2 * ((1 + 2*M)^2 * (C₁ * (2*M)^2))
  refine ⟨1 + Real.sqrt R, by positivity, ?_⟩
  intro L hL f hf hX hM₂ hW
  have hL₀ := zero_lt_one.trans_le hL
  let Δ := Real.sqrt ((1 + Real.log L)^5) / L
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hΔ₂ : Δ^2 = (1 + Real.log L)^5 / L^2 := by
    dsimp only [Δ]
    rw [div_pow, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  let g := (1/2 : ℂ) • f
  let d := shift (dilate L f)
  let P := (A.form d).quadraticPart.pullback (dilationFrame hL₀)
  let r := (A.form d).r / 4
  let v := S.displacement g S.vac
  let w := wave t r • P.action S B t v - v
  let gW := weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g
  let K := C₁ * Δ^2 * (2*M)^2
  obtain ⟨hfN, hgN, hgW, hgWN⟩ := areaWick_halfLabel_budget hf hX hM₂
  have hg : Amplitude g := amplitude_smul _ hf
  have hgW₁ (k : ℕ) : Amplitude (weightAmp (labelWeight k) g) := by
    have he : weightAmp (labelWeight k) g = (1/2 : ℂ) • weightAmp (labelWeight k) f := by
      funext p i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact amplitude_smul _ (hW k)
  obtain ⟨z, hz⟩ := areaWick_jointDisplacement_firstGraph S hg hgW₁
    (areaWick_jointVacuum S 1 1 1)
  have hProp := (hCtrl hL hf hW).action_bound hS.nonnegative 1 t (v := v) (y := z)
    (by simpa only [Nat.cast_one] using hz)
  obtain ⟨q, hq, _⟩ := hProp
  have hq' : Graph (E.power 1) (P.action S B t v) q := by
    simpa only [Nat.cast_one] using hq
  have hw : Graph (E.power 1) w (wave t r • q - z) := graphMem.mpr
    ((E.power 1).graph.sub_mem ((E.power 1).graph.smul_mem _ (graphMem.mp hq')) (graphMem.mp hz))
  have hSplit : areaComovingWeylDefect A S B L f = S.displacement g w :=
    areaWick_comoving_half_shift A S B hL₀ hf
  have hw' : ∃ y', Graph (E.power 1) (areaComovingWeylDefect A S B L f) y' := by
    rw [hSplit]
    exact areaWick_jointDisplacement_firstGraph S hg hgW₁ hw
  obtain ⟨hu, huN⟩ := areaWick_comoving_shift_weight hL₀ hf 2 hX
  obtain ⟨hSum, hK⟩ := hContr hL d b (fun i => (hModes i).1) hu
  have hK' : (∑' i : ℕ,
      normAmp (configuration ((P.translated (shift (Complex.I • areaWickJointMode b i))).drift 1))^2)
      ≤ K := by
    dsimp only [K]
    rw [hΔ₂]
    refine hK.trans (mul_le_mul_of_nonneg_left ?_ (by positivity [Real.log_nonneg hL]))
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact huN.trans (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨y, hy, hyN⟩ := areaWick_comoving_column_of_rows A S B b hModes hL₀ hf
    (ε := C₀ * Δ) (K := K) hgW ⟨_,hw⟩ hw' (hBare hL hf hX hM₂ hfN) hSum hK'
  refine ⟨y, hy, hyN.trans ?_⟩
  have hCompare :
      (2 + 12 * normAmp gW^2) * (C₀ * Δ)^2 +
        t^2 * ((1 + 2 * normAmp g)^2 * K) ≤ R * Δ^2 := by
    calc
      _ ≤ (2 + 12*M^2) * (C₀*Δ)^2 + t^2 * ((1 + 2*M)^2 * K) := by
        have hgW₀ : 0 ≤ normAmp gW := Real.sqrt_nonneg _
        have hg₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
        gcongr
      _ = _ := by dsimp only [R, K]; ring
  refine (Real.sqrt_le_sqrt hCompare).trans ?_
  rw [Real.sqrt_mul (by dsimp [R]; positivity), Real.sqrt_sq hΔ]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hΔ

end QG.Scalar.Laboratory
