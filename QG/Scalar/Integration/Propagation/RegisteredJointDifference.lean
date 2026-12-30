import QG.Scalar.Integration.Calibration.QuadraticEnergyDifference
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! The signed third difference of the physical quadratic conjugation on the joint graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private wickSlope wickShiftLabel wickSlope_add wickSlope_smul wickShiftLabel_valid
  wickShiftLabel_action wickShiftLabel_weighted wickSlope_weighted
  from QG.Scalar.Integration.Calibration.QuadraticWickLabelArithmetic
open private shiftedConjugate shiftedConjugate_eq thirdEnergyDifference thirdEnergyDifference_symm
  from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration
open private pairRight_congr_ae wickStone_vacuum_transport
  from QG.Scalar.Integration.Calibration.QuadraticEnergyDifference
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private reached_joint_displaced_power_one
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem jointWeight_smul (h : ℝ) (a : ℂ) (f : Amp) :
    weightAmp (fun k => h * ‖k‖ + 1) (a • f) = a • weightAmp (fun k => h * ‖k‖ + 1) f := by
  funext k
  exact smul_comm ((h * ‖k‖ + 1 : ℝ) : ℂ) a (f k)

private theorem wickJoint_coherentPolynomial (E : Shear c) (u : realFrameSpace)
    {h : ℝ} (hh : 0 < h) {g a : Amp} (hg : Amplitude g)
    (hg₂ : Amplitude (weightAmp (labelWeight 2) g))
    (ha : Amplitude a) :
    let P := E.form u
    let W := weightAmp (fun k => h * ‖k‖ + 1)
    ∃ p₀ p₁ p₂ : ℂ, ∀ t : ℝ,
      let gₜ := wickShiftLabel P g t;
      -Complex.I * pairAmp a (wickShiftLabel P (Complex.I • W gₜ) (-t)) +
        (pairAmp gₜ (W gₜ)).re = p₀ + (t : ℂ) * p₁ + (t : ℂ)^2 * p₂ := by
  intro P W
  let d := configuration (wickSlope P g)
  let l (f : Amp) := Complex.I • W f
  have hd : Amplitude d := config_valid _
  have hwg : Amplitude (W g) := (jointWeights hh hg hg₂).2.1
  have hwd : Amplitude (W d) := (jointWeights hh hd (wickSlope_weighted E u g 2)).2.1
  have hlg : Amplitude (l g) := amplitude_smul _ hwg
  have hld : Amplitude (l d) := amplitude_smul _ hwd
  let b₀ := configuration (wickSlope P (l g))
  let b₁ := configuration (wickSlope P (l d))
  refine ⟨-Complex.I * pairAmp a (l g) + (pairAmp g (W g)).re,
    -Complex.I * (pairAmp a (l d) - pairAmp a b₀) + (pairAmp g (W d) + pairAmp d (W g)).re,
    Complex.I * pairAmp a b₁ + (pairAmp d (W d)).re, ?_⟩
  intro t
  have hW : W (wickShiftLabel P g t) = W g + (t : ℂ) • W d := by
    change W (g + (t : ℂ) • d) = _
    dsimp only [W]
    rw [weighted_amp_add, jointWeight_smul]
  have hL : l (wickShiftLabel P g t) = l g + (t : ℂ) • l d := by
    change Complex.I • W (wickShiftLabel P g t) = _
    rw [hW, smul_add, smul_comm Complex.I (t : ℂ)]
  have hSlope : wickSlope P (l (wickShiftLabel P g t)) = wickSlope P (l g) + t • wickSlope P (l d) := by
    rw [hL, wickSlope_add P hlg (amplitude_smul _ hld), wickSlope_smul P hld t]
  have hB : configuration (wickSlope P (l (wickShiftLabel P g t))) =ᵐ[volume]
      b₀ + (t : ℂ) • b₁ := by
    rw [hSlope]
    exact (config_add _ _).trans ((EventuallyEq.refl _ b₀).add (config_smul t _))
  have hLabel : wickShiftLabel P (l (wickShiftLabel P g t)) (-t) =ᵐ[volume]
      l g + (t : ℂ) • l d + (-t : ℂ) • (b₀ + (t : ℂ) • b₁) := by
    change l (wickShiftLabel P g t) +
      ((-t : ℝ) : ℂ) • configuration (wickSlope P (l (wickShiftLabel P g t))) =ᵐ[volume] _
    rw [hL, Complex.ofReal_neg] at ⊢
    rw [hL] at hB
    exact (EventuallyEq.refl _ _).add ((EventuallyEq.refl _ (fun _ : Space3 => (-t : ℂ))).smul hB)
  have hCenter : (pairAmp (wickShiftLabel P g t) (W (wickShiftLabel P g t))).re =
      (pairAmp g (W g)).re + t * (pairAmp g (W d) + pairAmp d (W g)).re +
        t ^ 2 * (pairAmp d (W d)).re := by
    rw [hW]
    change (pairAmp (g + (t : ℂ) • d) (W g + (t : ℂ) • W d)).re = _
    rw [pair_add_left hg (amplitude_smul _ hd) (amplitude_add hwg (amplitude_smul _ hwd)),
      pair_add_right hwg (amplitude_smul _ hwd) hg,
      pair_add_right hwg (amplitude_smul _ hwd) (amplitude_smul _ hd)]
    simp only [pair_smul_right, pair_smul_left, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hLinear : pairAmp a (wickShiftLabel P (Complex.I • W (wickShiftLabel P g t)) (-t)) =
      pairAmp a (l g) + (t : ℂ) * pairAmp a (l d) +
        (-t : ℂ) * (pairAmp a b₀ + (t : ℂ) * pairAmp a b₁) := by
    have hb₀ : Amplitude b₀ := config_valid _
    have hb₁ : Amplitude b₁ := config_valid _
    rw [pairRight_congr_ae a hLabel, pair_add_right (amplitude_add hlg (amplitude_smul _ hld))
      (amplitude_smul _ (amplitude_add hb₀ (amplitude_smul _ hb₁))) ha,
      pair_add_right hlg (amplitude_smul _ hld) ha, pair_smul_right (t : ℂ) a (l d),
      pair_smul_right (-t : ℂ) a (b₀ + (t : ℂ) • b₁),
      pair_add_right hb₀ (amplitude_smul _ hb₁) ha, pair_smul_right (t : ℂ) a b₁]
  dsimp only
  rw [hLinear, hCenter]
  push_cast
  ring

private theorem wickJoint_coherentDifference (S : Sectors H) (B : WhiteBasis) (E : Shear c)
    (u : realFrameSpace) {h : ℝ} (hh : 0 < h)
    (hDom : ∀ t v, v ∈ ((S.jointEnergy h 1).power 1).domain →
      (E.form u).quadraticPart.action S B t v ∈ ((S.jointEnergy h 1).power 1).domain)
    {g : Amp} (hg : Amplitude g)
    (hg₂ : Amplitude (weightAmp (labelWeight 2) g)) (t : ℝ) :
    let A := S.jointEnergy h 1
    let P := E.form u
    let V := P.quadraticPart.action S B
    let W := weightAmp (fun k => h * ‖k‖ + 1)
    ∃ y, shiftedConjugate A V t (S.displacement g S.vac) =
      S.displacement g (shiftedConjugate A V t S.vac + y) ∧
      ∀ {a : Amp}, Amplitude a → ⟪S.expVec a, y⟫_ℂ =
        -Complex.I * pairAmp a (wickShiftLabel P
          (Complex.I • W (wickShiftLabel P g t)) (-t)) +
        (pairAmp (wickShiftLabel P g t) (W (wickShiftLabel P g t))).re *
          ⟪S.expVec a, S.vac⟫_ℂ := by
  intro A P V W
  let Q := P.quadraticPart
  let gₜ := wickShiftLabel P g t
  let l := Complex.I • W gₜ
  let C : ℂ := (pairAmp gₜ (W gₜ)).re
  have hgₜ := wickShiftLabel_valid P hg t
  obtain ⟨hgₜ₁, hgₜW, hgₜW₁⟩ := jointWeights hh hgₜ (wickShiftLabel_weighted E u 2 hg₂ t)
  have hl : Amplitude l := amplitude_smul _ hgₜW
  have hVac : Graph (A.power 1) S.vac S.vac := relativeEntry_vacuum_joint_graph S h 1
  obtain ⟨d, hd⟩ := graphExists.mp (hDom t S.vac hVac.choose)
  have hd' : Graph A.operator (V t S.vac) (d - V t S.vac) :=
    (powerOne A _ _).mp (by rwa [sub_add_cancel])
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hl) (ordinary_continuous S hl)
  obtain ⟨y, hy, hPair⟩ := wickStone_vacuum_transport S B P hl t hX
  have hShift' : Graph (A.power 1) (V t (S.displacement g S.vac))
      (S.displacement gₜ (d + V t y + C • V t S.vac)) := by
    rw [wickShiftLabel_action S B P hg]
    have hShift := reached_joint_displaced_power_one hh hgₜ hgₜ₁ hgₜW hgₜW₁ hX hd hd' hy
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hShift
    change Graph (A.power 1) (S.displacement gₜ (V t S.vac))
      (S.displacement gₜ (d - V t S.vac + V t y + C • V t S.vac + V t S.vac)) at hShift
    convert hShift using 2
    abel
  refine ⟨y + C • S.vac, ?_, fun ha => ?_⟩
  · rw [shiftedConjugate_eq A V hShift', shiftedConjugate_eq A V hd]
    have hConj (v : H.E) : V (-t) (S.displacement gₜ v) = S.displacement g (V (-t) v) := by
      have hh := wickShiftLabel_action S B P hg t (V (-t) v)
      change V t (S.displacement g (V (-t) v)) = S.displacement gₜ (V t (V (-t) v)) at hh
      rw [Q.group S B, add_neg_cancel, Q.action_zero S B] at hh
      rw [← hh, Q.group S B, neg_add_cancel, Q.action_zero S B]
    have hCancel (v : H.E) : V (-t) (V t v) = v := by
      rw [Q.group S B, neg_add_cancel, Q.action_zero S B]
    simp only [hConj, map_add, map_smul, hCancel, add_assoc]
  · rw [inner_add_right, inner_smul_right, hPair ha]

/-- The third difference of the physical quadratic conjugation is scalar on the original
joint energy and occupation domain, provided the group preserves that domain. -/
theorem wickJoint_thirdScalar (S : Sectors H) (B : WhiteBasis) (E : Shear c)
    (u : realFrameSpace) {h : ℝ} (hh : 0 < h) (r s : ℝ) :
    let A := S.jointEnergy h 1
    let V := (E.form u).quadraticPart.action S B
    (∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain) →
    ∃ z : ℂ, ∀ v ∈ (A.power 1).domain, thirdEnergyDifference A V r s v = z • v := by
  intro A V hDom
  let Q := (E.form u).quadraticPart
  have hVac : Graph (A.power 1) S.vac S.vac := relativeEntry_vacuum_joint_graph S h 1
  apply ordinaryGraph_scalar S hh (D := (A.power 1).domain) (thirdEnergyDifference A V r s)
  · exact hVac.choose
  · intro z
    obtain ⟨_, _, hWeyl⟩ := jointWeyl_power S hh 1
    obtain ⟨_, hz, _⟩ := hWeyl (amplitude_valid hh z) (weighted_amplitude_valid 3 hh z)
      (by simpa only [Nat.cast_one] using hVac)
    change S.displacement (amplitude h z) S.vac ∈ ((S.jointEnergy h 1).power 1).domain
    simpa only [Nat.cast_one] using hz.choose
  · intro v hv w hw
    exact thirdEnergyDifference_symm A V (Q.group S B) (Q.action_zero S B) hDom hv hw r s
  · intro z
    let g := amplitude h z
    let U := S.displacement g
    have hg := amplitude_valid hh z
    have hg₂ := weighted_amplitude_valid 2 hh z
    have hDiff (t : ℝ) := wickJoint_coherentDifference S B E u hh hDom hg hg₂ t
    choose y hChange hPair using hDiff
    have hZero : y (r + 3*s) - (3 : ℝ) • y (r + 2*s) + (3 : ℝ) • y (r + s) - y r = 0 := by
      apply eqByTotal S.total
      rintro ⟨a, ha⟩
      obtain ⟨p₀, p₁, p₂, hPoly⟩ := wickJoint_coherentPolynomial E u hh hg hg₂ ha
      have hNorm : ⟪S.expVec a, S.vac⟫_ℂ = 1 := by
        change ⟪S.expVec a, S.expVec 0⟫_ℂ = _
        rw [S.coherent_pair ha zero_amplitude]
        simp [pairAmp]
      have hgPair (t : ℝ) : ⟪S.expVec a, y t⟫_ℂ =
          p₀ + (t : ℂ) * p₁ + (t : ℂ)^2 * p₂ := by
        rw [hPair t ha, hNorm, mul_one]
        exact hPoly t
      have hThree (v : H.E) : (3 : ℝ) • v = (3 : ℂ) • v := by
        norm_num [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [inner_sub_right, inner_add_right, hThree, inner_smul_right, inner_zero_right, hgPair,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    change thirdEnergyDifference A V r s (U S.vac) = U (thirdEnergyDifference A V r s S.vac)
    unfold thirdEnergyDifference
    have hChange' (t : ℝ) : shiftedConjugate A V t (U S.vac) =
        U (shiftedConjugate A V t S.vac + y t) := hChange t
    simp only [hChange', map_sub, map_add, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    have hCombine :
        (shiftedConjugate A V (r + 3*s) S.vac + y (r + 3*s) -
          (3 : ℝ) • (shiftedConjugate A V (r + 2*s) S.vac + y (r + 2*s)) +
          (3 : ℝ) • (shiftedConjugate A V (r + s) S.vac + y (r + s)) -
          (shiftedConjugate A V r S.vac + y r)) =
        (shiftedConjugate A V (r + 3*s) S.vac -
          (3 : ℝ) • shiftedConjugate A V (r + 2*s) S.vac +
          (3 : ℝ) • shiftedConjugate A V (r + s) S.vac - shiftedConjugate A V r S.vac) +
        (y (r + 3*s) - (3 : ℝ) • y (r + 2*s) + (3 : ℝ) • y (r + s) - y r) := by
      simp only [smul_add]
      abel
    rw [hZero, add_zero] at hCombine
    apply congrArg U at hCombine
    simpa only [map_add, map_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul] using hCombine

end QG.Scalar.Integration.RegisteredQuiet
