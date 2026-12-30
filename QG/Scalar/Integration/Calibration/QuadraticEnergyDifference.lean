import QG.Scalar.Integration.Calibration.QuadraticWickLabelArithmetic
import QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

/-! Coherent evaluation of third differences of the conjugated free energy. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private wickSlope wickShiftLabel wickSlope_add wickSlope_smul wickShiftLabel_valid
  wickShiftLabel_smul_ae wickShiftLabel_action wickShiftLabel_weighted wickSlope_weighted
  from QG.Scalar.Integration.Calibration.QuadraticWickLabelArithmetic
open private shiftedConjugate shiftedConjugate_eq thirdEnergyDifference thirdEnergyDifference_symm
  from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration
open private free_energy_weight_add free_energy_center_pair from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private center_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private ordinary_displacement_power from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation

variable {H : Hilbert} {c : Constants}

private theorem energyWeight_smul (h : ℝ) (a : ℂ) (f : Amp) :
    weightAmp (freeEnergyFrequency h) (a • f) = a • weightAmp (freeEnergyFrequency h) f := by
  funext k
  exact smul_comm (freeEnergyFrequency h k : ℂ) a (f k)

private theorem pairRight_congr_ae (a : Amp) {f g : Amp} (h : f =ᵐ[volume] g) :
    pairAmp a f = pairAmp a g := by
  apply integral_congr_ae
  filter_upwards [h] with k hk
  simp only [hk]

private theorem wickCoherentPolynomial (E : Shear c) (u : realFrameSpace)
    {g a : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (labelWeight 1) g))
    (ha : Amplitude a) :
    let P := E.form u
    ∃ p₀ p₁ p₂ : ℂ, ∀ t : ℝ,
      let gₜ := wickShiftLabel P g t;
      -Complex.I * pairAmp a (wickShiftLabel P (ordinaryFreeEnergyLinearLabel c.hbar gₜ) (-t)) +
        (ordinaryFreeEnergyCenter c.hbar gₜ : ℂ) = p₀ + (t : ℂ) * p₁ + (t : ℂ)^2 * p₂ := by
  intro P
  let d := configuration (wickSlope P g)
  let h := c.hbar
  let W := weightAmp (freeEnergyFrequency h)
  let l := ordinaryFreeEnergyLinearLabel h
  have hd : Amplitude d := config_valid _
  have hwg : Amplitude (W g) := (center_budget c.quantum.le hg (by decide) hg₁).1
  have hwd : Amplitude (W d) := (center_budget c.quantum.le hd (by decide)
    (wickSlope_weighted E u g 1)).1
  have hlg : Amplitude (l g) := amplitude_smul _ hwg
  have hld : Amplitude (l d) := amplitude_smul _ hwd
  let b₀ := configuration (wickSlope P (l g))
  let b₁ := configuration (wickSlope P (l d))
  refine ⟨-Complex.I * pairAmp a (l g) + pairAmp g (W g),
    -Complex.I * (pairAmp a (l d) - pairAmp a b₀) + pairAmp g (W d) + pairAmp d (W g),
    Complex.I * pairAmp a b₁ + pairAmp d (W d), ?_⟩
  intro t
  have hW : W (wickShiftLabel P g t) = W g + (t : ℂ) • W d := by
    exact (free_energy_weight_add h g _).trans (congrArg (W g + ·) (energyWeight_smul h _ d))
  have hL : l (wickShiftLabel P g t) = l g + (t : ℂ) • l d := by
    change Complex.I • W (wickShiftLabel P g t) = _
    rw [hW, smul_add, smul_comm Complex.I (t : ℂ)]
    rfl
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
  dsimp only
  rw [pairRight_congr_ae a hLabel]
  rw [pair_add_right (amplitude_add hlg (amplitude_smul _ hld))
    (amplitude_smul _ (amplitude_add (config_valid _) (amplitude_smul _ (config_valid _)))) ha,
    pair_add_right hlg (amplitude_smul _ hld) ha, pair_smul_right, pair_smul_right,
    pair_add_right (config_valid _) (amplitude_smul _ (config_valid _)) ha, pair_smul_right]
  rw [← free_energy_center_pair]
  change _ + pairAmp (wickShiftLabel P g t) (W (wickShiftLabel P g t)) = _
  rw [hW]
  change _ + pairAmp (g + (t : ℂ) • d) (W g + (t : ℂ) • W d) = _
  rw [pair_add_left hg (amplitude_smul _ hd) (amplitude_add hwg (amplitude_smul _ hwd)),
    pair_add_right hwg (amplitude_smul _ hwd) hg, pair_add_right hwg (amplitude_smul _ hwd)
      (amplitude_smul _ hd)]
  simp only [pair_smul_right, pair_smul_left, Complex.conj_ofReal]
  ring

private theorem wickStone_vacuum_transport (S : Sectors H) (B : WhiteBasis) (P : WickForm)
    {l : Amp} (hl : Amplitude l) (t : ℝ)
    {X : Spectrum H} (hX : Stone X (fun a => S.displacement (a • l))) :
    ∃ y, Graph X.operator (P.quadraticPart.action S B t S.vac)
      (P.quadraticPart.action S B t y) ∧
      ∀ {a : Amp}, Amplitude a → ⟪S.expVec a, y⟫_ℂ =
        -Complex.I * pairAmp a (wickShiftLabel P l (-t)) := by
  let Q := P.quadraticPart
  let V := Q.action S B
  let l' := wickShiftLabel P l (-t)
  have hl' : Amplitude l' := wickShiftLabel_valid P hl (-t)
  obtain ⟨Y, hY⟩ := stone_exists _ (ordinary_line S hl') (ordinary_continuous S hl')
  obtain ⟨y, hy, hPair⟩ := ordinary_vacuum_graph S hl' hY
  refine ⟨y, (hX.2 _ _).mp ?_, hPair⟩
  have hDerivative := ((unitaryOp (V t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hY.2 _ _).mpr hy)
  have hEq (s : ℝ) : V t (S.displacement (s • l') S.vac) =
      S.displacement (s • l) (V t S.vac) := by
    apply (V (-t)).injective
    rw [Q.group S B, neg_add_cancel, Q.action_zero S B]
    have h := wickShiftLabel_action S B P (amplitude_smul (s : ℂ) hl) (-t) (V t S.vac)
    change V (-t) (S.displacement (s • l) (V t S.vac)) =
      S.displacement (wickShiftLabel P (s • l) (-t)) (V (-t) (V t S.vac)) at h
    rw [h, Q.group S B, neg_add_cancel, Q.action_zero S B]
    exact congrArg (fun D : Unitary H H => D S.vac) (S.displacement_congr
      (amplitude_smul (s : ℂ) hl')
      (wickShiftLabel_valid P (amplitude_smul (s : ℂ) hl) (-t))
      (wickShiftLabel_smul_ae P hl s (-t)).symm)
  change HasDerivAt (fun s : ℝ => V t (S.displacement (s • l') S.vac))
    (V t (Complex.I • y)) 0 at hDerivative
  simpa only [hEq, map_smul] using hDerivative

private theorem wickCoherentDifference (S : Sectors H) (B : WhiteBasis) (E : Shear c)
    (u : realFrameSpace) {K : ℕ → ℝ}
    (hG : (E.form u).quadraticPart.GraphControl S B (S.fock c.hbar).energy K)
    {g : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (labelWeight 1) g))
    (hg₂ : Amplitude (weightAmp (labelWeight 2) g)) (t : ℝ) :
    let A := (S.fock c.hbar).energy
    let P := E.form u
    let V := P.quadraticPart.action S B
    ∃ y, shiftedConjugate A V t (S.displacement g S.vac) =
      S.displacement g (shiftedConjugate A V t S.vac + y) ∧
      ∀ {a : Amp}, Amplitude a → ⟪S.expVec a, y⟫_ℂ =
        -Complex.I * pairAmp a (wickShiftLabel P
          (ordinaryFreeEnergyLinearLabel c.hbar (wickShiftLabel P g t)) (-t)) +
        (ordinaryFreeEnergyCenter c.hbar (wickShiftLabel P g t) : ℂ) * ⟪S.expVec a, S.vac⟫_ℂ := by
  intro A P V
  let Q := P.quadraticPart
  let gₜ := wickShiftLabel P g t
  let l := ordinaryFreeEnergyLinearLabel c.hbar gₜ
  let C : ℂ := ordinaryFreeEnergyCenter c.hbar gₜ
  have hgₜ := wickShiftLabel_valid P hg t
  have hgₜW := (center_budget c.quantum.le hgₜ (by decide)
    (wickShiftLabel_weighted E u 1 hg₁ t)).1
  have hgₜ₂ := wickShiftLabel_weighted E u 2 hg₂ t
  have hl : Amplitude l := amplitude_smul _ hgₜW
  have hVac : Graph (A.power ((1 : ℕ) : ℝ)) S.vac S.vac := by
    have he : Graph A.operator S.vac 0 := vacuum_energy (S.fock c.hbar)
    simpa only [Nat.cast_one, zero_add] using (powerOne A S.vac 0).mpr he
  obtain ⟨d, hd, _⟩ := hG.action_bound (S.energyScale c.quantum).nonnegative 1 t hVac
  rw [Nat.cast_one] at hd
  have hd' : Graph A.operator (V t S.vac) (d - V t S.vac) :=
    (powerOne A _ _).mp (by rwa [sub_add_cancel])
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hl) (ordinary_continuous S hl)
  obtain ⟨y, hy, hPair⟩ := wickStone_vacuum_transport S B P hl t hX
  have hShift := ordinaryFreeEnergy_conjugation c.quantum S hgₜ hgₜW hgₜ₂ hX hd' hy
  have hShift' : Graph (A.power 1) (V t (S.displacement g S.vac))
      (S.displacement gₜ (d + V t y + C • V t S.vac)) := by
    rw [wickShiftLabel_action S B P hg]
    have h := (powerOne A _ _).mpr hShift
    rw [← map_add] at h
    convert h using 2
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

/-- The third difference of the first shifted energy conjugated by the actual
centered Wick action is scalar on the free-energy domain. -/
theorem wickEnergy_thirdScalar (S : Sectors H) (B : WhiteBasis) (E : Shear c)
    (u : realFrameSpace) {K : ℕ → ℝ}
    (hG : (E.form u).quadraticPart.GraphControl S B (S.fock c.hbar).energy K) (r s : ℝ) :
    let A := (S.fock c.hbar).energy
    let V := (E.form u).quadraticPart.action S B
    ∃ z : ℂ, ∀ v ∈ (A.power 1).domain, thirdEnergyDifference A V r s v = z • v := by
  intro A V
  let Q := (E.form u).quadraticPart
  have hVac : Graph (A.power ((1 : ℕ) : ℝ)) S.vac S.vac := by
    have he : Graph A.operator S.vac 0 := vacuum_energy (S.fock c.hbar)
    simpa only [Nat.cast_one, zero_add] using (powerOne A S.vac 0).mpr he
  have hDom (t : ℝ) (v : H.E) (hv : v ∈ (A.power 1).domain) : V t v ∈ (A.power 1).domain := by
    obtain ⟨w, hw⟩ := graphExists.mp hv
    obtain ⟨y, hy, _⟩ := hG.action_bound (S.energyScale c.quantum).nonnegative 1 t
      (by simpa only [Nat.cast_one] using hw)
    simpa only [Nat.cast_one] using hy.choose
  apply ordinaryGraph_scalar S c.quantum (D := (A.power 1).domain) (thirdEnergyDifference A V r s)
  · have he : Graph (A.power 1) S.vac S.vac := by simpa only [Nat.cast_one] using hVac
    exact he.choose
  · intro z
    have hd := ordinary_displacement_power c.quantum S (amplitude_valid c.quantum z) 1
      (by decide) (weighted_amplitude_valid 2 c.quantum z) 1 hVac
    rw [one_smul, Nat.cast_one] at hd
    exact hd
  · intro v hv w hw
    exact thirdEnergyDifference_symm A V (Q.group S B) (Q.action_zero S B) hDom hv hw r s
  · intro z
    let g := amplitude c.hbar z
    let U := S.displacement g
    have hg := amplitude_valid c.quantum z
    have hg₁ := weighted_amplitude_valid 1 c.quantum z
    have hg₂ := weighted_amplitude_valid 2 c.quantum z
    have hDiff (t : ℝ) := wickCoherentDifference S B E u hG hg hg₁ hg₂ t
    choose y hChange hPair using hDiff
    have hZero : y (r + 3*s) - (3 : ℝ) • y (r + 2*s) + (3 : ℝ) • y (r + s) - y r = 0 := by
      apply eqByTotal S.total
      rintro ⟨a, ha⟩
      obtain ⟨p₀, p₁, p₂, hPoly⟩ := wickCoherentPolynomial E u hg hg₁ ha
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

end QG.Scalar.Integration
