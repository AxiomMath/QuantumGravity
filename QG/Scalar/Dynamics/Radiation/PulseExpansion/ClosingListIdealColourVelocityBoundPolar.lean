import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocity

/-! Real polarization of the ordinary displacement velocity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private idealColourPower_one_add idealColourPower_smul idealColourPolar_smul
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_comm idealColourPolar_smul_right from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
open private idealColourPolar_add_left idealColourPolar_add_right idealColourPolar_two
  idealColourPower_norm_one from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourVelocityBra idealColourVelocity_pair from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
open private idealColourVelocity_eq_of_pair idealColourPower_one_sub from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {N : ℕ}

/-- Polarization of the ordinary velocity on the real amplitude space. -/
def idealColourVelocityPolar (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) : Amp :=
  (1/4 : ℂ) • (idealColourVelocity S c R (amplitude_add hX hY) -
    idealColourVelocity S c R (amplitude_sub hX hY))

theorem idealColourVelocityPolar_amplitude (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    Amplitude (idealColourVelocityPolar S c R hX hY) :=
  amplitude_smul _ (amplitude_sub (idealColourVelocity_amplitude S c R _)
    (idealColourVelocity_amplitude S c R _))

private def idealColourVelocityPolarBra (S : Sectors H) (R : Op H) (X Y a : Amp) : ℂ :=
  ⟪idealColourPolar S a X, R (datedGapPower S 1 Y)⟫_ℂ +
    ⟪idealColourPolar S a Y, R (datedGapPower S 1 X)⟫_ℂ +
    ⟪datedGapPower S 1 a, R (idealColourPolar S X Y)⟫_ℂ

private theorem idealColourVelocityPolar_pair (S : Sectors H) (c : Constants) (R : Op H)
    {X Y a : Amp} (hX : Amplitude X) (hY : Amplitude Y) (ha : Amplitude a) :
    pairAmp a (idealColourVelocityPolar S c R hX hY) =
      ((-Complex.I / (c.hbar : ℂ)) * (1/2)) * idealColourVelocityPolarBra S R X Y a := by
  let f := idealColourVelocity S c R (amplitude_add hX hY)
  let g := idealColourVelocity S c R (amplitude_sub hX hY)
  have hf : Amplitude f := idealColourVelocity_amplitude S c R _
  have hg : Amplitude g := idealColourVelocity_amplitude S c R _
  have hSub : pairAmp a (f-g) = pairAmp a f - pairAmp a g := by
    rw [sub_eq_add_neg f g, pair_add_right hf (amplitude_neg hg) ha, ← neg_one_smul ℂ g,
      pair_smul_right, neg_one_mul, sub_eq_add_neg]
  change pairAmp a ((1/4 : ℂ) • (f-g)) = _
  rw [pair_smul_right, hSub]
  dsimp only [f, g]
  rw [idealColourVelocity_pair S c R _ ha, idealColourVelocity_pair S c R _ ha, ← mul_sub]
  have hPSub : idealColourPolar S a (X-Y) = idealColourPolar S a X - idealColourPolar S a Y := by
    have hNeg := idealColourPolar_smul_right S (-1 : ℂ) ha hY
    simp only [neg_one_smul] at hNeg
    rw [sub_eq_add_neg X Y, idealColourPolar_add_right S hX (amplitude_neg hY) ha, hNeg, sub_eq_add_neg]
  unfold idealColourVelocityBra idealColourVelocityPolarBra
  rw [add_sub_add_comm, ← inner_sub_right, ← map_sub, ← idealColourPolar_two S hX hY,
    idealColourPolar_add_right S hX hY ha, hPSub, idealColourPower_one_add S hX hY,
    idealColourPower_one_sub S hX hY]
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, inner_add_left,
    inner_sub_left, inner_smul_right]
  ring

theorem idealColourVelocityPolar_comm (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    idealColourVelocityPolar S c R hX hY =ᵐ[volume] idealColourVelocityPolar S c R hY hX := by
  apply idealColourVelocity_eq_of_pair (idealColourVelocityPolar_amplitude S c R hX hY)
    (idealColourVelocityPolar_amplitude S c R hY hX)
  intro a ha
  rw [idealColourVelocityPolar_pair S c R hX hY ha, idealColourVelocityPolar_pair S c R hY hX ha]
  unfold idealColourVelocityPolarBra
  rw [idealColourPolar_comm S X Y, add_comm (⟪idealColourPolar S a X, R (datedGapPower S 1 Y)⟫_ℂ)]

theorem idealColourVelocityPolar_add_left (S : Sectors H) (c : Constants) (R : Op H)
    {X Y Z : Amp} (hX : Amplitude X) (hY : Amplitude Y) (hZ : Amplitude Z) :
    idealColourVelocityPolar S c R (amplitude_add hX hY) hZ =ᵐ[volume]
      idealColourVelocityPolar S c R hX hZ + idealColourVelocityPolar S c R hY hZ := by
  apply idealColourVelocity_eq_of_pair (idealColourVelocityPolar_amplitude S c R _ _)
    (amplitude_add (idealColourVelocityPolar_amplitude S c R hX hZ)
      (idealColourVelocityPolar_amplitude S c R hY hZ))
  intro a ha
  rw [pair_add_right (idealColourVelocityPolar_amplitude S c R hX hZ)
    (idealColourVelocityPolar_amplitude S c R hY hZ) ha,
    idealColourVelocityPolar_pair S c R (amplitude_add hX hY) hZ ha,
    idealColourVelocityPolar_pair S c R hX hZ ha, idealColourVelocityPolar_pair S c R hY hZ ha]
  unfold idealColourVelocityPolarBra
  rw [idealColourPolar_add_right S hX hY ha, idealColourPower_one_add S hX hY,
    idealColourPolar_add_left S hX hY hZ]
  simp only [map_add, inner_add_left, inner_add_right]
  ring

theorem idealColourVelocityPolar_real_smul_left (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) (t : ℝ) :
    idealColourVelocityPolar S c R (amplitude_smul (t : ℂ) hX) hY =ᵐ[volume]
      t • idealColourVelocityPolar S c R hX hY := by
  change _ =ᵐ[volume] (t : ℂ) • idealColourVelocityPolar S c R hX hY
  apply idealColourVelocity_eq_of_pair (idealColourVelocityPolar_amplitude S c R _ _)
    (amplitude_smul _ (idealColourVelocityPolar_amplitude S c R hX hY))
  intro a ha
  rw [pair_smul_right, idealColourVelocityPolar_pair S c R (amplitude_smul _ hX) hY ha,
    idealColourVelocityPolar_pair S c R hX hY ha]
  unfold idealColourVelocityPolarBra
  rw [idealColourPolar_smul_right S _ ha hX, idealColourPower_smul S _ 1 hX,
    idealColourPolar_smul S _ hX hY]
  simp only [pow_one, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

theorem idealColourVelocityPolar_add_right (S : Sectors H) (c : Constants) (R : Op H)
    {X Y Z : Amp} (hX : Amplitude X) (hY : Amplitude Y) (hZ : Amplitude Z) :
    idealColourVelocityPolar S c R hX (amplitude_add hY hZ) =ᵐ[volume]
      idealColourVelocityPolar S c R hX hY + idealColourVelocityPolar S c R hX hZ :=
  (idealColourVelocityPolar_comm S c R hX (amplitude_add hY hZ)).trans
    ((idealColourVelocityPolar_add_left S c R hY hZ hX).trans
      ((idealColourVelocityPolar_comm S c R hY hX).add (idealColourVelocityPolar_comm S c R hZ hX)))

theorem idealColourVelocityPolar_real_smul_right (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) (t : ℝ) :
    idealColourVelocityPolar S c R hX (amplitude_smul (t : ℂ) hY) =ᵐ[volume]
      t • idealColourVelocityPolar S c R hX hY :=
  (idealColourVelocityPolar_comm S c R hX (amplitude_smul (t : ℂ) hY)).trans
    ((idealColourVelocityPolar_real_smul_left S c R hY hX t).trans
      ((idealColourVelocityPolar_comm S c R hY hX).const_smul t))

theorem idealColourVelocityPolar_congr (S : Sectors H) (c : Constants) (R : Op H)
    {X X' Y Y' : Amp} (hX : Amplitude X) (hX' : Amplitude X') (hY : Amplitude Y) (hY' : Amplitude Y')
    (hXX' : X =ᵐ[volume] X') (hYY' : Y =ᵐ[volume] Y') :
    idealColourVelocityPolar S c R hX hY =ᵐ[volume] idealColourVelocityPolar S c R hX' hY' := by
  apply idealColourVelocity_eq_of_pair (idealColourVelocityPolar_amplitude S c R _ _)
    (idealColourVelocityPolar_amplitude S c R _ _)
  intro a ha
  rw [idealColourVelocityPolar_pair S c R hX hY ha, idealColourVelocityPolar_pair S c R hX' hY' ha]
  unfold idealColourVelocityPolarBra idealColourPolar datedGapPower
  rw [S.expVec_congr hX hX' hXX', S.expVec_congr hY hY' hYY',
    S.expVec_congr (amplitude_add ha hX) (amplitude_add ha hX') (EventuallyEq.rfl.add hXX'),
    S.expVec_congr (amplitude_add ha hY) (amplitude_add ha hY') (EventuallyEq.rfl.add hYY'),
    S.expVec_congr (amplitude_add hX hY) (amplitude_add hX' hY') (hXX'.add hYY')]

/-- Product bound for the polarized velocity on arbitrary screened amplitudes. -/
theorem idealColourVelocityPolar_norm (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    normAmp (idealColourVelocityPolar S c R hX hY) ≤
      (3/c.hbar)*‖R‖*normAmp X*normAmp Y := by
  let g := idealColourVelocityPolar S c R hX hY
  have hg : Amplitude g := idealColourVelocityPolar_amplitude S c R hX hY
  have hHit {v : H.E} {D : ℝ} (hv : ‖v‖ ≤ D) : ‖R v‖ ≤ ‖R‖*D :=
    (R.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hTerm (u v : H.E) {A B : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
      ‖⟪u, R v⟫_ℂ‖ ≤ A*(‖R‖*B) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hu (hHit hv) (norm_nonneg _)
      ((norm_nonneg _).trans hu))
  have hBra : ‖idealColourVelocityPolarBra S R X Y g‖ ≤
      6*‖R‖*normAmp X*normAmp Y*normAmp g := by
    unfold idealColourVelocityPolarBra
    have h₁ := hTerm _ _ (idealColourPolar_norm S hg hX) (idealColourPower_norm_one S hY).le
    have h₂ := hTerm _ _ (idealColourPolar_norm S hg hY) (idealColourPower_norm_one S hX).le
    have h₃ := hTerm _ _ (idealColourPower_norm_one S hg).le (idealColourPolar_norm S hX hY)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)
  have hPair := congrArg norm (idealColourVelocityPolar_pair S c R hX hY hg)
  have hgNonneg : 0 ≤ normAmp g := Real.sqrt_nonneg _
  rw [pair_norm_sq hg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hgNonneg,
    norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg c.quantum.le, norm_div, norm_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num] at hPair
  change normAmp g ≤ _
  by_cases hg₀ : normAmp g = 0
  · rw [hg₀]
    positivity [c.quantum, Real.sqrt_nonneg (pairAmp X X).re, Real.sqrt_nonneg (pairAmp Y Y).re]
  have hPos : 0 < normAmp g := lt_of_le_of_ne hgNonneg (Ne.symm hg₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    normAmp g * normAmp g = (1/c.hbar*(1/2))*‖idealColourVelocityPolarBra S R X Y g‖ := by
      rw [← hPair, pow_two]
    _ ≤ (1/c.hbar*(1/2))*(6*‖R‖*normAmp X*normAmp Y*normAmp g) :=
      mul_le_mul_of_nonneg_left hBra (by positivity [c.quantum])
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
