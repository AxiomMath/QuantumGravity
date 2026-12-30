import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHiddenLab

/-! Strict infrared energy control for bounded orbit displacements. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private energy_bounded_wave from QG.Boson.JointFlight
open private amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A rapid approximation of the fully displaced input has restricted
comoving energy bounded by the centre of the restricted label plus the gap. -/
theorem orbit_comoving_hidden {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {U : Set Space3}, MeasurableSet U →
      let g := L n • U.indicator (toAmp c (y n))
      let a := (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      ∃ z : completedHilbert.E,
        ‖completedSectors.displacement (L n • toAmp c (y n)) (v n)-z‖ ≤ L n^(-p)*D n ∧
        ‖z‖ ≤ D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (∑ i, if k i ∈ U then c.hbar*‖k i‖ else 0) ≤ a+(L n)^(19/10:ℝ) := by
  filter_upwards [orbit_comoving_band hL hy h hp, hy.smooth] with n hBand hSmooth
  intro U hU g a
  obtain ⟨z, hClose, hNorm, hSupport⟩ := hBand hU
  let f := L n • Uᶜ.indicator (toAmp c (y n))
  have hf : Amplitude f := line_valid (amplitude_indicator hSmooth.2 hU.compl) (L n)
  have hg : Amplitude g := line_valid (amplitude_indicator hSmooth.2 hU) (L n)
  have hSum : f+g = L n • toAmp c (y n) := by
    funext k
    by_cases hk : k ∈ U <;> simp [f, g, hk]
  have hPair : pairAmp f g = 0 := by
    unfold pairAmp
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun k => by
      by_cases hk : k ∈ U <;> simp [f, g, hk]
  have hCompose :
      completedSectors.displacement f (completedSectors.displacement g (v n)) =
        completedSectors.displacement (L n • toAmp c (y n)) (v n) := by
    rw [completedSectors.displacement_mul hf hg, hSum]
    simp [ordinaryPhase, hPair]
  let e (k : Space3) := c.hbar * ‖k‖
  let w := U.indicator (fun k => -e k)
  let B := a + (L n)^(19/10:ℝ)
  let I := Icc (a-(L n)^(19/10:ℝ)) B
  have hI : MeasurableSet I := measurableSet_Icc
  have hw : Measurable w := ((measurable_const.mul measurable_norm).neg :
    Measurable (fun k : Space3 => -(c.hbar * ‖k‖))).indicator hU
  have hwEq (k : Space3) : w k = -(if k ∈ U then e k else 0) := by
    by_cases hk : k ∈ U <;> simp [w, hk]
  have hZero : ∀ᵐ k ∂volume, w k ≠ 0 → f k = 0 := by
    apply ae_of_all
    intro k hk
    have hMem : k ∈ U := by
      by_contra he
      exact hk (indicator_of_notMem he _)
    simp [f, hMem]
  have hIn : ∀ m, ∀ᵐ k ∂volume, ∀ σ, completedSectors.wave m z k σ ≠ 0 →
      -B ≤ ∑ i, w (k i) := by
    intro m
    have hWave := energy_bounded_wave (S := completedSectors) (h := c.hbar) (indBB hI) m z
    rw [boundedInd _ hI] at hWave
    change (completedSectors.fock c.hbar).energy.P I z = z at hSupport
    rw [hSupport] at hWave
    filter_upwards [hWave] with k hk σ hσ
    have hTotal : (freeTotal c.hbar k).1 ∈ I := by
      by_contra hOutside
      apply hσ
      have hZero := congrFun hk σ
      simpa [ind, hOutside] using hZero
    simp only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff]
    refine le_trans ?_ hTotal.2
    rw [freeTotal_time]
    exact Finset.sum_le_sum fun i _ => by
      dsimp only [e]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg c.quantum.le (norm_nonneg _)
  have hOut := sharpAdditiveObservable_lower_support completedSectors hw hf hZero z hIn
  refine ⟨completedSectors.displacement f z, ?_, ?_, ?_⟩
  · rw [← hCompose, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hClose
  · rwa [LinearIsometryEquiv.norm_map]
  · intro m
    filter_upwards [hOut m] with k hk hn
    by_contra! hOutside
    apply hn
    funext σ
    by_contra hσ
    have hLe : (∑ i, if k i ∈ U then e (k i) else 0) ≤ B := by
      simpa only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff] using hk σ hσ
    exact hOutside.not_ge hLe

/-- In the laboratory frame the total energy on frequencies strictly
below the length to the power `-18/10` admits a rapid approximation. -/
theorem orbit_hidden_margin {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (∑ i, if c.hbar*‖k i‖ < (L n)^(-(18/10):ℝ) then c.hbar*‖k i‖ else 0) ≤
            2*(L n)^(9/10:ℝ) := by
  filter_upwards [orbit_comoving_hidden hL hy h hp, hL.eventually_ge_atTop 1, hy.smooth, hy.size]
    with n hHidden hl hSmooth hSize
  intro u
  let l := L n
  let e (k : Space3) := c.hbar * ‖k‖
  let U := {k : Space3 | e k < l^(-(8/10):ℝ)}
  let f := toAmp c (y n)
  let g := l • U.indicator f
  let a := (pairAmp g (weightAmp e g)).re
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have he : Measurable e := measurable_const.mul measurable_norm
  have hU : MeasurableSet U := measurableSet_lt he measurable_const
  have hf : Amplitude (U.indicator f) := amplitude_indicator hSmooth.2 hU
  have hg : Amplitude g := line_valid hf l
  have hgN : normAmp g ≤ l^(5/4:ℝ) := by
    have hF : normAmp (U.indicator f) ≤ l^(1/4:ℝ) :=
      (amp_indicator_norm_le hSmooth.2 hU).trans
        (hSize.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)))
    change normAmp (l • U.indicator f) ≤ _
    rw [normAmp_real_smul l hf, abs_of_pos hl₀]
    calc
      _ ≤ l*l^(1/4:ℝ) := mul_le_mul_of_nonneg_left hF hl₀.le
      _ = _ := by nth_rw 1 [← Real.rpow_one l]; rw [← Real.rpow_add hl₀]; norm_num
  have hOne : weightAmp (fun _ => 1) g = g := by
    funext k
    simp [weightAmp]
  have hCutWeight : weightAmp (U.indicator e) g = weightAmp e g := by
    funext k
    by_cases hk : k ∈ U <;> simp [weightAmp, g, hk]
  obtain ⟨hgE, hgEN⟩ := weightAmp_budget hg (he.indicator hU) (hOne.symm ▸ hg)
    (Real.rpow_nonneg hl₀.le _) (fun k => by
      rw [abs_one, mul_one]
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _))]
        exact hk.le
      · rw [indicator_of_notMem hk, abs_zero]
        positivity)
  rw [hCutWeight] at hgE hgEN
  rw [hOne] at hgEN
  have hg₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hCentre : a ≤ l^(19/10:ℝ) := calc
    _ ≤ ‖pairAmp g (weightAmp e g)‖ := Complex.re_le_norm _
    _ ≤ normAmp g * normAmp (weightAmp e g) := pair_bound hg hgE
    _ ≤ l^(-(8/10):ℝ) * (normAmp g)^2 :=
      (mul_le_mul_of_nonneg_left hgEN hg₀).trans_eq (by ring)
    _ ≤ l^(-(8/10):ℝ) * (l^(5/4:ℝ))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgN _) (by positivity)
    _ = l^(17/10:ℝ) := by
      rw [← Real.rpow_natCast (l^(5/4:ℝ)) 2,
        ← Real.rpow_mul hl₀.le, ← Real.rpow_add hl₀]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  obtain ⟨w, hwClose, hwNorm, hSupport⟩ := hHidden hU
  let V : Unitary completedHilbert completedHilbert := (base c).F.scaling l
  let z := V w
  refine ⟨z, ?_, ?_, ?_⟩
  · change ‖V (completedSectors.displacement (l • f) (v n)) - V w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hwClose
  · change ‖V w‖ ≤ _
    rwa [LinearIsometryEquiv.norm_map]
  · intro m
    have hScale := dilation_wave (base c) (inv_pos.mpr hl₀) m w
    rw [momentumDilation_eq_scaling_inv (base c) (inv_pos.mpr hl₀) w, inv_inv] at hScale
    filter_upwards [hScale, (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell m)) hl₀.ne').ae (hSupport m)] with k hk hs hn
    have hne : completedSectors.wave m w (l • k) ≠ 0 := by
      intro hZero
      apply hn
      funext σ
      change (base c).F.wave m ((base c).F.scaling l w) k σ = 0
      rw [hk σ, show (base c).F.wave m w (l • k) σ = 0 from congrFun hZero σ, smul_zero]
    have hCut : l^(-(18/10):ℝ) = l^(-(8/10):ℝ)/l := by
      rw [show (-(18/10):ℝ) = -(8/10)-1 by norm_num, Real.rpow_sub hl₀, Real.rpow_one]
    have hSum : (∑ i, if e (k i) < l^(-(18/10):ℝ) then e (k i) else 0) =
        (∑ i, if (l • k) i ∈ U then e ((l • k) i) else 0) / l := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      have hFreq : e ((l • k) i) = e (k i) * l := by
        dsimp only [e]
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hl₀.le]
        ring
      change (if e (k i) < l^(-(18/10):ℝ) then e (k i) else 0) =
        (if e ((l • k) i) < l^(-(8/10):ℝ) then e ((l • k) i) else 0) / l
      simp only [hCut, hFreq, lt_div_iff₀ hl₀]
      split
      · exact (mul_div_cancel_right₀ _ hl₀.ne').symm
      · rw [zero_div]
    have hComoving : (∑ i, if (l • k) i ∈ U then e ((l • k) i) else 0) ≤ 2*l^(19/10:ℝ) :=
      (hs hne).trans (by change a + l^(19/10:ℝ) ≤ _; linarith only [hCentre])
    change (∑ i, if e (k i) < l^(-(18/10):ℝ) then e (k i) else 0) ≤ 2*l^(9/10:ℝ)
    rw [hSum]
    exact (div_le_div_of_nonneg_right hComoving hl₀.le).trans_eq (by
      rw [mul_div_assoc]
      congr 1
      conv_lhs => rhs; rw [← Real.rpow_one l]
      rw [← Real.rpow_sub hl₀]
      norm_num)

end QG.Scalar.Dynamics.Einstein
