import QG.Scalar.Fields.Returns.Laws.ReturnSecondVariation
import QG.Scalar.Fields.Returns.Laws.ScalarClosingReturn
import QG.Boson.LabelShift

/-! Polarization of the actual quadratic closing return in order-zero energy coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace QG.Scalar.Fields

set_option maxHeartbeats 1000000

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem annularSum {f g : Amp} (hf : Annular f) (hg : Annular g) :
    Annular (f + g) := by
  obtain ⟨hf₀, hf₁, a, b, ha, hab, hf₂⟩ := hf
  obtain ⟨hg₀, hg₁, d, e, hd, hde, hg₂⟩ := hg
  refine ⟨amplitude_add hf₀ hg₀, fun i m => (hf₁ i m).add (hg₁ i m),
    min a d, max b e, lt_min ha hd, (min_le_left a d).trans_lt (hab.trans_le (le_max_left b e)),
    fun k hk => ?_⟩
  have h₁ : ‖k‖ ∉ Icc a b := fun h =>
    hk ⟨(min_le_left a d).trans h.1, h.2.trans (le_max_left b e)⟩
  have h₂ : ‖k‖ ∉ Icc d e := fun h =>
    hk ⟨(min_le_right a d).trans h.1, h.2.trans (le_max_right b e)⟩
  change f k + g k = 0
  rw [hf₂ k h₁, hg₂ k h₂, add_zero]

private theorem annularNeg {f : Amp} (hf : Annular f) : Annular (-f) := by
  obtain ⟨hf₀, hf₁, a, b, ha, hab, hf₂⟩ := hf
  refine ⟨amplitude_neg hf₀, fun i m => (hf₁ i m).neg, a, b, ha, hab, fun k hk => ?_⟩
  change -f k = 0
  rw [hf₂ k hk, neg_zero]

theorem closingPulse_add_annular {c : Constants} {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w)) :
    Annular (amplitude c.hbar (z + w)) := by
  rw [amplitude_add_label]
  exact annularSum hz hw

theorem closingPulse_sub_annular {c : Constants} {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w)) :
    Annular (amplitude c.hbar (z - w)) := by
  rw [amplitude_sub_label, sub_eq_add_neg]
  exact annularSum hz (annularNeg hw)

/-- The mixed second derivative of the canonical gradient extension. -/
def mixedVacuumGradient (G : Phase → Phase) (p q : Phase) : Phase :=
  fderiv ℝ (fderiv ℝ G) 0 p q

theorem vacuumGradientSecond_signed (G : Phase → Phase) (hG : AnalyticAt ℝ G 0) (p q : Phase) :
    (2 : ℝ)⁻¹ • (vacuumGradientSecond G (p + q) - vacuumGradientSecond G (p - q)) =
      2 • mixedVacuumGradient G p q := by
  have hc : ContDiffAt ℝ 2 G 0 := hG.contDiffAt
  have hsym := (hc.isSymmSndFDerivAt (by simp)).eq q p
  have hquad (v : Phase) : vacuumGradientSecond G v = fderiv ℝ (fderiv ℝ G) 0 v v := by
    unfold vacuumGradientSecond
    have h : (fun _ : Fin 2 => v) = ![v, v] := by
      funext i
      fin_cases i <;> rfl
    rw [h, iteratedFDeriv_two_apply]
    rfl
  rw [hquad, hquad]
  simp only [mixedVacuumGradient, map_add, map_sub, add_apply, sub_apply, hsym]
  module

private theorem freeRay_linear {c : Constants} (s : ℝ) (z w : Label) :
    coordinates 2 (freeFlight s (energyData c (z + w))) =
      coordinates 2 (freeFlight s (energyData c z)) + coordinates 2 (freeFlight s (energyData c w)) ∧
    coordinates 2 (freeFlight s (energyData c (z - w))) =
      coordinates 2 (freeFlight s (energyData c z)) - coordinates 2 (freeFlight s (energyData c w)) := by
  have hEz : X 2 (energyData c z) := Canonical.CarrierLabels.smoothLabels c z 2
  have hEw : X 2 (energyData c w) := Canonical.CarrierLabels.smoothLabels c w 2
  have hplus : energyData c (z + w) = energyData c z + energyData c w := by
    funext k
    simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]
  have hminus : energyData c (z - w) = energyData c z - energyData c w := by
    funext k
    simp only [energyData, amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  constructor
  · rw [hplus, ← phaseFreeFlight_coordinates s (x_add hEz hEw), coordinates_add hEz hEw, map_add,
      phaseFreeFlight_coordinates s hEz, phaseFreeFlight_coordinates s hEw]
  · rw [hminus, ← phaseFreeFlight_coordinates s (x_sub hEz hEw), coordinates_sub hEz hEw, map_sub,
      phaseFreeFlight_coordinates s hEz, phaseFreeFlight_coordinates s hEw]

/-- The signed source of the two physical closing pulses cancels both diagonal terms. -/
theorem closingPulse_signed_source {c : Constants} {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0) (t s : ℝ) (z w : Label) :
    (2 : ℝ)⁻¹ •
        (flightSpeed (t-s) (vacuumGradientSecond G
          (coordinates 2 (freeFlight s (energyData c (z + w))))) -
         flightSpeed (t-s) (vacuumGradientSecond G
          (coordinates 2 (freeFlight s (energyData c (z - w)))))) =
      2 • flightSpeed (t-s) (mixedVacuumGradient G (coordinates 2 (freeFlight s (energyData c z)))
        (coordinates 2 (freeFlight s (energyData c w)))) := by
  obtain ⟨hp, hm⟩ := freeRay_linear (c := c) s z w
  rw [hp, hm, ← map_sub, ← map_smul, vacuumGradientSecond_signed G hG, map_nsmul]

private def speedWeight (k : Space3) : ℂ :=
  ((bracket k ^ 2)⁻¹ : ℝ) * (-Complex.I * ‖k‖)

private def rotation (t : ℝ) (k : Space3) : ℂ :=
  Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))

private theorem flightSpeed_pointwise (t : ℝ) (p : Phase) (i : Component) :
    ⇑(flightSpeed t p i) =ᵐ[volume] fun k => rotation t k * speedWeight k * p i k := by
  filter_upwards [show ⇑(flightSpeed t p i) =ᵐ[volume] fun k =>
      (rotation t k * (((bracket k ^ 2)⁻¹ : ℝ) : ℂ)) * (-Complex.I * ‖k‖) * p i k
    from mulPhase_ae _ _ _ _] with k hk
  rw [hk, speedWeight, mul_assoc (rotation t k)]

private theorem rotation_sub_le (s t : ℝ) (k : Space3) :
    ‖rotation s k - rotation t k‖ ≤ |s - t| * ‖k‖ := by
  have he : rotation s k = rotation t k * Complex.exp (Complex.I * (-((s-t) * ‖k‖) : ℝ)) := by
    rw [rotation, rotation, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← mul_sub_one, norm_mul]
  have hn : ‖rotation t k‖ = 1 := by simp [rotation, Complex.norm_exp, Complex.mul_re]
  rw [hn, one_mul]
  simpa only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg k)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -((s-t) * ‖k‖)))

private theorem norm_speedWeight (k : Space3) : ‖speedWeight k‖ * ‖k‖ ≤ 1 := by
  have hp : 0 < bracket k ^ 2 := by unfold bracket; positivity
  have hq : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := by unfold bracket; rw [Real.sq_sqrt (by positivity)]
  simp only [speedWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le), norm_neg, Complex.norm_I, one_mul, abs_of_nonneg (norm_nonneg k)]
  rw [mul_assoc, ← pow_two, inv_mul_eq_div, div_le_one hp, hq]
  linarith

private theorem flightSpeed_cont : Continuous flightSpeed := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, fun s hs => ?_⟩
  rw [dist_eq_norm] at hs ⊢
  refine lt_of_le_of_lt ?_ (by simpa only [Real.norm_eq_abs] using hs)
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro p
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
  intro i
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (f := ((flightSpeed s - flightSpeed t) p) i)
    (g := p i) ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (abs_nonneg _))
  filter_upwards [flightSpeed_pointwise s p i, flightSpeed_pointwise t p i,
    Lp.coeFn_sub (flightSpeed s p i) (flightSpeed t p i)] with k hₛ hₜ hst
  change ‖(flightSpeed s p i - flightSpeed t p i) k‖ ≤ _
  rw [hst, Pi.sub_apply, hₛ, hₜ, ← sub_mul, ← sub_mul, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (|s-t| * ‖k‖) * ‖speedWeight k‖ :=
      mul_le_mul_of_nonneg_right (rotation_sub_le s t k) (norm_nonneg _)
    _ = |s-t| * (‖speedWeight k‖ * ‖k‖) := by ring
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (norm_speedWeight k) (abs_nonneg (s-t))

private theorem annularRay_cont {c : Constants} {z : Label}
    (hz : Annular (amplitude c.hbar z)) :
    Continuous (fun s => coordinates 2 (freeFlight s (energyData c z))) := by
  obtain ⟨r, R, _, _, hbound⟩ := hz.2.2
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hcut : energyCutoff n (energyData c z) = energyData c z := by
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
    · simp [energyCutoff, hk]
    · have hkn : (n : ℝ) ≤ ‖k‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hk
      have ha : amplitude c.hbar z k = 0 := hbound k fun h => (hn.not_ge (hkn.trans h.2))
      simp [energyCutoff, hk, energyData, toEnergy, weightedAmp, ha]
  rw [← hcut]
  exact continuous_iff_continuousAt.mpr fun s =>
    (freeFlight_cutoff_hasDerivAt n (Canonical.CarrierLabels.smoothLabels c z 2) s).continuousAt

private theorem annularSource_cont {c : Constants} {z : Label}
    (hz : Annular (amplitude c.hbar z)) (G : Phase → Phase) (t : ℝ) :
    Continuous (fun s => flightSpeed (t-s) (vacuumGradientSecond G
      (coordinates 2 (freeFlight s (energyData c z))))) := by
  apply (flightSpeed_cont.comp (continuous_const.sub continuous_id)).clm_apply
  exact (iteratedFDeriv ℝ 2 G 0).cont.comp (continuous_pi fun _ => annularRay_cont hz)

/-- Both signs are actual closing histories. Their return difference in energy
coordinates is twice the propagated mixed derivative, for either orientation. -/
theorem closingPulse_signed_return {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) {z w : Label} (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w))
    {rPlus rMinus : Amp}
    (hPlus : Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus)
    (hMinus : Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus) :
    coordinates 0 (toEnergy c rPlus) - coordinates 0 (toEnergy c rMinus) =
      ∫ s in 0..T, 2 • flightSpeed (T-s) (mixedVacuumGradient G
        (coordinates 2 (freeFlight s (energyData c z))) (coordinates 2 (freeFlight s (energyData c w)))) := by
  rw [closingPulse_returnWave_coefficient e hG hGeq hGid _ _ _ hPlus,
    closingPulse_returnWave_coefficient e hG hGeq hGid _ _ _ hMinus, ← smul_sub,
    ← intervalIntegral.integral_sub ((annularSource_cont (closingPulse_add_annular hz hw) G T).intervalIntegrable _ _)
      ((annularSource_cont (closingPulse_sub_annular hz hw) G T).intervalIntegrable _ _),
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ => closingPulse_signed_source hG T s z w

/-- Multiplication by the indicator of a measurable set of momenta. -/
private def momentumProjection (A : Set Space3) (hA : MeasurableSet A) : Phase →L[ℝ] Phase :=
  mulPhase (w := A.indicator (fun _ => (1 : ℂ))) (R := 1) (measurable_const.indicator hA) (fun k => by
    classical
    by_cases hk : k ∈ A <;> simp [hk])

private theorem momentumProjection_fixed {A : Set Space3} (hA : MeasurableSet A) (p : Phase) :
    momentumProjection A hA p = p ↔ ∀ i, ∀ᵐ k ∂volume, k ∉ A → p i k = 0 := by
  classical
  have hproj (i : Component) : ⇑(momentumProjection A hA p i) =ᵐ[volume]
      fun k => A.indicator (fun _ => (1 : ℂ)) k * p i k := mulPhase_ae _ _ _ _
  constructor
  · intro he i
    filter_upwards [hproj i] with k hk hout
    rw [he, indicator_of_notMem hout, zero_mul] at hk
    exact hk
  · intro hs
    funext i
    apply Lp.ext
    filter_upwards [hproj i, hs i] with k hk hs'
    by_cases h : k ∈ A
    · rw [hk, indicator_of_mem h, one_mul]
    · rw [hk, indicator_of_notMem h, zero_mul, hs' h]

private theorem flightSpeed_supported {A : Set Space3} {p : Phase}
    (hp : ∀ i, ∀ᵐ k ∂volume, k ∉ A → p i k = 0) (s : ℝ) :
    ∀ i, ∀ᵐ k ∂volume, k ∉ A → flightSpeed s p i k = 0 := by
  intro i
  filter_upwards [flightSpeed_pointwise s p i, hp i] with k hk he hnot
  rw [hk, he hnot, mul_zero]

private theorem mixedSource_cont {c : Constants} (G : Phase → Phase) {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w)) :
    Continuous (fun p : ℝ × ℝ => 2 • flightSpeed (p.1-p.2) (mixedVacuumGradient G
      (coordinates 2 (freeFlight p.2 (energyData c z))) (coordinates 2 (freeFlight p.2 (energyData c w))))) := by
  apply Continuous.nsmul
  apply (flightSpeed_cont.comp (continuous_fst.sub continuous_snd)).clm_apply
  apply Continuous.clm_apply
  · exact (fderiv ℝ (fderiv ℝ G) 0).continuous.comp ((annularRay_cont hz).comp continuous_snd)
  · exact (annularRay_cont hw).comp continuous_snd

/-- Compact or annular momentum support of the mixed source persists through
the oriented Duhamel integral for the physical signed return difference. -/
theorem closingPulse_signed_return_support {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) {z w : Label} (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w))
    {rPlus rMinus : Amp}
    (hPlus : Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus)
    (hMinus : Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus)
    {A : Set Space3} (hA : MeasurableSet A)
    (hsrc : ∀ s ∈ uIcc 0 T, ∀ i, ∀ᵐ k ∂volume, k ∉ A →
      mixedVacuumGradient G (coordinates 2 (freeFlight s (energyData c z)))
        (coordinates 2 (freeFlight s (energyData c w))) i k = 0) :
    ∀ i, ∀ᵐ k ∂volume, k ∉ A → (coordinates 0 (toEnergy c rPlus) -
      coordinates 0 (toEnergy c rMinus)) i k = 0 := by
  have hpair : Continuous (fun s : ℝ => (T,s)) := continuous_const.prodMk continuous_id
  have hInt := ((mixedSource_cont G hz hw).comp hpair).intervalIntegrable (μ := volume) 0 T
  change IntervalIntegrable (fun s => 2 • flightSpeed (T-s) (mixedVacuumGradient G
    (coordinates 2 (freeFlight s (energyData c z))) (coordinates 2 (freeFlight s (energyData c w)))))
    volume 0 T at hInt
  rw [closingPulse_signed_return e hG hGeq hGid T hz hw hPlus hMinus]
  apply (momentumProjection_fixed hA _).mp
  rw [← (momentumProjection A hA).intervalIntegral_comp_comm hInt]
  apply intervalIntegral.integral_congr
  intro s hs
  change momentumProjection A hA (2 • _) = 2 • _
  rw [map_nsmul, (momentumProjection_fixed hA _).mpr (flightSpeed_supported (hsrc s hs) (T-s))]

/-- The signed integral preserves a momentum band on an individual component. -/
theorem closingPulse_signed_return_component_support {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) {z w : Label} (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w))
    {rPlus rMinus : Amp}
    (hPlus : Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus)
    (hMinus : Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus)
    (i : Component) {A : Set Space3} (hA : MeasurableSet A)
    (hsrc : ∀ s ∈ uIcc 0 T, ∀ᵐ k ∂volume, k ∉ A →
      mixedVacuumGradient G (coordinates 2 (freeFlight s (energyData c z)))
        (coordinates 2 (freeFlight s (energyData c w))) i k = 0) :
    ∀ᵐ k ∂volume, k ∉ A → (coordinates 0 (toEnergy c rPlus) -
      coordinates 0 (toEnergy c rMinus)) i k = 0 := by
  let M := momentumProjection A hA
  let P : Phase →L[ℝ] FourierLp := ContinuousLinearMap.proj i
  let D := coordinates 0 (toEnergy c rPlus) - coordinates 0 (toEnergy c rMinus)
  let S (s : ℝ) := mixedVacuumGradient G (coordinates 2 (freeFlight s (energyData c z)))
    (coordinates 2 (freeFlight s (energyData c w)))
  have hInt : IntervalIntegrable (fun s => 2 • flightSpeed (T-s) (S s)) volume 0 T :=
    ((mixedSource_cont G hz hw).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hM (p : Phase) : ⇑(M p i) =ᵐ[volume]
      fun k => A.indicator (fun _ => (1 : ℂ)) k * p i k := mulPhase_ae _ _ _ _
  have he : (P ∘L M) D = P D := by
    dsimp only [D]
    rw [closingPulse_signed_return e hG hGeq hGid T hz hw hPlus hMinus]
    change (P ∘L M) (∫ s in 0..T, 2 • flightSpeed (T-s) (S s)) =
      P (∫ s in 0..T, 2 • flightSpeed (T-s) (S s))
    rw [← (P ∘L M).intervalIntegral_comp_comm hInt, ← P.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro s hs
    change (P ∘L M) ((2 : ℕ) • flightSpeed (T-s) (S s)) = P ((2 : ℕ) • flightSpeed (T-s) (S s))
    rw [map_nsmul, map_nsmul]
    congr 1
    apply Lp.ext
    change ⇑(M (flightSpeed (T-s) (S s)) i) =ᵐ[volume] ⇑(flightSpeed (T-s) (S s) i)
    filter_upwards [hM (flightSpeed (T-s) (S s)), flightSpeed_pointwise (T-s) (S s) i,
      hsrc s hs] with k hproj hflight hzero
    rw [hproj]
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk, one_mul]
    · rw [indicator_of_notMem hk, zero_mul, hflight, hzero hk, mul_zero]
  change M D i = D i at he
  filter_upwards [hM D] with k hk hout
  rw [he, indicator_of_notMem hout, zero_mul] at hk
  exact hk

/-- A mixed convolution between radially separated supports has a compact
output annulus. The kernel may contain time factors, derivatives, and screens. -/
theorem mixedConvolution_annulus
    {a b d : ℝ} {f g : Space3 → ℂ} {M : Space3 → Space3 → ℂ}
    (hf : ∀ k, a < ‖k‖ → f k = 0)
    (hg : ∀ k, ‖k‖ ∉ Icc b d → g k = 0) {k : Space3}
    (hk : ‖k‖ ∉ Icc (b-a) (a+d)) :
    (∫ l, M k l * f l * g (k-l)) = 0 := by
  have hi (l : Space3) : M k l * f l * g (k-l) = 0 := by
    by_cases hL : a < ‖l‖
    · rw [hf l hL, mul_zero, zero_mul]
    by_cases hR : ‖k-l‖ ∈ Icc b d
    · exfalso
      apply hk
      have hl : ‖l‖ ≤ a := le_of_not_gt hL
      have h₁ := norm_sub_le k l
      have h₂ := norm_add_le l (k-l)
      rw [show l + (k-l) = k by abel] at h₂
      exact ⟨by linarith [hR.1], by linarith [hR.2]⟩
    · rw [hg (k-l) hR, mul_zero]
  simp only [hi, integral_zero]


/-- The normalized short signed wait tends in the phase norm to the mixed
Hamiltonian vector field at the initial state. -/
theorem mixedReturn_short_wait {c : Constants} (G : Phase → Phase) {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w)) :
    Tendsto (fun (T : ℝ) => T⁻¹ • ∫ s in 0..T, 2 • flightSpeed (T-s) (mixedVacuumGradient G
      (coordinates 2 (freeFlight s (energyData c z))) (coordinates 2 (freeFlight s (energyData c w)))))
      (𝓝[≠] 0) (𝓝 (2 • flightSpeed 0
        (mixedVacuumGradient G (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w))))) := by
  let F (p : ℝ × ℝ) := 2 • flightSpeed (p.1-p.2) (mixedVacuumGradient G
    (coordinates 2 (freeFlight p.2 (energyData c z))) (coordinates 2 (freeFlight p.2 (energyData c w))))
  have hF : Continuous F := mixedSource_cont G hz hw
  change Tendsto (fun T : ℝ => T⁻¹ • ∫ s in 0..T, F (T,s)) (𝓝[≠] 0) (𝓝 _)
  have h₀ : F (0,0) = 2 • flightSpeed 0
      (mixedVacuumGradient G (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w))) := by
    simp only [F, sub_zero, freeFlight_zero]
  rw [← h₀]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε/2) (by positivity)
  have hInt (T : ℝ) : IntervalIntegrable (fun s => F (T,s)) volume 0 T :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
  filter_upwards [(eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) hδ)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with T hT hT₀
  have hTabs : |T| < δ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hT
  have hTne : T ≠ 0 := hT₀
  have hb : ∀ s ∈ uIoc 0 T, ‖F (T,s) - F (0,0)‖ ≤ ε/2 := by
    intro s hs
    have hm : s ∈ uIcc 0 T := uIoc_subset_uIcc hs
    have hsabs : |s| ≤ |T| := by
      rw [abs_le]
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le T)).trans hm.1,
        hm.2.trans (max_le (abs_nonneg _) (le_abs_self T))⟩
    have hdist : dist (T,s) ((0,0) : ℝ × ℝ) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact ⟨hTabs, hsabs.trans_lt hTabs⟩
    exact (by simpa only [dist_eq_norm] using (hball hdist).le)
  rw [dist_eq_norm]
  have he : T⁻¹ • (∫ s in 0..T, F (T,s)) - F (0,0) =
      T⁻¹ • ∫ s in 0..T, (F (T,s) - F (0,0)) := by
    rw [intervalIntegral.integral_sub (hInt T) intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_sub, inv_smul_smul₀ hTne]
  rw [he, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |T|⁻¹ * ((ε/2) * |T|) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hb)
        (inv_nonneg.mpr (abs_nonneg _))
    _ = ε/2 := by field_simp [abs_ne_zero.mpr hTne]
    _ < ε := by linarith

/-- The mixed derivative on physical directions is fixed by the canonical
gradient and is independent of the analytic extension used in the proof. -/
theorem mixedVacuumGradient_eq_signed_rays {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    {u v : Amp} (hu : X 2 u) (hv : X 2 v) :
    2 • mixedVacuumGradient G (coordinates 2 u) (coordinates 2 v) =
      (2 : ℝ)⁻¹ •
        (iteratedDeriv 2 (fun b : ℝ => coordinates 2 (e.grad (b • (u + v)))) 0 -
         iteratedDeriv 2 (fun b : ℝ => coordinates 2 (e.grad (b • (u - v)))) 0) := by
  rw [← vacuumGradientSecond_signed G hG, ← coordinates_add hu hv, ← coordinates_sub hu hv,
    vacuumGradientSecond_eq_ray e hG hGeq (x_add hu hv),
    vacuumGradientSecond_eq_ray e hG hGeq (x_sub hu hv)]

/-- For both signs one can choose actual return witnesses. If both inputs
are scalar, both chosen witnesses have identically zero scalar component. -/
theorem closingPulse_signed_witnesses {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (T : ℝ) {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w)) :
    ∃ rPlus rMinus : Amp,
      Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus ∧
      Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus ∧
      (ScalarOnly (amplitude c.hbar z) → ScalarOnly (amplitude c.hbar w) →
        ∀ k, rPlus k sc = 0 ∧ rMinus k sc = 0) := by
  let dPlus := closingPulse c T (z+w) (closingPulse_add_annular hz hw)
  let dMinus := closingPulse c T (z-w) (closingPulse_sub_annular hz hw)
  have hcPlus : closing c dPlus := closingPulse_closing c T _ _
  have hcMinus : closing c dMinus := closingPulse_closing c T _ _
  by_cases h : ScalarOnly (amplitude c.hbar z) ∧ ScalarOnly (amplitude c.hbar w)
  · have hsPlus : ScalarOnly (amplitude c.hbar (z+w)) := by
      rw [amplitude_add_label]
      filter_upwards [h.1, h.2] with k h₁ h₂ i j
      simp only [Pi.add_apply, h₁ i j, h₂ i j, add_zero]
    have hsMinus : ScalarOnly (amplitude c.hbar (z-w)) := by
      rw [amplitude_sub_label]
      filter_upwards [h.1, h.2] with k h₁ h₂ i j
      simp only [Pi.sub_apply, h₁ i j, h₂ i j, sub_zero]
    obtain ⟨rPlus, hPlus, htPlus, _⟩ := ScalarParity.closing_scalar_return e hcPlus
      (closingPulse_scalarList c T _ _ hsPlus)
    obtain ⟨rMinus, hMinus, htMinus, _⟩ := ScalarParity.closing_scalar_return e hcMinus
      (closingPulse_scalarList c T _ _ hsMinus)
    exact ⟨rPlus, rMinus, hPlus, hMinus, fun _ _ k => ⟨htPlus k, htMinus k⟩⟩
  · obtain ⟨rPlus, hPlus⟩ := returnWave_of_closing e dPlus hcPlus
    obtain ⟨rMinus, hMinus⟩ := returnWave_of_closing e dMinus hcMinus
    exact ⟨rPlus, rMinus, hPlus, hMinus, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

/-- Apply the annulus bound to a finite Fourier source formula. Each
summand may have a different kernel and input profiles in the same two bands. -/
theorem closingPulse_signed_return_annulus {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) {z w : Label} (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w))
    {rPlus rMinus : Amp}
    (hPlus : Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus)
    (hMinus : Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus)
    {a b d : ℝ} (hab : a < b) {n : ℕ}
    {f g : ℝ → Component → Fin n → Space3 → ℂ}
    {M : ℝ → Component → Fin n → Space3 → Space3 → ℂ}
    (hf : ∀ s ∈ uIcc 0 T, ∀ i j k, a < ‖k‖ → f s i j k = 0)
    (hg : ∀ s ∈ uIcc 0 T, ∀ i j k, ‖k‖ ∉ Icc b d → g s i j k = 0)
    (hFourier : ∀ s ∈ uIcc 0 T, ∀ i,
      ⇑(mixedVacuumGradient G (coordinates 2 (freeFlight s (energyData c z)))
        (coordinates 2 (freeFlight s (energyData c w))) i) =ᵐ[volume]
        fun k => ∑ j, ∫ l, M s i j k l * f s i j l * g s i j (k-l)) :
    0 < b-a ∧ ∀ i, ∀ᵐ k ∂volume, ‖k‖ ∉ Icc (b-a) (a+d) →
      (coordinates 0 (toEnergy c rPlus) - coordinates 0 (toEnergy c rMinus)) i k = 0 := by
  refine ⟨sub_pos.mpr hab, ?_⟩
  let A : Set Space3 := {k | ‖k‖ ∈ Icc (b-a) (a+d)}
  have hA : MeasurableSet A := continuous_norm.measurable measurableSet_Icc
  apply closingPulse_signed_return_support e hG hGeq hGid T hz hw hPlus hMinus hA
  intro s hs i
  filter_upwards [hFourier s hs i] with k hEq hAway
  rw [hEq]
  exact Finset.sum_eq_zero fun j _ =>
    mixedConvolution_annulus (hf s hs i j) (hg s hs i j) hAway

section MixedParity

open ScalarParity

private theorem reflect_mixed_amplitude {c : Constants} {z w : Label}
    (hz : TensorOnly (amplitude c.hbar z)) (hw : ScalarOnly (amplitude c.hbar w)) :
    reflect (amplitude c.hbar (z+w)) =ᵐ[volume] amplitude c.hbar (z-w) := by
  rw [amplitude_add_label, amplitude_sub_label]
  filter_upwards [hz, hw] with k hk hkt
  funext i
  rcases i with ⟨i,j⟩ | ⟨⟨⟩⟩
  · change amplitude c.hbar z k (tt i j) + amplitude c.hbar w k (tt i j) =
      amplitude c.hbar z k (tt i j) - amplitude c.hbar w k (tt i j)
    rw [hkt i j, add_zero, sub_zero]
  · change -(amplitude c.hbar z k sc + amplitude c.hbar w k sc) =
      amplitude c.hbar z k sc - amplitude c.hbar w k sc
    rw [hk, zero_add, zero_sub]

private theorem reflect_neg_flight (t : ℝ) (y : Amp) :
    reflect (-freeFlight t y) = -freeFlight t (reflect y) := by
  funext k i
  rcases i with ⟨i,j⟩ | ⟨⟨⟩⟩
  · rfl
  · change -(-freeFlight t y k sc) = -freeFlight t (reflect y) k sc
    simp only [freeFlight, reflect_sc, mul_neg]

private theorem reflect_kick {c : Constants} {z w : Label}
    (h : reflect (amplitude c.hbar z) =ᵐ[volume] amplitude c.hbar w) (b : ℝ) :
    reflect (energyData c (b • z)) =ᵐ[volume] energyData c (b • w) := by
  rw [energyData_smul, energyData_smul, reflect_smul]
  apply Filter.EventuallyEq.const_smul
  rw [energyData, energyData, reflect_toEnergy]
  exact h.mono fun k hk => congrArg (Real.sqrt (c.hbar * ‖k‖) • ·) hk

private theorem reflected_wait {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y y' : Amp} (he : reflect y =ᵐ[volume] y') (hy : SmoothEnergy y)
    {δ t : ℝ} (hδ : δ ∈ Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ) (ht : |t| ≤ e.time/δ) :
    reflect (e.flow y t) =ᵐ[volume] e.flow y' t :=
  (flow_reflect e hy hδ hsize ht).symm.trans
    (flowCongr e (smooth_reflect hy) hδ (by simpa only [xNorm_reflect] using hsize) he ht)

private theorem reflected_pair_exit {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {z₁ z₂ w₁ w₂ : Label} {T : ℝ}
    (h₁ : reflect (energyData c z₁) =ᵐ[volume] energyData c w₁)
    (h₂ : reflect (energyData c z₂) =ᵐ[volume] energyData c w₂)
    (hreg : Canonical.Regular e [(z₁,T), (z₂,0)]) :
    reflect (Canonical.follow e [(z₁,T), (z₂,0)]) =ᵐ[volume]
      Canonical.follow e [(w₁,T), (w₂,0)] := by
  obtain ⟨hsm, δ, hδ, hs, hd, ht⟩ := hreg ⟨0, by simp⟩
  change SmoothEnergy (0 + energyData c z₁) at hsm
  change xNorm 6 (0 + energyData c z₁) ≤ δ at hs
  change |T| * δ + 0 ≤ e.time at ht
  have he₁ := reflected_wait e h₁ (by simpa only [zero_add] using hsm)
    ⟨hδ, by simpa only [add_zero] using hd⟩ (by simpa only [zero_add] using hs)
    ((le_div_iff₀ hδ).mpr (by simpa only [add_zero] using ht))
  obtain ⟨hy, D, hD, hsize, htime⟩ :=
    qualifiedAppendWait e (h := [(z₁, T)]) (a := (z₂, 0)) hreg
  have hrestart : reflect (e.flow (energyData c z₁) T + energyData c z₂) =ᵐ[volume]
      e.flow (energyData c w₁) T + energyData c w₂ := by
    rw [reflect_add]
    exact he₁.add h₂
  simp only [Canonical.follow, List.foldl_cons, List.foldl_nil, zero_add] at hy hsize ⊢
  exact reflected_wait e hrestart hy hD hsize htime

/-- With one tensor and one scalar input, the two actual returns are
related by scalar sign reversal. The signed difference is a pure scalar
wave and its opposite is obtained by interchanging the signs. -/
theorem closingPulse_mixed_return_scalar {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (T : ℝ) {z w : Label}
    (hz : Annular (amplitude c.hbar z)) (hw : Annular (amplitude c.hbar w))
    (ht : TensorOnly (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar w))
    {rPlus rMinus : Amp}
    (hPlus : Canonical.ReturnWave e (closingPulse c T (z+w) (closingPulse_add_annular hz hw)) rPlus)
    (hMinus : Canonical.ReturnWave e (closingPulse c T (z-w) (closingPulse_sub_annular hz hw)) rMinus) :
    rMinus =ᵐ[volume] reflect rPlus ∧ ScalarOnly (rPlus - rMinus) := by
  let Z := cancelPulse c T (z+w) (closingPulse_add_annular hz hw)
  let W := cancelPulse c T (z-w) (closingPulse_sub_annular hz hw)
  have hfirst := reflect_mixed_amplitude ht hs
  have hcancel : reflect (amplitude c.hbar Z) =ᵐ[volume] amplitude c.hbar W := by
    dsimp only [Z, W]
    rw [cancelPulse_amplitude, cancelPulse_amplitude, reflect_neg_flight]
    filter_upwards [hfirst] with k hk
    change reflect (amplitude c.hbar (z + w)) k = amplitude c.hbar (z-w) k at hk
    funext i
    simp only [Pi.neg_apply, freeFlight, hk]
  let fPlus (b : ℝ) := (b^2)⁻¹ • toAmp c
    (Canonical.follow e (scaled b (closingPulse c T (z+w) (closingPulse_add_annular hz hw))))
  let fMinus (b : ℝ) := (b^2)⁻¹ • toAmp c
    (Canonical.follow e (scaled b (closingPulse c T (z-w) (closingPulse_sub_annular hz hw))))
  have he : ∀ᶠ b in 𝓝[≠] (0 : ℝ), reflect (fPlus b) =ᵐ[volume] fMinus b := by
    obtain ⟨B, hB⟩ := hPlus.2.2 0
    filter_upwards [hB] with b hb
    have hreg : Canonical.Regular e [(b • (z+w), T), (b • Z, 0)] := hb.1
    have h := reflected_pair_exit e (reflect_kick hfirst b) (reflect_kick hcancel b) hreg
    dsimp only [fPlus, fMinus]
    rw [reflect_smul, reflect_toAmp]
    filter_upwards [h] with k hk
    have hk' : reflect (Canonical.follow e [(b • (z + w), T), (b • Z, 0)]) k =
        Canonical.follow e [(b • (z - w), T), (b • W, 0)] 0 k := hk
    simp only [toAmp, weightedAmp, Pi.smul_apply]
    exact congrArg (fun y : Component → ℂ => (b^2)⁻¹ • (Real.sqrt (c.hbar * ‖k‖))⁻¹ • y) hk'
  have hl : L2Limit (𝓝[≠] (0 : ℝ)) fMinus (reflect rPlus) :=
    l2Limit_congr (l2Limit_reflect (return_amplitude_l2 hPlus)) he EventuallyEq.rfl
  have hcoef := return_coefficient_unique hMinus hl
  refine ⟨hcoef, ?_⟩
  filter_upwards [hcoef] with k hk i j
  change rPlus k (tt i j) - rMinus k (tt i j) = 0
  rw [show rMinus k (tt i j) = reflect rPlus k (tt i j) from congrFun hk _, reflect_tt, sub_self]

end MixedParity
end QG.Scalar.Fields
