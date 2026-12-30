import QG.Scalar.Fields.Newton.Activation.NewtonMassExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonGuardExpansion

/-! The mass gate and the exterior activation as one physical reading. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {M : UpperMesh}

/-- The free-energy coordinate followed by the seven activation coordinates
at the trial taper. -/
def highExteriorReadLeg (d : Design c M) (F : Profiles) (i : ℕ) : Fin 8 → Space3 → ℝ :=
  Fin.cases (fun k => c.hbar * ‖k‖)
    (newtonActivationLeg c F (d.windows.stage (scale i)) (scale i)
      (trialOrderedExteriorTaper d.windows i))

/-- The real mass and activation profiles are applied to the same eight
summed coordinates. -/
def highExteriorReadSymbol (c : Constants) (a ε : ℝ) (p : Fin 8 → ℝ) : ℝ :=
  movingOrderedWaitTaylorMassProfile c a (p 0) *
    newtonGuardSymbol a ε (fun j => p j.succ)

theorem high_exterior_read_smooth (c : Constants) {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ ∞ (highExteriorReadSymbol c a ε) := by
  have hProject : ContDiff ℝ ∞ (fun (p : Fin 8 → ℝ) (j : Fin 7) => p j.succ) :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ j.succ
  exact ((newton_mass_profile_smooth c ha).comp (contDiff_apply ℝ ℝ (0 : Fin 8))).mul
    ((newtonGuardSymbol_smooth ha ε).comp hProject)

/-- The bound holds on all eight-coordinate inputs, hence also at every
physical shell endpoint. -/
theorem high_exterior_read_bound (c : Constants) {a : ℝ} (ha : 0 < a) (ε : ℝ) (p : Fin 8 → ℝ) :
    |highExteriorReadSymbol c a ε p| ≤ 2 / a := by
  rw [highExteriorReadSymbol, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_newtonGuardSymbol_le a ε _)).trans
    (movingOrderedWaitTaylorMassProfile_bound c ha _)

theorem high_exterior_read_legs (d : Design c M) (F : Profiles) (i : ℕ) :
    let j := d.windows.stage (scale i)
    let κ := max 1 (newtonTaperPrice j / c.mass)
    (∀ t, Measurable (highExteriorReadLeg d F i t)) ∧
    ∀ t k, |highExteriorReadLeg d F i t k| ≤ κ * (c.hbar * ‖k‖) := by
  intro j κ
  let ζ := trialOrderedExteriorTaper d.windows i
  have hTaper : ∀ v : ℝ, |(1 + v^2)^2 * ζ v^2| ≤ newtonTaperPrice j :=
    (newton_taper_price j).2
  refine ⟨?_, ?_⟩
  · intro t
    refine Fin.cases ?_ (fun q => ?_) t
    · exact measurable_norm.const_mul c.hbar
    · exact newtonActivationLeg_measurable c F j (scale i)
        (trialOrderedExteriorTaper_measurable d.windows i) q
  · intro t k
    have hEnergy : 0 ≤ c.hbar * ‖k‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    refine Fin.cases ?_ (fun q => ?_) t
    · change |c.hbar * ‖k‖| ≤ κ * (c.hbar * ‖k‖)
      rw [abs_of_nonneg hEnergy]
      exact le_mul_of_one_le_left hEnergy (le_max_left _ _)
    · exact (abs_newtonActivationLeg_le c F j (scale i) (newton_taper_price j).1 hTaper q k).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hEnergy)

private def highExteriorReadObservable (d : Design c M) (F : Profiles) (i : ℕ) :
    ShellObservable (Fin 8 → ℝ) where
  value _ k := newtonReadings (scale i) (highExteriorReadLeg d F i) k
  measurable n := Measurable.of_eval fun t => by
    change Measurable (fun k : Shell n => (∑ j, highExteriorReadLeg d F i t (k j)) / scale i)
    exact (Finset.measurable_sum Finset.univ (fun j _ =>
      ((high_exterior_read_legs d F i).1 t).comp (measurable_pi_apply j))).div_const (scale i)
  perm _ σ k := by
    funext t
    exact congrArg (fun z => z / scale i) (Equiv.sum_comp σ
      (fun j => highExteriorReadLeg d F i t (k j)))

/-- The single bounded spectral multiplier of the physical eight-coordinate reading. -/
def highExteriorRead (d : Design c M) (F : Profiles) (a : ℝ) (i : ℕ) : Op completedHilbert :=
  ((highExteriorReadObservable d F i).spectral completedSectors).bounded
    (fun p => (highExteriorReadSymbol c a (F.epsilon (d.windows.stage (scale i))) p : ℂ))

private theorem high_exterior_read_borel (c : Constants) {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    IsBoundedBorel (fun p => (highExteriorReadSymbol c a ε p : ℂ)) :=
  ⟨(high_exterior_read_smooth c ha ε).continuous.measurable.complex_ofReal, 2 / a,
    fun p => by simpa only [Complex.norm_real, Real.norm_eq_abs] using high_exterior_read_bound c ha ε p⟩

theorem high_exterior_read_wave (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (i n : ℕ)
    (v : completedHilbert.E) :
    ∀ᵐ k ∂volume, completedSectors.wave n (highExteriorRead d F a i v) k =
      (highExteriorReadSymbol c a (F.epsilon (d.windows.stage (scale i)))
        (newtonReadings (scale i) (highExteriorReadLeg d F i) k) : ℂ) • completedSectors.wave n v k :=
  (highExteriorReadObservable d F i).spectral_bounded completedSectors
    (high_exterior_read_borel c ha _) n v

theorem high_exterior_read_norm (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    ‖highExteriorRead d F a i‖ ≤ 2 / a :=
  boundedNorm _ (high_exterior_read_borel c ha _) (div_nonneg (by norm_num) ha.le)
    (fun p => by simpa only [Complex.norm_real, Real.norm_eq_abs] using high_exterior_read_bound c ha _ p)

theorem high_exterior_read_selfAdjoint (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    IsSelfAdjoint (highExteriorRead d F a i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold highExteriorRead
  rw [boundedAdj _ (high_exterior_read_borel c ha _)]
  congr 1
  funext p
  exact Complex.conj_ofReal _

/-- On every shell the single reading equals the product of the original
mass and activation weights. -/
theorem high_exterior_read_shell_value (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a)
    (i : ℕ) {n : ℕ} (k : Shell n) :
    highExteriorReadSymbol c a (F.epsilon (d.windows.stage (scale i)))
      (newtonReadings (scale i) (highExteriorReadLeg d F i) k) =
      movingOrderedWaitTaylorMassProfile c a ((∑ j, c.hbar * ‖k j‖) / scale i) *
        newtonActivationWeight d F a i (trialOrderedExteriorTaper d.windows i) k := by
  let r := scale i
  let j := d.windows.stage r
  let ζ := trialOrderedExteriorTaper d.windows i
  let p := newtonReadings r (newtonActivationLeg c F j r ζ) k
  have hr : 0 < r := by unfold r scale; positivity
  have hp : 0 ≤ p 2 := div_nonneg
    (Finset.sum_nonneg fun l _ => newtonActivationLeg_two_nonneg c F j r ζ (k l)) hr.le
  change movingOrderedWaitTaylorMassProfile c a ((∑ j, c.hbar * ‖k j‖) / r) *
    newtonGuardSymbol a (F.epsilon j) p =
      movingOrderedWaitTaylorMassProfile c a ((∑ j, c.hbar * ‖k j‖) / r) *
        newtonActivationWeight d F a i ζ k
  rw [newtonGuardSymbol_eq_activation ha p hp, newtonActivationWeight_eq_symbol]
  rfl

/-- Both placements of the original factors agree with the same real
diagonal operator on the full carrier. -/
theorem high_exterior_read_product (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    let D : Op completedHilbert := movingOrderedWaitMassGate (RadialRegistration.base c) i (c.mass * a / 16)
      (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile
    let G := newtonActivation completedSectors d F a i (trialOrderedExteriorTaper d.windows i)
      (trialOrderedExteriorTaper_measurable d.windows i)
    highExteriorRead d F a i = D * G ∧ highExteriorRead d F a i = G * D := by
  intro D G
  have hD (n : ℕ) (v : completedHilbert.E) : ∀ᵐ k ∂volume,
      completedSectors.wave n (D v) k =
        (movingOrderedWaitTaylorMassProfile c a ((∑ j, c.hbar * ‖k j‖) / scale i) : ℂ) •
          completedSectors.wave n v k :=
    newton_mass_zero_wave (x := RadialRegistration.base c) completedSectors rfl i
      (c.mass * a / 16) ha v n
  have hG (n : ℕ) (v : completedHilbert.E) : ∀ᵐ k ∂volume,
      completedSectors.wave n (G v) k =
        (newtonActivationWeight d F a i (trialOrderedExteriorTaper d.windows i) k : ℂ) •
          completedSectors.wave n v k :=
    newtonActivation_wave completedSectors d F a i _ (trialOrderedExteriorTaper_measurable d.windows i) n v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    change completedSectors.wave n (highExteriorRead d F a i v) =ᵐ[volume]
      completedSectors.wave n (D (G v))
    filter_upwards [high_exterior_read_wave d F ha i n v, hD n (G v), hG n v] with k h h₁ h₂
    rw [h, h₁, h₂, high_exterior_read_shell_value d F ha i k, Complex.ofReal_mul, mul_smul]
  · apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    change completedSectors.wave n (highExteriorRead d F a i v) =ᵐ[volume]
      completedSectors.wave n (G (D v))
    filter_upwards [high_exterior_read_wave d F ha i n v, hG n (D v), hD n v] with k h h₁ h₂
    rw [h, h₁, h₂, high_exterior_read_shell_value d F ha i k, mul_comm, Complex.ofReal_mul, mul_smul]

/-- For every weighted amplitude the classical reading is the exact
product of the unsubtracted classical mass and activation values. -/
theorem high_exterior_read_value (d : Design c M) (F : Profiles) {a L : ℝ} (ha : 0 < a)
    (i : ℕ) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hfW : Amplitude (weightAmp (labelWeight 1) f)) :
    highExteriorReadSymbol c a (F.epsilon (d.windows.stage (scale i)))
      (fun t => newtonReading f L (scale i) (highExteriorReadLeg d F i t)) =
      movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c f)^2) *
        newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) f L := by
  let r := scale i
  let j := d.windows.stage r
  let ζ := trialOrderedExteriorTaper d.windows i
  let p (t : Fin 7) := newtonReading f L r (newtonActivationLeg c F j r ζ t)
  have hr : 0 < r := by unfold r scale; positivity
  have hfE := (QG.Scalar.Laboratory.newton_label_lower_amplitudes c hf hfW).1
  have hp : 0 ≤ p 2 :=
    newton_reading_nonneg f L hr (newtonActivationLeg_two_nonneg c F j r ζ)
  change movingOrderedWaitTaylorMassProfile c a (newtonReading f L r (fun k => c.hbar * ‖k‖)) *
    newtonGuardSymbol a (F.epsilon j) p =
      movingOrderedWaitTaylorMassProfile c a (L / r * normAmp (toEnergy c f)^2) *
        newtonActivationSymbol a (F.epsilon j) p
  rw [newton_reading_energy hfE hL, newtonGuardSymbol_eq_activation ha p hp]

end QG.Scalar.Fields
