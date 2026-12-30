import QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph
import QG.Scalar.Fields.Newton.Activation.NewtonGuardExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonMassExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonJetMultiply

/-! The mass and physical strong guard in the signed Einstein row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay QG.Spectral

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A change of the bounded factor controlled by the fourth-order error
on the displaced core preserves the three columns and the first variation. -/
theorem NewtonSignedJet.approx {H : Hilbert} {S : Sectors H} {c : Constants}
    {L C B A : ℝ} {f : Amp} {T Y : Op H} {t : Amp → ℝ}
    (h : NewtonSignedJet S c L f T t C) (hY : ‖Y‖ ≤ B) (hA : 0 ≤ A)
    (hError : let J := S.jointEnergy c.hbar 1
      let V := (S.displacement (L • f)).trans (S.scaling L)
      ∀ v : movingEnergyCore J, ‖Y (V v.val) - T (V v.val)‖ ≤
        A * (L⁻¹ ^ 4 * ‖movingCorePower J 128 v‖)) :
    NewtonSignedJet S c L f Y t (max B (C + A)) := by
  have hIncrease : C ≤ max B (C + A) :=
    (le_add_of_nonneg_right hA).trans (le_max_right _ _)
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  have big := bound.mono hIncrease
  refine ⟨D, U, Q, Z, ⟨hY.trans (le_max_left _ _), big.scalar,
    big.linear, big.quadratic, big.cubic, ?_⟩, line.mono hIncrease,
    fun v => (im v).trans (mul_le_mul_of_nonneg_right hIncrease (sq_nonneg _))⟩
  intro v
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hError v) (bound.error v)).trans ?_)
  rw [add_comm, ← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The price function is fixed before the windows. On each near dyad the
physical product, including both sharp carrier tests, has the expansion
of the mass and seven smooth readings. The stage cap eventually covers
every fixed bound on the scale ratio and on the order-322 label. -/
theorem newton_exterior_expansion (c : Constants) (F : Profiles) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
      ∀ {M : UpperMesh} (d : Design c M) (start : ℝ) {Q : Set Amp},
      (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' Q) →
      ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ i : ℕ, let j := d.windows.stage (scale i)
        L ≤ (j + 1 : ℝ) * scale i → normAmp (weightAmp (labelWeight 322) f) ≤ j + 1 →
        L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
        let G := movingOrderedWait_strongGuard completedSectors d F a start i
          (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i)
        let D : Op completedHilbert := movingOrderedWaitMassGate (RadialRegistration.base c) i (c.mass*a/16)
          (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
          movingOrderedWaitHardCapProfile
        NewtonSignedJet completedSectors c L f (D * G)
          (fun z => movingOrderedWaitTaylorMassProfile c a
            (L / scale i * normAmp (toEnergy c z)^2) *
              newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) z L) (C j) := by
  choose B hB mass using fun j : ℕ => newton_mass_expansion c ha
    (by positivity : (0 : ℝ) < j + 1) (j + 1)
  choose A hA guard using fun j : ℕ => newton_guard_expansion c F j ha
    (by positivity : (0 : ℝ) < j + 1) (j + 1)
  let K := newtonJetFactor completedSectors c
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 32).trans (newtonJetFactor_ge _ _)
  refine ⟨fun j => max (2 / a) (K * B j * A j + 1), fun j => ?_, ?_⟩
  · have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK (hB j)) (hA j)
    exact (h.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)
  intro M d start Q hQ hc
  let x := RadialRegistration.base c
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  obtain ⟨ρ,hρ,switch⟩ := newton_activation_graph (x := x) d F ha start S rfl hQ hc
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [switch,eventually_ge_atTop (1 : ℝ)] with L changeGuard hL
  intro p hp f he hClose hf hw h₁₇ i j hScale hCap hNear G D
  have taper := trialOrderedExteriorTaper_measurable d.windows i
  have hCut : Measurable (fun _ : Space3 => (0 : ℝ)) := measurable_const
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ le_rfl hCut).2.1
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm S d F a start i _ taper
  have product := (mass j i hL hScale hf hw he hCap hNear).mul
    (guard j d i rfl hL hScale hf hw he hCap hNear) hL
  refine product.approx ((norm_mul_le D G).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hG).trans hD)) zero_le_one ?_
  intro J' V v
  rw [one_mul]
  let u := newtonJointToFree S c v
  have hz : Graph ((S.fock c.hbar).energy.power 16) v.val
      (movingCorePower (S.fock c.hbar).energy 16 u) := by
    exact movingCorePower_graph (S.fock c.hbar).energy 16 u
  have err := (changeGuard p hp he hClose hf hw h₁₇ hz i taper hσ le_rfl hCut).1
  obtain ⟨w, hw', hwN⟩ := powerMono hJ
    (by norm_num : ((16 : ℕ) : ℝ) ≤ (128 : ℕ)) (movingCorePower_graph J 128 v)
  rw [← graphUnique (movingCorePower_graph J 16 v) hw'] at hwN
  have hL₀ := zero_lt_one.trans_le hL
  have hPow : (L^9)⁻¹ ≤ L⁻¹ ^ 4 := by
    rw [inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hL (by decide))
  exact err.trans (mul_le_mul hPow ((newton_joint_to_free_power S c 16 v).trans hwN)
    (norm_nonneg _) (by positivity))

end QG.Scalar.Fields
