import QG.Scalar.Fields.Newton.Activation.ShortActivationGraph
import QG.Scalar.Fields.Newton.Activation.ShortGuardExpansion
import QG.Scalar.Fields.Newton.Activation.ShortMassExpansion
import QG.Scalar.Fields.Newton.Activation.ShortJetProduct
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore

/-! The mass and physical strong guard in the signed Einstein row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay QG.Spectral

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The price function is fixed before the windows. On each near dyad the
physical product, including both sharp carrier tests, has the expansion
of the mass and seven smooth readings. The stage cap eventually covers
every fixed bound on the scale ratio and on the required label. -/
theorem short_exterior_expansion (q : ℕ) (c : Constants) (F : Profiles) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
      ∀ {M : UpperMesh} (d : Design c M) (start : ℝ) {Q : Set Amp},
      (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' Q) →
      ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (4*(q+2+4)+1)) f) ≤ L^(1/4 : ℝ) →
        ∀ i : ℕ, let j := d.windows.stage (scale i)
        L ≤ (j + 1 : ℝ) * scale i → normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j + 1 →
        L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
        let G := movingOrderedWait_strongGuard completedSectors d F a start i
          (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i)
        let D : Op completedHilbert := movingOrderedWaitMassGate (RadialRegistration.base c) i (c.mass*a/16)
          (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
          movingOrderedWaitHardCapProfile
        ShortJets q completedSectors c L f (D * G)
          (fun z => movingOrderedWaitTaylorMassProfile c a
            (L / scale i * normAmp (toEnergy c z)^2) *
              newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) z L) (C j) := by
  choose B _ mass using fun j : ℕ => short_mass_expansion c q ha
    (by positivity : (0 : ℝ) < j + 1) (j + 1)
  choose A _ guard using fun j : ℕ => short_guard_expansion c q F j ha
    (by positivity : (0 : ℝ) < j + 1) (j + 1)
  let T (j : ℕ) := 5 * B j * A j
  refine ⟨fun j => max 1 (1 + (2/a + T j) + T j), fun _ => le_max_left _ _, ?_⟩
  intro M d start Q hQ hc
  let x := RadialRegistration.base c
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  obtain ⟨ρ,hρ,switch⟩ := short_activation_graph (x := x) q d F ha start S rfl hQ hc
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [switch,eventually_ge_atTop (1 : ℝ)] with L changeGuard hL
  intro p hp f he hClose hf hw hTop i j hScale hCap hNear G D
  have taper := trialOrderedExteriorTaper_measurable d.windows i
  have hCut : Measurable (fun _ : Space3 => (0 : ℝ)) := measurable_const
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ le_rfl hCut).2.1
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm S d F a start i _ taper
  have product := (mass j i hL hScale hf hw he hCap hNear).mul
    (guard j d i rfl hL hScale hf hw he hCap hNear)
  refine ShortJets.mono (product.approx ((norm_mul_le D G).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hG).trans hD)) zero_le_one ?_) (le_max_right _ _)
  intro J' V v
  rw [one_mul]
  let n := 4*(q+2+4)
  let u := newtonJointToFree S c v
  have hz : Graph ((S.fock c.hbar).energy.power n) v.val
      (movingCorePower (S.fock c.hbar).energy n u) := by
    exact movingCorePower_graph (S.fock c.hbar).energy n u
  have err := (changeGuard p hp he hClose hf hw hTop hz i taper hσ le_rfl hCut).1
  have hn : n ≤ 32*(q+1) := by unfold n; omega
  obtain ⟨w, hw', hwN⟩ := powerMono hJ (Nat.cast_le.mpr hn)
    (movingCorePower_graph J (32*(q+1)) v)
  rw [← graphUnique (movingCorePower_graph J n v) hw'] at hwN
  rw [shortWeight, inv_pow]
  exact err.trans (mul_le_mul_of_nonneg_left ((newton_joint_to_free_power S c n v).trans hwN)
    (by positivity))

end QG.Scalar.Fields
