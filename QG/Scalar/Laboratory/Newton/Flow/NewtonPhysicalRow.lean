import QG.Scalar.Fields.Newton.Activation.NewtonActivationPlateau
import QG.Scalar.Laboratory.Newton.Flow.NewtonActiveCompact
import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyPlateau
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! The true signed value on a uniform neighbourhood of the reference
compact is the restriction of one function of the order-two phase. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace amplitude_norm_of_X)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The two edges are evaluated at exactly the same argument and with
the same saturation polynomial selected by the registered stage. -/
def newtonPhysicalMiddle (j : {j : ℕ // P.first ≤ j}) (u : ↥freeSpace) : ℝ :=
  newtonPlateauMiddle c a j (P.words j).saturation
    (newtonPhysicalEdge c a (P.start.trans j.property) (P.lower j j.property)
      (P.upper j j.property) (P.widths j j.property) u)

/-- The finite-scale Hamiltonian contribution of a single dyad. -/
def newtonPhysicalRow {L : ℝ} (hL : 0 < L) (i : ℕ) (u : ↥freeSpace) : ℝ :=
  if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    scale i / L * movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree u) ^ 2 *
      newtonPhysicalMiddle d P j (D u)
  else 0

private theorem physical_row_at {L : ℝ} (hL : 0 < L) {i : ℕ} {f : Amp} (hf : Amplitude f)
    (hy : X 2 (toEnergy c f))
    (h : movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c f)^2) ≠ 0 →
      let j := d.windows.stage (scale i)
      1 ≤ ℓ j ∧
      newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L = 1 ∧
      ∀ q : ℝ, q = 1 ∨ q = 2 →
        let z := newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (b j)) f L
        a/4 < z.2.2 ∧ a^2/8 < z.1^2 - z.2.1^2) :
    newtonSignedValue d P f L i = newtonPhysicalRow d P hL i (trialStrongPoint hy) := by
  by_cases hi : m ≤ i
  · rw [newtonSignedValue,newtonDyadValue,dite_eq_left hi,newtonPhysicalRow,dite_eq_left hi]
    simp only [newtonGramTerm,newtonGramValue,strongFree_weakNorm,weakNorm_physical]
    by_cases hMass : movingOrderedWaitTaylorMassProfile c a
        (L / scale i * normAmp (toEnergy c f)^2) = 0
    · simp only [hMass,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    obtain ⟨hWidth,hAct,hCopy⟩ := h hMass
    let j := d.windows.stage (scale i)
    have hj : P.first ≤ j := (P.onset i hi).choose
    have hr : 0 < scale i := by unfold scale; positivity
    have hEdge := newton_physical_shell c a (P.start.trans hj) (fun n => b n) ℓ
      (P.lower j hj) (P.upper j hj) hWidth hL hr hf hy
    rw [hAct, mul_one, newton_gram_plateau _ _ _ _ hCopy, newtonDyadWick, hEdge]
    rfl
  · rw [newtonSignedValue,newtonDyadValue,dite_eq_right hi,newtonPhysicalRow,dite_eq_right hi]

/-- The same radius works at all times of the compact family, for every
index, including vanishing mass factors and the two annular boundaries. -/
theorem newton_physical_row (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hc : IsCompact (ampLp '' Q)) (hFlux : ∀ p ∈ Q, ‖flux p‖ ≤ normAmp p ^ 2 / 4) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude f → ∀ hy : X 2 (toEnergy c f),
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/(4*(1+c.length^2)) →
      normAmp (toEnergy c f - p) ≤ ρ →
      ∀ i, newtonSignedValue d P f L i = newtonPhysicalRow d P hL i (trialStrongPoint hy) := by
  let valid (f : Amp) := X 2 (toEnergy c f) ∧
    xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/(4*(1+c.length^2))
  let ready (L : ℝ) (i : ℕ) (f : Amp) :=
    let j := d.windows.stage (scale i)
    1 ≤ ℓ j ∧
    newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L = 1 ∧
    ∀ q : ℝ, q = 1 ∨ q = 2 →
      let z := newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (b j)) f L
      a/4 < z.2.2 ∧ a^2/8 < z.1^2 - z.2.1^2
  have hβ : Tendsto (fun n => (b n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have ha := A.a_pos
  have hUniform := newton_active_compact (c := c) ha hQ hc (toEnergy c) valid ready
  suffices ∃ ρ > (0:ℝ), ∀ᶠ L in atTop, ∀ p ∈ Q, ∀ f : Amp, Amplitude (toEnergy c f) → valid f →
      normAmp (toEnergy c f - p) ≤ ρ → ∀ i, movingOrderedWaitTaylorMassProfile c a
        (L / scale i * normAmp (toEnergy c f) ^ 2) ≠ 0 → ready L i f by
    obtain ⟨ρ,hρ,run⟩ := this
    refine ⟨ρ,hρ,?_⟩
    filter_upwards [run] with L good hL p hp f hf hy hSmall hNear i
    exact physical_row_at d P hL hf hy
      (good p hp f (amplitude_norm_of_X hy).1 ⟨hy,hSmall⟩ hNear i)
  apply hUniform
  intro y hy L i f hL _ hi hE hv hY hMass s hs hI hRatio
  have hr (n : ℕ) : 0 < scale (i n) := by unfold scale; positivity
  have hj : Tendsto (fun n => d.windows.stage (scale (i n))) atTop atTop :=
    d.windows.unbounded.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).comp hi)
  have hAct := newton_activation_plateau d A.profiles ha hi hL hs hRatio
    (fun n => (hv n).1) (fun n => (hv n).2) hMass (hQ _ hy).1 (hQ _ hy).2 hY
  exact ((hℓ.comp hj).eventually_ge_atTop 1).and
    (hAct.and (newton_both_plateaux c A.profiles ha hj hβ hL hr hs hRatio hE (hQ _ hy).1
      hY hI.1 (hFlux y hy)))

end QG.Scalar.Laboratory
