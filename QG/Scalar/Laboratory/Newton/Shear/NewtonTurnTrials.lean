import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Laboratory.NewtonDirect
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnWait

/-! All seven signed settings give positive loads at the common
strength, including the tensor and the two scalar references. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Witness Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- Substitute the fitted turn on the actual signed entrance of the
given background. The same position test and both colour maps serve
every setting throughout the product neighbourhood. -/
theorem newton_turn_trials_rows {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (localRows : FromRows c s visible first stage K H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage K Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (Hg i) near d)
    (growth : Tendsto stage atTop atTop)
    {A : Shear c} {a : ℝ} {O : ℕ → Op completedHilbert}
    {chart : Chart c} {e : Canonical.Evolution chart} {T : History → Tangent} {δ : ℝ}
    (paths : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonTurnPath s visible first stage K Hg near D
        A a O z (e.flow (energyData c z) t) t)) :
    NewtonTrialFits e T δ (fun z _ t =>
      NewtonBandWait A completedSectors (Z.regular (U₀.inverse.trans Ug)).map a O z
        (e.flow (energyData c z) t) t .joint) := by
  intro p q f E cal
  filter_upwards [paths p q f E cal] with y flight hα ht z h hz entrance
  have posLoad : y.1 • z ≠ 0 := smul_ne_zero hα.ne' (hz.ne_zero cal)
  exact newton_turn_wait_rows (U₀ := U₀) (Ug := Ug) rotation spectators
    localRows globalRows pos hC hB
    hidden raw rows localForm globalForm growth (flight hα ht z h hz entrance posLoad)

/-- Specialization to the band lifts of the common rows. -/
theorem newton_turn_trials {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (localRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (Hg i) near d)
    (growth : Tendsto stage atTop atTop)
    {A : Shear c} {a : ℝ} {O : ℕ → Op completedHilbert}
    {chart : Chart c} {e : Canonical.Evolution chart} {T : History → Tangent} {δ : ℝ}
    (paths : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonTurnPath s visible first stage (fun i => hiddenLift c (K i)) Hg near D
        A a O z (e.flow (energyData c z) t) t)) :
    NewtonTrialFits e T δ (fun z _ t =>
      NewtonBandWait A completedSectors (Z.regular (U₀.inverse.trans Ug)).map a O z
        (e.flow (energyData c z) t) t .joint) :=
  newton_turn_trials_rows (U₀ := U₀) (Ug := Ug) rotation
    (fun i => newton_ray_spectators_lift c visible (K i)) localRows globalRows pos hC hB
    hidden raw rows localForm globalForm growth paths

end QG.Scalar.Laboratory
