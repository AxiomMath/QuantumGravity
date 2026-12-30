import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardColour

/-! One frequency threshold works for both installed Newton fields and
for each truth value of the exterior TT event. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering QG.Canonical.BodyPlacement
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
open private impulseHardGroup_equiv from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private colour_hardGroup_radial colour_tt_radial
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
open private shell_subtraction_signed_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtraction
open private shell_hard_colour_radial from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardColour

def shellSubtractionActiveFrequency (c : Constants) : ℝ := max 1 (6 * c.length)

private theorem shell_subtraction_annulus_frequency (c : Constants) {s ℓ : ℝ} (hs : 1 ≤ s) :
    {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} ⊆ {k | frequency c k ≤ 6*c.length} := by
  intro k hk
  have hUpper : 6 / s ≤ (6 : ℝ) := div_le_self (by norm_num) hs
  calc
    frequency c k ≤ c.length * 6 :=
      mul_le_mul_of_nonneg_left (hk.2.trans hUpper) (Real.sqrt_nonneg _)
    _ = 6 * c.length := mul_comm _ _

private theorem shell_subtraction_hard_cover {c : Constants} {T : ℝ} {V : Set Space3}
    (hV : V ⊆ {p | frequency c p ≤ T})
    {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n)
    (hActive : ∀ i, k (e (.inr i)) ∈ V) :
    ∀ i, T < frequency c (k i) →
      ∃ j, (Function.Embedding.inl.trans e.toEmbedding : Fin a ↪ Fin n) j = i := by
  intro i hi
  cases h : e.symm i with
  | inl a => exact ⟨a, (congrArg e h).symm.trans (e.apply_symm_apply i)⟩
  | inr b =>
    have he : e (.inr b) = i := (congrArg e h).symm.trans (e.apply_symm_apply i)
    exact (not_le_of_gt hi (he ▸ hV (hActive b))).elim

private theorem shell_subtraction_hard_group_ignores {c : Constants} {T : ℝ}
    {V : Set Space3} (hV : V ⊆ {k | frequency c k ≤ T}) :
    (impulseHardGroupObservable c T).ignoresActive V := by
  intro n a b e k σ _ hIn
  let j : Fin a ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  exact propext (impulseHardGroup_equiv c T j k σ (shell_subtraction_hard_cover hV e k hIn))

private theorem shell_subtraction_hard_energy_ignores {c : Constants} {T : ℝ}
    {V : Set Space3} (hV : V ⊆ {k | frequency c k ≤ T}) :
    (shellHardEnergyObservable c T).ignoresActive V := by
  intro n a b e k σ _ hIn
  let j : Fin a ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  exact shell_hard_energy_equiv c T j k (shell_subtraction_hard_cover hV e k hIn)

/-- The selected hidden, raw, and near rows preserve any exterior
observable with the common orthogonal and active-support invariances. -/
theorem shell_subtraction_newton_exterior_events (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool)
      {X : Type} [MeasurableSpace X] (O : SpinShellObservable X),
    colourOrthogonalSpecies O →
    (∀ {V : Set Space3}, V ⊆ {k | frequency c k ≤ shellSubtractionActiveFrequency c} →
      O.ignoresActive V) →
    ShellSubtractionRowEvents c visible first (fun j => W.stage (r j))
      Y.K (Y.A t) (nearTest c g dist) O := by
  filter_upwards [newton_hidden_series c] with visible hidden
  intro N j₀ first ε Ec δ a W cube Z Y g dist t X _ O hOrth hExterior
  have hK : ∀ j ≥ visible, ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c j) n (Y.K b n j) :=
    fun j hj b => hidden Y.windows b (Y.common b) j hj
  let H := shellSubtractionActiveFrequency c
  have hOne : 1 ≤ H := le_max_left _ _
  have hLength : 6*c.length ≤ H := le_max_right _ _
  refine shell_subtraction_newton_rows_event Y g dist t O hOrth ?_ hK ?_ ?_
  · intro j _
    exact hExterior fun k hk => (shell_subtraction_hidden_frequency c j hk).trans hOne
  · intro j _
    exact hExterior fun k hk => (shell_subtraction_near_frequency c j hk).trans hOne
  · intro j _ _ i _
    have hs : 1 ≤ r (Z.window.d+i) := one_le_pow₀ (by norm_num)
    intro n a b e k σ hOut hIn
    exact hExterior (fun p hp => (shell_subtraction_annulus_frequency c
      (ℓ := wickVertexDyadicStageLength (Z.window.J i)) hs hp).trans hLength) e k σ hOut hIn

/-- The same selected local and global rows obey the exterior shell
events once the hidden floor has reached the physical cutoff. -/
theorem shell_subtraction_newton_active_events (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool),
    let E := fun {X : Type} [MeasurableSpace X] (O : SpinShellObservable X) =>
      ShellSubtractionRowEvents c visible first (fun j => W.stage (r j))
        Y.K (Y.A t) (nearTest c g dist) O
    (∀ T ≥ shellSubtractionActiveFrequency c,
      E (impulseHardGroupObservable c T) ∧ E (shellHardEnergyObservable c T)) ∧
    (∀ {I : Set ℝ} (hI : MeasurableSet I), I ⊆ Ioi (shellSubtractionActiveFrequency c) →
      E (impulseMaxTTObservable c I hI)) := by
  filter_upwards [shell_subtraction_newton_exterior_events c] with visible hExterior
  intro N j₀ first ε Ec δ a W cube Z Y g dist t E
  let H := shellSubtractionActiveFrequency c
  have make {X : Type} [MeasurableSpace X] (O : SpinShellObservable X) (hRad : colourRadialSpecies O)
      (hO : ∀ {V : Set Space3}, V ⊆ {k | frequency c k ≤ H} → O.ignoresActive V) : E O :=
    hExterior (first := first) Y g dist t O (colourRadialSpecies.orthogonal hRad) hO
  constructor
  · intro T hT
    exact ⟨make _ (colour_hardGroup_radial c T) (fun hV =>
      shell_subtraction_hard_group_ignores (fun k hk => (hV hk).trans hT)),
      make _ (shell_hard_colour_radial c T) (fun hV =>
        shell_subtraction_hard_energy_ignores (fun k hk => (hV hk).trans hT))⟩
  · intro I hI hAbove
    exact make _ (colour_tt_radial c hI) (fun hV =>
      impulseMaxTT_ignoresActive hI (fun _ hk _ he => (hV hk).trans_lt (hAbove he)))

/-- The hard observables at the thresholds used by the reached-shell
estimate are eventually exterior for both selected fields. -/
theorem shell_subtraction_newton_reached_events (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool),
    let E := fun {X : Type} [MeasurableSpace X] (O : SpinShellObservable X) =>
      ShellSubtractionRowEvents c visible first (fun j => W.stage (r j))
        Y.K (Y.A t) (nearTest c g dist) O
    (∀ {C₀ : ℝ}, 0 < C₀ → ∀ᶠ d : ℝ in atTop,
      E (impulseHardGroupObservable c (impulseHardThreshold C₀ d)) ∧
      E (shellHardEnergyObservable c (impulseHardThreshold C₀ d))) ∧
    (∀ {I : Set ℝ} (hI : MeasurableSet I), I ⊆ Ioi (shellSubtractionActiveFrequency c) →
      E (impulseMaxTTObservable c I hI)) := by
  filter_upwards [shell_subtraction_newton_active_events c] with visible hEvents
  intro N j₀ first ε Ec δ a W cube Z Y g dist t E
  obtain ⟨hHard, hTT⟩ := hEvents (first := first) Y g dist t
  refine ⟨?_, hTT⟩
  intro C₀ hC₀
  filter_upwards [eventually_ge_atTop (shellSubtractionActiveFrequency c * (40*C₀))] with d hd
  exact hHard _ ((le_div_iff₀ (by positivity : 0 < 40*C₀)).2 hd)

/-- The exact exterior TT truth value persists before the final energy
mask in both signs of the subtraction on either selected field. -/
theorem shell_subtraction_newton_signed_tt (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a B : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool)
      (s : Schedule) {T : Bool → ℕ → Op completedHilbert}
      {V : Unitary completedHilbert completedHilbert},
    FromRows c s visible first (fun j => W.stage (r j))
      Y.K (Y.A t) (nearTest c g dist) T 1 B V →
    0 < B → ∀ {I : Set ℝ} (_hI : MeasurableSet I), I ⊆ Ioi (shellSubtractionActiveFrequency c) →
      ∀ (sign : Bool) (v : completedHilbert.E) (p : Prop),
        Supported (base c) v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
        Supported (base c) ((if sign then V else V.symm) v)
          (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
  filter_upwards [shell_subtraction_newton_active_events c] with visible hEvents
  intro N j₀ first ε Ec δ a B W cube Z Y g dist t s T V hRows hB I hI hAbove sign v p hv
  have hTT := (hEvents (first := first) Y g dist t).2 hI hAbove
  exact shell_colour_spin_support (x := base c) (impulseMaxTTObservable c I hI) p
    (if sign then V else V.symm) v
    (fun hF => shell_subtraction_signed_event hRows hB hTT sign hF) hv

end QG.Scalar.Dynamics.Radiation
