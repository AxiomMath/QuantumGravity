import QG.Scalar.Laboratory.Communication.Offers.ScaledCentre

/-! Main and trial follows on their prescribed active intervals, using
the physical centre comparisons and the same packet position budget. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Compared Dials Forty Means Opening Pilot Program Step pilotShift terminal window)
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j n : ℕ} {ε t : ℝ} {tag : ℤ}
  {y : Means ι} {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {L : Pilot ι} {W : Dials A L}

/-- Every branch of a main opening in the tested physical row set
uses the pair of centre estimates on its exact active intervals. -/
theorem follows_of_physical_centre_estimates (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {C : Circle U.D (physicalS j) ε y g dates} (P : Trajectory C)
    (s : Program) (τ σ : State x.H) {o : Opening A} (E : Compared U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-(physicalS j)) (terminal s (physicalS j) n .second + window (physicalS j) n))
    (hStop : terminal s (physicalS j) n .second + window (physicalS j) n ≤ 4 * physicalS j)
    {V : Set (Op x.H)} (hRows : ∀ l f, E.row l f ∈ V)
    {L₀ η : ℝ} (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (hBudget : 2 * ENNReal.ofReal (η ^ 2) +
      ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤ ENNReal.ofReal (ε ^ 2))
    (hCentre : PhysicalCentreEstimates U P (.inl s) τ (fun i => pilotShift A y (σ.vec i)) V η) :
    follows U P s τ σ E := by
  have ht' : t ∈ Icc (-(physicalS j)) (4 * physicalS j) := ⟨ht.1, ht.2.trans hStop⟩
  apply follows_of_centred_columns U hB P s τ σ E ht hStop hL hBudget
  · intro a ha
    exact hCentre.pre a ⟨ha.1, ha.2.trans ht'.2⟩
  · intro l f a ha
    exact hCentre.post _ (hRows l f) t ht' a ⟨ht'.1.trans ha.1, ha.2.trans hStop⟩

variable {β : Type} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ} {o : Fresh A press}

/-- Every branch of a trial opening in the tested physical row set
obeys the same budget up to that trial's terminal date. -/
theorem trialFollows_of_physical_centre_estimates
    (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {C : Circle U.D (physicalS j) ε y g dates} (P : Trajectory C)
    (z : Check) (stop : ℝ) (τ σ : State x.H) (E : ComparedTrial U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-(physicalS j)) stop) (hStop : stop ≤ 4 * physicalS j)
    {V : Set (Op x.H)} (hRows : ∀ l f, E.row l f ∈ V)
    {L₀ η : ℝ} (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (hBudget : 2 * ENNReal.ofReal (η ^ 2) +
      ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤ ENNReal.ofReal (ε ^ 2))
    (hCentre : PhysicalCentreEstimates U P (.inr z) τ (fun i => pilotShift A y (σ.vec i)) V η) :
    trialFollows U P z stop τ σ E := by
  have ht' : t ∈ Icc (-(physicalS j)) (4 * physicalS j) := ⟨ht.1, ht.2.trans hStop⟩
  apply trialFollows_of_centred_columns U hB P z stop τ σ E ht hStop hL hBudget
  · intro a ha
    exact hCentre.pre a ⟨ha.1, ha.2.trans ht'.2⟩
  · intro l f a ha
    exact hCentre.post _ (hRows l f) t ht' a ⟨ht'.1.trans ha.1, ha.2.trans hStop⟩

end QG.Scalar.Measurements.Laboratory
