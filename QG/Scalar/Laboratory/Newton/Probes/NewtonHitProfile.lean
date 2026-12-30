import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAccurate

/-! Choose the distances before the scale, energy coordinate, partial
time, and joint input. Any later enlargement works on the same rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W} {D : Bool → NewtonLocalGroup c}
    {visible : ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert}

/-- At a given dyad the selected projection may depend on the count,
incident detector, colour and partial time. Its three output estimates
hold on the entire meeting energy range. -/
def NewtonHitPrepared (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (D : Bool → NewtonLocalGroup c)
    (G : Set (Op completedHilbert)) (j : ℕ) (near : Op completedHilbert) : Prop :=
  ∀ n ∈ {n : ℕ | 16 ≤ n ∧ n+1 ≤ ⌊(r j)^5⌋₊}, ∀ i : Bool,
    ∀ P ∈ G, ∀ t : ℝ, |t| ≤ c.hbar⁻¹ →
      let A := newtonHitPath D i P t
      let δ := ((r j)^10)⁻¹
      ∃ R, IsStarProjection R ∧ Commute R (newtonHitQ n) ∧
        ‖(1-R) * (newtonHitQ n * A * newtonHitQ n)‖ ≤ 2*δ ∧
        NewtonHitAccurate c s visible stage (K i) (D i) j n R near δ

/-- The finite choices of total cut and selected ranges at a fixed
dyad give a single distance floor even for the continuum of partial
times and energy placements. -/
theorem newton_hit_profile (rot : NewtonLocalRotation Z D)
    (g : Bump) (s : Schedule) (stage : ℕ → ℕ)
    {B : ℝ} (hidden : ∀ i, Hidden c visible (K i) B)
    (acts : ∀ i l, visible ≤ l → ∀ m, ActsOnHidden c (outerHiddenBand_measurable c l) m (K i m l))
    {G : ℕ → Set (Op completedHilbert)}
    (hG : ∀ j, (G j).Finite ∧ ∀ P ∈ G j, IsStarProjection P ∧
      P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
      ∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space → ∀ᶠ j : ℕ in atTop,
      NewtonHitPrepared c s visible stage K D (G j) j (nearTest c g space j) := by
  have ready : ∀ᶠ j : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
      NewtonHitPrepared c s visible stage K D (G j) j
        (nearbyLift c (nearBand_measurable c j) g u) := by
    have rows := eventually_all.mpr fun i => newton_hit_accurate g s stage (hidden i) (acts i)
    filter_upwards [newton_hit_paths rot 10 16, rows] with j paths dist
    have counts : {n : ℕ | 16 ≤ n ∧ n+1 ≤ ⌊(r j)^5⌋₊}.Finite :=
      (finite_Iic ⌊(r j)^5⌋₊).subset (fun _ hn => Nat.le_of_succ_le hn.2)
    unfold NewtonHitPrepared
    apply (eventually_all_finite counts).mpr
    intro n hn
    apply eventually_all.mpr
    intro i
    obtain ⟨V,S,hV,hD,fin,selected,close⟩ := paths n hn.1 hn.2 (G j) (hG j).1 (hG j).2 i
    have hδ : 0 < ((r j)^10)⁻¹ := by unfold r; positivity
    filter_upwards [(eventually_all_finite fin).mpr fun R hR =>
      dist i n hn.1 hn.2 _ hV hD R (selected R hR) _ hδ] with u all P hP t ht A δ
    obtain ⟨R,hR,hClose⟩ := close P hP t ht _ (Or.inl rfl)
    exact ⟨R,(selected R hR).project,(selected R hR).count n,hClose,all R hR⟩
  obtain ⟨j₁,start⟩ := eventually_atTop.mp ready
  choose space₀ later using fun j => eventually_atTop.mp (start (max j j₁) (le_max_right _ _))
  refine ⟨space₀,fun space h => ?_⟩
  filter_upwards [eventually_ge_atTop j₁] with j hj
  have hu := later j (space j) (h j)
  rw [max_eq_left hj] at hu
  exact hu

end QG.Scalar.Laboratory
