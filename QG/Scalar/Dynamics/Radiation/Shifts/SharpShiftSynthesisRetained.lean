import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesis
import QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

/-! Shifted extraction and exact square sums on the original retained events. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private projection_sq_hasSum from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "A" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral A S
local notation "D" => responseRetainedEvent R order
local notation "row" => responseRetainedVector S C R₀ patch R order

/-- The exact retained rows on both sides of the maximal shifted graph. -/
theorem responseRetained_shifted_graph_sq (hF : x.F = S.fock c.hbar) {s p : ℝ} {v y : x.H.E}
    (hy : Graph ((impulseShiftedEnergy x.F.energy s).power p) v y) :
    (∀ i, Graph ((impulseShiftedEnergy x.F.energy s).power p) (row v i) (row y i)) ∧
      HasSum (fun i => ‖row y i‖^2)
        (‖x.F.energy.P (Ioi R) y - responseUncoveredVector S C R₀ patch R y‖^2) ∧
      (∑' i, ‖row y i‖^2) ≤ ‖y‖^2 := by
  refine ⟨?_, responseRetained_norm_sq_hasSum S C R₀ patch R order hF y, ?_⟩
  · intro i
    rw [hF] at hy ⊢
    exact response_shifted_spin_projection S A (responseRetainedEvent_measurable R order i) hy
  · have h := projection_sq_hasSum σ D (responseRetainedEvent_measurable R order)
      (responseRetainedEvent_apart R order) y
    change (∑' i, ‖(σ).P (D i) y‖^2) ≤ _
    rw [h.tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((A).contract S (MeasurableSet.iUnion (responseRetainedEvent_measurable R order)) y) 2

/-- The union of the original retained events at one of the three branch labels. -/
def responseRetainedBranchEvent (b : Fin 3) : Set (ℝ × (ResponseRetainedRow → Prop)) :=
  ⋃ z : ℕ × ℤ, D (b, z)

theorem responseRetainedBranchEvent_measurable (b : Fin 3) :
    MeasurableSet (responseRetainedBranchEvent R order b) :=
  MeasurableSet.iUnion fun z => responseRetainedEvent_measurable R order (b, z)

theorem responseRetainedBranchEvent_apart :
    Pairwise (fun b e => Disjoint (responseRetainedBranchEvent R order b)
      (responseRetainedBranchEvent R order e)) := by
  intro b e hbe
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hw
  obtain ⟨z', hz'⟩ := Set.mem_iUnion.mp hw'
  exact Set.disjoint_left.mp (responseRetainedEvent_apart R order
    (fun h : (b, z) = (e, z') => hbe (congrArg Prod.fst h))) hz hz'

/-- The three retained branch graphs are the projections of the same graph,
and their squared graph values add to the exact retained squared norm. -/
theorem responseRetainedBranch_shifted_graph_sq (hF : x.F = S.fock c.hbar)
    {s p : ℝ} {v y : x.H.E} (hy : Graph ((impulseShiftedEnergy x.F.energy s).power p) v y) :
    let B := fun b => (σ).P (responseRetainedBranchEvent R order b)
    (∀ b, Graph ((impulseShiftedEnergy x.F.energy s).power p) (B b v) (B b y)) ∧
      HasSum (fun b => ‖B b y‖^2)
        (‖x.F.energy.P (Ioi R) y - responseUncoveredVector S C R₀ patch R y‖^2) ∧
      (∑ b, ‖B b y‖^2) ≤ ‖y‖^2 := by
  intro B
  let E := responseRetainedBranchEvent R order
  have hE := responseRetainedBranchEvent_measurable R order
  have hUnion : (⋃ b, E b) = ⋃ i, D i := by
    ext w
    simp only [E, responseRetainedBranchEvent, Set.mem_iUnion, Prod.exists]
  have hSq := projection_sq_hasSum σ E hE (responseRetainedBranchEvent_apart R order) y
  have hVec := spectral_hasSum σ D (responseRetainedEvent_measurable R order)
    (responseRetainedEvent_apart R order) y
  have hTarget := hVec.unique (responseRetained_high_split S C R₀ patch R order hF y)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [hF] at hy ⊢
    exact response_shifted_spin_projection S A (hE b) hy
  · rwa [hUnion, hTarget] at hSq
  · have hFin : ‖(σ).P (⋃ b, E b) y‖^2 = ∑ b, ‖B b y‖^2 :=
      hSq.unique (hasSum_fintype _)
    rw [← hFin]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A).contract S (MeasurableSet.iUnion hE) y) 2

/-- At a fixed carrying index take the sum of ordinary dyads, then apply the
carrying spin projection. Its shifted graph value is the projection of the
sum of the corresponding graph values. -/
theorem responseCarrying_shifted_aggregate_before_lowering
    {X : Type} [MeasurableSpace X] (B : SpinShellObservable X) {U : Set X}
    (hU : MeasurableSet U) (hF : x.F = S.fock c.hbar) (j : ℕ)
    {s p : ℝ} {v y : x.H.E} (hy : Graph ((impulseShiftedEnergy x.F.energy s).power p) v y) :
    let P := (B.spectral S).P U
    let a := ∑' d : ℤ, row v (2, j, d)
    let z := ∑' d : ℤ, row y (2, j, d)
    Graph ((impulseShiftedEnergy x.F.energy s).power p) (P a) (P z) ∧
      ‖P a‖^2 ≤ ∑' d : ℤ, ‖row v (2, j, d)‖^2 ∧
      ‖P z‖^2 ≤ ∑' d : ℤ, ‖row y (2, j, d)‖^2 := by
  intro P a z
  have hV := responseCarrying_hasSum S C R₀ patch R order v j
  have hY := responseCarrying_hasSum S C R₀ patch R order y j
  have hD : MeasurableSet (⋃ d : ℤ, D (2, j, d)) :=
    MeasurableSet.iUnion fun d => responseRetainedEvent_measurable R order (2, j, d)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [a, z]
    rw [hV.tsum_eq, hY.tsum_eq, hF]
    rw [hF] at hy
    exact response_shifted_spin_projection S B hU (response_shifted_spin_projection S A hD hy)
  · rw [(responseCarrying_norm_sq_hasSum S C R₀ patch R order v j).tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.contract S hU a) 2
  · rw [(responseCarrying_norm_sq_hasSum S C R₀ patch R order y j).tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.contract S hU z) 2

end QG.Scalar.Dynamics.Radiation
