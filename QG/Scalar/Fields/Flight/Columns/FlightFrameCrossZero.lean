import QG.Scalar.Fields.Flight.Columns.FlightFrameSchur
import QG.Scalar.Fields.Flight.Columns.FlightFrameRateHessian
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphRoots

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ (Config × Option Axis)

private theorem free_column_support (s : Bool) (l : ℝ) (r : Index) (j : Component)
    (h : flightFrameFreeColumn s l r j ≠ 0) :
    r = .inl j ∨ ∃ o : Option Axis, r = .inr (.inl j,o) := by
  rcases r with i | ⟨i,o⟩
  · have hi : i = j := by
      by_contra hn
      exact h (by simp [flightFrameFreeColumn, hn])
    exact Or.inl (congrArg Sum.inl hi)
  · rcases i with i | i
    · have hi : i = j := by
        by_contra hn
        apply h
        cases o <;> simp [flightFrameFreeColumn, hn]
      subst i
      exact Or.inr ⟨o,rfl⟩
    · exact (h (by cases o <;> rfl)).elim

private theorem scalar_value_slot_zero (c : Constants) :
    flightFrameJetSlot c (.inr (.inl sc,none)) = 0 := by
  rw [flightFrameJetSlot, flight_frame_free_jet]
  apply Prod.ext
  · simp [DensityValues.coords, tt, sc]
    rfl
  · funext q
    rcases q with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> simp [DensityRates.entry]

private theorem scalar_tensor_rate_pair_zero (c : Constants) (H : DensityValues)
    (v : ℝ) (g : Axis → ℝ) (G : Axis → Axis → Axis → ℝ) (P : Mat3) :
    let S : DensityRates := ⟨0,0,v,g,0,0⟩
    let T : DensityRates := ⟨G,P,0,0,0,0⟩
    densityRatePair c H S T = 0 ∧ densityRatePair c H T S = 0 := by
  dsimp only
  constructor <;> simp [densityRatePair, connectionOfRates, connectionPair,
    connFlux, metricLieOfRates, dot3]

private theorem free_rate_jet (c : Constants) (v : Component → ℝ) (g : Axis → Component → ℝ) :
    flightFrameFreeJet c (0,v,g) =
      (0,(⟨fun k i j => c.kappa * g k (tt i j), Matrix.of fun i j => v (tt i j) / c.kappa,
        v sc, fun k => g k sc,0,0⟩ : DensityRates).entry) := by
  rw [flight_frame_free_jet]
  refine Prod.ext ?_ rfl
  simp [DensityValues.coords]
  rfl

private theorem free_cross_hessian (c : Constants) (H : DensityValues) (h : 0 < H.metric.det)
    (A : DensityRates) {v w : Component → ℝ} {g q : Axis → Component → ℝ}
    (hv : ∀ i j, v (tt i j) = 0) (hg : ∀ k i j, g k (tt i j) = 0)
    (hw : w sc = 0) (hq : ∀ k, q k sc = 0) :
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
      (flightFrameFreeJet c (0,w,q)) (flightFrameFreeJet c (0,v,g)) = 0 := by
  let S : DensityRates := ⟨0,0,v sc,fun k => g k sc,0,0⟩
  let T : DensityRates := ⟨fun k i j => c.kappa * q k (tt i j),
    Matrix.of fun i j => w (tt i j) / c.kappa,0,0,0,0⟩
  have hS : flightFrameFreeJet c (0,v,g) = (0,S.entry) := by
    have hG : (fun k i j => c.kappa * g k (tt i j)) = 0 := by
      funext k i j
      simp [hg]
    have hP : (Matrix.of fun i j => v (tt i j) / c.kappa) = 0 := by
      ext i j
      simp [hv]
    rw [free_rate_jet, hG, hP]
  have hT : flightFrameFreeJet c (0,w,q) = (0,T.entry) := by
    rw [free_rate_jet, hw, funext hq]
    rfl
  rw [hS, hT, flight_frame_rate_hessian c h A]
  obtain ⟨hLeft,hRight⟩ := scalar_tensor_rate_pair_zero c H (v sc) (fun k => g k sc)
    (fun k i j => c.kappa * q k (tt i j)) (Matrix.of fun i j => w (tt i j) / c.kappa)
  change densityRatePair c H T S + densityRatePair c H S T = 0
  rw [hRight, hLeft, add_zero]

theorem flight_frame_cross_zero (c : Constants) (z : Space3 → Jet) (x : Space3)
    (H : DensityValues) (hψ : 0 < flightFrameRoot H)
    (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (hz : z x = (H.coords,A.entry))
    (s b : Bool) (l : ℝ) {j : Component} (hj : j ≠ sc) (r a : Index)
    (hr : flightFrameFreeColumn s l r sc ≠ 0)
    (ha : flightFrameFreeColumn b l a j ≠ 0)
    (hw : ¬(flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1)) :
    flightFrameJetEntry c z r a x = 0 := by
  have hDet := flight_frame_jet_det ⟨flightFrameRoot H,hψ,hH⟩
  rcases free_column_support s l r sc hr with (rfl | ⟨_ | p,rfl⟩)
  · rcases free_column_support b l a j ha with (rfl | ⟨_ | q,rfl⟩)
    · rw [flightFrameJetEntry, hz, flightFrameJetSlot, flightFrameJetSlot]
      apply free_cross_hessian c H hDet A
      · intro i k
        simp [tt, sc]
      · simp
      · simp [Pi.single_eq_of_ne hj.symm]
      · simp
    · exact (hw ⟨rfl,rfl⟩).elim
    · rw [flightFrameJetEntry, hz, flightFrameJetSlot, flightFrameJetSlot]
      apply free_cross_hessian c H hDet A
      · intro i k
        simp [tt, sc]
      · simp
      · simp
      · intro k
        by_cases hk : k = q <;> simp [hk, hj.symm]
  · simp only [flightFrameJetEntry, scalar_value_slot_zero, map_zero]
  · rcases free_column_support b l a j ha with (rfl | ⟨_ | q,rfl⟩)
    · rw [flightFrameJetEntry, hz, flightFrameJetSlot, flightFrameJetSlot]
      apply free_cross_hessian c H hDet A
      · simp
      · intro k i j
        by_cases hk : k = p <;> simp [hk, tt, sc]
      · simp [Pi.single_eq_of_ne hj.symm]
      · simp
    · exact (hw ⟨rfl,rfl⟩).elim
    · rw [flightFrameJetEntry, hz, flightFrameJetSlot, flightFrameJetSlot]
      apply free_cross_hessian c H hDet A
      · simp
      · intro k i j
        by_cases hk : k = p <;> simp [hk, tt, sc]
      · simp
      · intro k
        by_cases hk : k = q <;> simp [hk, hj.symm]

end QG.Scalar.Fields
