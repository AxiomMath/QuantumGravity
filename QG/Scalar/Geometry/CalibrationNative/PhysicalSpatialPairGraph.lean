import QG.Scalar.Geometry.CalibrationNative.PhysicalTranslatedMiddle

/-! Spatial L² assembly of the graph of a fibrewise bounded middle. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalSpatialPairGraph
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeTranslatedPairFit

variable {H : Hilbert} {hbar : ℝ}

/-- The graph of the physical number power almost everywhere on the
original spatial Lebesgue carrier, with a spatial L² output bound. -/
def spatialGraphBound (F : Fock H hbar) (m : ℕ) (u : SpatialL2 H) (C : ℝ) : Prop :=
  ∃ w : SpatialL2 H, (∀ᵐ y : Space3 ∂volume, Graph (F.number.power m) (u y) (w y)) ∧ ‖w‖ ≤ C

/-- Almost-everywhere graph witnesses with a common L² majorant assemble
into an L² graph witness. The bounded spectral cuts prove measurability. -/
theorem spatialGraphBound_of_ae (F : Fock H hbar) (m : ℕ)
    (u z : SpatialL2 H) {C : ℝ}
    (h : ∀ᵐ y : Space3 ∂volume, F.number.graphBound m (u y) (C * ‖z y‖)) :
    spatialGraphBound F m u (C * ‖z‖) := by
  classical
  let g (y : Space3) := if hy : F.number.graphBound m (u y) (C * ‖z y‖) then hy.choose else 0
  have hGraph : ∀ᵐ y : Space3 ∂volume, Graph (F.number.power m) (u y) (g y) :=
    h.mono fun y hy => by simpa only [g, dite_eq_left hy] using hy.choose_spec.1
  have hNorm : ∀ᵐ y : Space3 ∂volume, ‖g y‖ ≤ C * ‖z y‖ :=
    h.mono fun y hy => by simpa only [g, dite_eq_left hy] using hy.choose_spec.2
  have hLimit : ∀ᵐ y : Space3 ∂volume,
      Tendsto (fun k : ℕ => F.number.bounded (cut (powerSymbol m) k) (u y)) atTop (𝓝 (g y)) :=
    hGraph.mono fun y hy => (graphCuts F.number (powerMeas m) _ _).mp hy
  have hMeas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (F.number.bounded (cut (powerSymbol m) k)).continuous.comp_aestronglyMeasurable
        (Lp.memLp u).aestronglyMeasurable) hLimit
  have hLp := (Lp.memLp z).of_le_mul hMeas hNorm
  let w := hLp.toLp g
  have hW : w =ᵐ[volume] g := hLp.coeFn_toLp
  refine ⟨w, ?_, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  · filter_upwards [hGraph, hW] with y hy hwy
    rwa [hwy]
  · filter_upwards [hNorm, hW] with y hy hwy
    rwa [hwy]

/-- A bounded fibre action with a common pointwise graph price preserves
that price on the whole spatial L² graph. -/
theorem spatialGraphBound_apply (F : Fock H hbar) {m ℓ : ℕ}
    (T : SpatialL2 H →L[ℂ] SpatialL2 H) (M : Space3 → Op H)
    (hT : ∀ u : SpatialL2 H, T u =ᵐ[volume] fun y => M y (u y))
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ y v w, Graph (F.number.power (m + ℓ : ℕ)) v w →
      F.number.graphBound m (M y v) (C * ‖w‖))
    {u : SpatialL2 H} {D : ℝ} (hu : spatialGraphBound F (m + ℓ) u D) :
    spatialGraphBound F m (T u) (C * D) := by
  obtain ⟨z, hz, hNorm⟩ := hu
  have h : ∀ᵐ y : Space3 ∂volume, F.number.graphBound m (T u y) (C * ‖z y‖) := by
    filter_upwards [hz, hT u] with y hy hTy
    rw [hTy]
    exact hM y (u y) (z y) hy
  obtain ⟨w, hw, hW⟩ := spatialGraphBound_of_ae F m (T u) z h
  exact ⟨w, hw, hW.trans (mul_le_mul_of_nonneg_left hNorm hC)⟩

end QG.Scalar.Geometry.PhysicalSpatialPairGraph
