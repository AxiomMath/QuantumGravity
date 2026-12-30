import QG.Scalar.BlackHoles.Binding.Vacancies.BindingBandGraph
import QG.Spectral.Transport

/-! The physical fixed-band comparison in the original Fock coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Binding.BindingTrueGraph

variable {c : Constants} (x : Realized c)

/-- The true energy and ordinary Fock energy have the same spectral
resolution after applying the actual energy identification. -/
theorem energyTransport :
    Transported x.D.energy x.F.energy x.energyMap := by
  intro U hU v
  rw [x.C.energy U hU, x.F.totalEnergy U hU]
  exact x.Q.charges _ (measurable_fst hU) v

/-- The normalized transport includes equality of the maximal graph domains. -/
theorem normalizedTransport :
    Transported (normalizedTrueEnergy x) (normalizedOrdinaryKinetic x) x.energyMap := by
  intro U hU v
  let V := (fun e : ℝ => c.mass⁻¹ * e) ⁻¹' U
  change x.energyMap (x.D.energy.P V v) = x.F.energy.P V (x.energyMap v)
  exact energyTransport x V ((measurable_const.mul measurable_id) hU) v

theorem normalizedGraph (v z : x.H.E) :
    Graph (normalizedTrueEnergy x).operator v z ↔
      Graph (normalizedOrdinaryKinetic x).operator (x.energyMap v) (x.energyMap z) :=
  transportGraph (normalizedTransport x) freqMeas v z

/-- Ordinary one-generator graph defect on the exact image of the fixed
compressed band. This comparison retains the same operator domain and the
same rapid order as the physical contract. -/
def OrdinaryDefect (fixed : Op x.H) (compressed : Spectrum x.H) (V : Op x.H)
    (T : Unitary x.H x.H) : Prop :=
  ∀ N > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ v z : x.H.E,
    fixed v = v → compressed.P (Icc (m / 2) (2 * m)) v = v →
    (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull (m / 2) (2 * m)) (V v) = V v →
    Graph (normalizedOrdinaryKinetic x).operator (V v) z →
    ∃ y, Graph (normalizedOrdinaryKinetic x).operator (T (V v)) y ∧
      ‖y - T z‖ ≤ C * m ^ (-N) * ‖V v‖

/-- The registered kinetic estimate can be verified wholly in Fock
coordinates, with the same constants and every superposition. -/
theorem rapid_iff (fixed : Op x.H) (compressed : Spectrum x.H) (V : Op x.H)
    (W : Unitary x.H x.H) :
    RapidInstalledKineticGraph x fixed compressed V W ↔
      OrdinaryDefect x fixed compressed V (W.trans x.energyMap) := by
  constructor
  · intro h N hN
    obtain ⟨C, hC, h⟩ := h N hN
    refine ⟨C, hC, h.mono fun m h v z hv hc hb hz => ?_⟩
    obtain ⟨y, hy, hyb⟩ := h v z hv hc hb hz
    refine ⟨x.energyMap y, (normalizedGraph x _ _).mp hy, ?_⟩
    change ‖x.energyMap y - x.energyMap (W z)‖ ≤ _
    rwa [← map_sub, x.energyMap.norm_map]
  · intro h N hN
    obtain ⟨C, hC, h⟩ := h N hN
    refine ⟨C, hC, h.mono fun m h v z hv hc hb hz => ?_⟩
    obtain ⟨y, hy, hyb⟩ := h v z hv hc hb hz
    refine ⟨x.energyMap.symm y, (normalizedGraph x _ _).mpr ?_, ?_⟩
    · rw [x.energyMap.apply_symm_apply]
      exact hy
    · change ‖y - x.energyMap (W z)‖ ≤ _ at hyb
      rw [← x.energyMap.norm_map (x.energyMap.symm y - W z), map_sub, x.energyMap.apply_symm_apply]
      exact hyb

/-- On the fixed binding route the particle unitary cancels exactly.
The outstanding ordinary defect concerns placement, regularization and
the radial map, in that order. -/
theorem rapid_factors_iff (f : Factors x)
    (hMap : x.energyMap = f.particle.symm.trans f.radial)
    (fixed : Op x.H) (compressed : Spectrum x.H) (V : Op x.H) :
    RapidInstalledKineticGraph x fixed compressed V ((f.placement.trans f.regular).trans f.particle) ↔
      OrdinaryDefect x fixed compressed V ((f.placement.trans f.regular).trans f.radial) := by
  have h : (((f.placement.trans f.regular).trans f.particle).trans x.energyMap) =
      (f.placement.trans f.regular).trans f.radial := by
    apply LinearIsometryEquiv.ext
    intro v
    simp [hMap]
  rw [rapid_iff, h]

end QG.Scalar.Binding.BindingTrueGraph
