import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonFactors
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Subtract the source from the registered regular term at each original signed wait date. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The preceding and radial commutators can be estimated in their local
comoving graph. The source is subtracted only from the transported regular
commutator, with the actual preceding input and following radial map. -/
theorem rareReturn_closing_factor_source_coefficient {f : Factors x}
    (hAssigned : Assigned x f) (L p a : ℝ) (source : x.H.E)
    {u y y₁ y₂ y₃ : x.H.E} {K₁ K₂ K₃ : ℝ} :
    let P (v : x.H.E) := f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v))))
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    Graph x.F.energy.operator (P u) y₁ →
    Graph x.F.energy.operator (f.regular (P u)) y₂ →
    Graph x.F.energy.operator (f.radial (f.regular (P u))) y₃ →
    x.F.energy.graphBound p (D (f.radial (f.regular (y₁ - P y)))) K₁ →
    x.F.energy.graphBound p (x.F.free a (D (f.radial (y₂ - f.regular y₁))) - source) K₂ →
    x.F.energy.graphBound p (D (y₃ - f.radial y₂)) K₃ →
    Graph x.F.energy.operator (U u) y₃ ∧
      x.F.energy.graphBound p (x.F.free a (D (y₃ - U y)) - source) (K₁ + K₂ + K₃) := by
  intro P U D _ _ h₃ hK₁ hK₂ hK₃
  have hProduct (v : x.H.E) : U v = f.radial (f.regular (P v)) :=
    rareReturn_assigned_energy_order hAssigned v
  refine ⟨hProduct u ▸ h₃, ?_⟩
  obtain ⟨z₁, hz₁, hn₁⟩ := hK₁
  obtain ⟨z₂, hz₂, hn₂⟩ := hK₂
  obtain ⟨z₃, hz₃, hn₃⟩ := hK₃
  have hFirst := boundedPreserves (powerMeas p) (forwardBB c.hbar a) hz₁
  have hLast := boundedPreserves (powerMeas p) (forwardBB c.hbar a) hz₃
  refine ⟨x.F.free a z₁ + z₂ + x.F.free a z₃, ?_, ?_⟩
  · have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem
      ((x.F.energy.power p).graph.add_mem (graphMem.mp hFirst) (graphMem.mp hz₂))
      (graphMem.mp hLast))
    change Graph (x.F.energy.power p)
      (x.F.free a (D (f.radial (f.regular (y₁ - P y)))) +
        (x.F.free a (D (f.radial (y₂ - f.regular y₁))) - source) +
        x.F.free a (D (y₃ - f.radial y₂))) (x.F.free a z₁ + z₂ + x.F.free a z₃) at h
    convert h using 1
    simp only [hProduct, ← translations_time x.F, map_sub]
    abel
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hn₂)) ?_)
    · simpa only [← translations_time x.F, LinearIsometryEquiv.norm_map] using hn₁
    · simpa only [← translations_time x.F, LinearIsometryEquiv.norm_map] using hn₃

/-- Transfer a trial regular coefficient to the installed regular factor.
The installation error is tested in the energy graph on the reached input
and on its energy image, before the same radial map and signed flight. -/
theorem rareReturn_closing_install_regular_source (f : Factors x) (L p a : ℝ)
    (trial : Unitary x.H x.H) (source : x.H.E) {v y w j : x.H.E} {M K : ℝ} :
    let move (u : x.H.E) := x.F.free a ((x.F.scaling L).symm (f.radial u))
    Graph x.F.energy.operator (trial v) w →
    Graph x.F.energy.operator (f.regular v - trial v) j →
    x.F.energy.graphBound p (move (w - trial y) - source) M →
    x.F.energy.graphBound p (move (j - (f.regular y - trial y))) K →
    Graph x.F.energy.operator (f.regular v) (w + j) ∧
      x.F.energy.graphBound p (move (w + j - f.regular y) - source) (M + K) := by
  intro move hw hj hTrial hInstall
  have hDomain : Graph x.F.energy.operator (f.regular v) (w+j) := by
    have h := graphMem.mpr (x.F.energy.operator.graph.add_mem (graphMem.mp hw) (graphMem.mp hj))
    change Graph x.F.energy.operator (trial v + (f.regular v - trial v)) (w+j) at h
    rwa [show trial v + (f.regular v - trial v) = f.regular v by abel] at h
  obtain ⟨u, hu, hNu⟩ := hTrial
  obtain ⟨z, hz, hNz⟩ := hInstall
  refine ⟨hDomain, u + z, ?_, (norm_add_le _ _).trans (add_le_add hNu hNz)⟩
  have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem (graphMem.mp hu) (graphMem.mp hz))
  change Graph (x.F.energy.power p) ((move (w - trial y) - source) +
    move (j - (f.regular y - trial y))) (u + z) at h
  convert h using 1
  simp only [move, ← translations_time x.F, map_add, map_sub]
  abel

/-- Integrate the compensated coefficient on the normalized signed wait.
The source is the comoving regular summand after the remaining free flight. -/
theorem rareReturn_closing_factor_wait_subtract_source {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (T p : ℝ) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') {K₁ K₂ K₃ : ℝ} (hK : 0 ≤ K₁ + K₂ + K₃)
    (source primitive : ℝ → x.H.E) :
    let t := L*T
    let P (v : x.H.E) := f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v))))
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    (∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt primitive ((-t / c.hbar) • (Complex.I • source σ)) σ) →
    (∀ σ ∈ Icc (0 : ℝ) 1,
      let u := x.F.free (t*σ) v
      let y := x.F.free (t*σ) v'
      ∃ y₁ y₂ y₃ : x.H.E,
        Graph x.F.energy.operator (P u) y₁ ∧
        Graph x.F.energy.operator (f.regular (P u)) y₂ ∧
        Graph x.F.energy.operator (f.radial (f.regular (P u))) y₃ ∧
        x.F.energy.graphBound p (D (f.radial (f.regular (y₁ - P y)))) K₁ ∧
        x.F.energy.graphBound p (x.F.free (T-T*σ) (D (f.radial (y₂ - f.regular y₁))) - source σ) K₂ ∧
        x.F.energy.graphBound p (D (y₃ - f.radial y₂)) K₃) →
    x.F.energy.graphBound p (D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0))
      (|t| / c.hbar * (K₁ + K₂ + K₃)) := by
  intro t P U D hPrimitive hFactors
  apply rareReturn_closing_wait_graph_subtract_source S hF hL T p hv hK source primitive hPrimitive
  intro σ hσ
  obtain ⟨y₁, y₂, y₃, h₁, h₂, h₃, hK₁, hK₂, hK₃⟩ := hFactors σ hσ
  exact ⟨y₃, rareReturn_closing_factor_source_coefficient hAssigned L p (T-T*σ) (source σ)
    h₁ h₂ h₃ hK₁ hK₂ hK₃⟩

/-- A continuous transported source has a primitive with the exact
signed laboratory-time coefficient. -/
theorem rareReturn_closing_source_primitive (t : ℝ) (source : ℝ → x.H.E)
    (hSource : Continuous source) :
    let g (σ : ℝ) := (-t / c.hbar) • (Complex.I • source σ)
    ∀ σ : ℝ, HasDerivAt (fun a => ∫ a' in (0 : ℝ)..a, g a') (g σ) σ := by
  intro g σ
  have hg : Continuous g := (hSource.const_smul Complex.I).const_smul (-t / c.hbar)
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

end QG.Scalar.Fields
