import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.Integration.Registered

/-! Compose the factor graph bounds on the exact successive images of the
original installed binding band. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Spectral QG.Witness QG.Boson QG.Approximation
open scoped Topology

namespace QG.Scalar.Integration

open QG.Scalar.Binding

variable {c : Constants}

/-- The supplier bound for a factor on the image under the preceding factors
of the original fixed compressed band. The same source vector sets the
installed hull and the norm in every supplier bound. -/
def RapidBindingFactorGraph (x : Realized c) (fixed : Op x.H)
    (compressed : Spectrum x.H) (V : Op x.H) (prior next : Unitary x.H x.H) : Prop :=
  ∀ N > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ v z : x.H.E,
    fixed v = v → compressed.P (Icc (m / 2) (2 * m)) v = v →
    (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull (m / 2) (2 * m)) (V v) = V v →
    Graph (normalizedOrdinaryKinetic x).operator (prior (V v)) z →
    ∃ y, Graph (normalizedOrdinaryKinetic x).operator (next (prior (V v))) y ∧
      ‖y - next z‖ ≤ C * m ^ (-N) * ‖V v‖

private theorem norm_sub_factor {x : Realized c} (U : Unitary x.H x.H) (y z w : x.H.E) :
    ‖y - U w‖ ≤ ‖y - U z‖ + ‖z - w‖ := by
  have h : ‖y - U w‖ ≤ ‖y - U z‖ + ‖U z - U w‖ := by
    simpa only [dist_eq_norm] using dist_triangle y (U z) (U w)
  rwa [← map_sub, U.norm_map] at h

/-- Feed each maximal graph output to the next supplier and add the three
bounds at the same order. Unitarity preserves the propagated error norms. -/
theorem ordinaryBindingDefect_of_factors (x : Realized c) (f : Factors x)
    (fixed : Op x.H) (compressed : Spectrum x.H) (V : Op x.H)
    (placement : RapidBindingFactorGraph x fixed compressed V
      (LinearIsometryEquiv.refl ℂ _) f.placement)
    (regular : RapidBindingFactorGraph x fixed compressed V f.placement f.regular)
    (radial : RapidBindingFactorGraph x fixed compressed V
      (f.placement.trans f.regular) f.radial) :
    BindingTrueGraph.OrdinaryDefect x fixed compressed V
      ((f.placement.trans f.regular).trans f.radial) := by
  intro N hN
  obtain ⟨Cp, hCp, hp⟩ := placement N hN
  obtain ⟨Cg, hCg, hg⟩ := regular N hN
  obtain ⟨Cr, hCr, hr⟩ := radial N hN
  refine ⟨Cr + (Cg + Cp), add_pos hCr (add_pos hCg hCp), ?_⟩
  filter_upwards [hp, hg, hr] with m hp hg hr
  intro v z hv hc hb hz
  obtain ⟨yp, hyp, hep⟩ := hp v z hv hc hb hz
  obtain ⟨yg, hyg, heg⟩ := hg v yp hv hc hb hyp
  obtain ⟨yr, hyr, her⟩ := hr v yg hv hc hb hyg
  refine ⟨yr, hyr, ?_⟩
  change ‖yr - f.radial (f.regular (f.placement z))‖ ≤ _
  calc
    _ ≤ ‖yr - f.radial yg‖ + ‖yg - f.regular (f.placement z)‖ :=
      norm_sub_factor f.radial yr yg (f.regular (f.placement z))
    _ ≤ (Cr * m ^ (-N) * ‖V v‖) + (Cg * m ^ (-N) * ‖V v‖ + Cp * m ^ (-N) * ‖V v‖) :=
      add_le_add her
        ((norm_sub_factor f.regular yg yp (f.placement z)).trans (add_le_add heg hep))
    _ = _ := by simp only [add_mul]

/-- The three supplier bounds give the true-generator estimate for the registered final
cut. -/
theorem registeredBindingGraph_of_factors {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (fixed : Op (finalCut F p o).H)
    (compressed : Spectrum (finalCut F p o).H) (V : Op (finalCut F p o).H) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    RapidBindingFactorGraph x fixed compressed V (LinearIsometryEquiv.refl ℂ _) f.placement →
    RapidBindingFactorGraph x fixed compressed V f.placement f.regular →
    RapidBindingFactorGraph x fixed compressed V (f.placement.trans f.regular) f.radial →
    RapidInstalledKineticGraph x fixed compressed V ((f.placement.trans f.regular).trans f.particle) := by
  intro x f hp hg hr
  have hMap : x.energyMap = f.particle.symm.trans f.radial := rfl
  exact (BindingTrueGraph.rapid_factors_iff x f hMap fixed compressed V).mpr
    (ordinaryBindingDefect_of_factors x f fixed compressed V hp hg hr)

end QG.Scalar.Integration
