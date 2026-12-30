import QG.Scalar.Geometry.Spacetime.ADMFullPath
import QG.Scalar.Geometry.Flow.EinsteinSpacetime

/-! The pointwise Einstein–scalar equation for the selected canonical flow
once its metric and momentum rates agree with the local Hamiltonian vector. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry Dirichlet

variable {c : Constants} (F : EinsteinFlow c) {y : Amp} {δ : ℝ}

/-- The wave equation and constraints are supplied by the selected flow.
The metric rate holds throughout the open slab, and the momentum rate is
used at the specified spacetime point. -/
theorem field_equation_of_tensor_rates (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Ioc 0 F.size)
    (hMetric : ∀ s ∈ Ioo (-(4 * F.time / δ)) (4 * F.time / δ), ∀ (x : Space3) (i j : Axis),
      let a := F.base.lift (F.flow y s)
      let G := Hamiltonian.generator c (Energy.data (F.flow y s)) (Energy.potentials a)
        (1 + a.2.1) a.2.2 x
      HasDerivAt (fun u => spatialMetric c (F.flow y u) (F.base.lift (F.flow y u)) x i j)
        (G.metric i j) s)
    {t : ℝ} (ht : t ∈ Ioo (-(4 * F.time / δ)) (4 * F.time / δ)) (r : Space3)
    (hMomentum : ∀ i j : Axis,
      let a := F.base.lift (F.flow y t)
      let G := Hamiltonian.generator c (Energy.data (F.flow y t)) (Energy.potentials a)
        (1 + a.2.1) a.2.2 r
      HasDerivAt (fun u => spatialMomentum c (F.flow y u) (F.base.lift (F.flow y u)) r i j)
        (G.momentum i j) t) :
    fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,r) = 0 := by
  have hFlow := (F.solved y hy δ hd (F.public_size hδ)).1
  refine ADM.fieldEq_path isOpen_Ioo (F.smooth_fields hy hd hδ) ?_ ?_ ht r
    (F.box_equation hy hd hδ ht r) hMomentum
  · intro s hs
    obtain ⟨hb, hz, _⟩ := hFlow.2 s (Ioo_subset_Icc_self hs)
    exact ⟨hz, (F.base.constrained (F.flow y s)
      ⟨hb.1, hb.2.trans_le (F.subset.trans F.gradient.subset)⟩ hz).1⟩
  · intro s hs x
    exact ⟨hMetric s hs x, (F.gradient.solves_scalar F.subset hFlow hs x).1⟩

end QG.Scalar.Geometry.EinsteinFlow
