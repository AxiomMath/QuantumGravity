import QG.Scalar.Geometry.Dirichlet.ScalarEquation
import QG.Scalar.Geometry.Flow.AmplitudeEvolution

/-! Smooth spacetime fields and the scalar part of the local Hamilton
equations for the actual signed flow, including its two public endpoints. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} (F : EinsteinFlow c) {y : Amp} {δ : ℝ}

theorem smooth_fields (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size) :
    RegularSlices.SmoothFields F.base.lift (F.flow y)
      (Ioo (-(4 * F.time / δ)) (4 * F.time / δ)) :=
  F.gradient.solves_smooth_fields F.subset (F.solved y hy δ hd (F.public_size hδ)).1

theorem scalar_equations (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size)
    {t : ℝ} (ht : |t| ≤ F.time / δ) (r : Space3) :
    let a := F.base.lift (F.flow y t)
    let V := Hamiltonian.generator c (Energy.data (F.flow y t)) (Energy.potentials a)
      (1 + a.2.1) a.2.2 r
    HasDerivAt (fun u => position (F.flow y u) sc r) V.phi t ∧
      HasDerivAt (fun u => velocity (F.flow y u) sc r) V.pi t :=
  F.gradient.solves_scalar F.subset (F.solved y hy δ hd (F.public_size hδ)).1
    (abs_lt.mp (ht.trans_lt (F.public_time hδ.1))) r

/-- The remaining velocity identity in the canonical reconstruction
predicate is precisely the metric rate at the selected gauge solution. -/
theorem reconstructs_iff (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size) :
    RegularSlices.Reconstructs c F.base.lift (F.flow y) (F.time / δ) ↔
      ∀ t, |t| ≤ F.time / δ → ∀ (r : Space3) (i j : Axis),
        let a := F.base.lift (F.flow y t)
        let V := Hamiltonian.generator c (Energy.data (F.flow y t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 r
        HasDerivAt (fun u => spatialMetric c (F.flow y u) (F.base.lift (F.flow y u)) r i j)
          (V.metric i j) t := by
  constructor
  · exact fun h t ht r => (h.velocity t (abs_le.mp ht) r).metric
  · intro h
    refine ⟨⟨_, isOpen_Ioo, ?_, F.smooth_fields hy hd hδ⟩, fun t ht r => ?_⟩
    · exact fun _ ht => abs_lt.mp ((abs_le.mpr ht).trans_lt (F.public_time hδ.1))
    · exact ⟨h t (abs_le.mpr ht) r, (F.scalar_equations hy hd hδ (abs_le.mpr ht) r).1⟩

theorem physical_increments (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size) :
    ∃ K : ℝ, ∀ t s, |t| ≤ F.time / δ → |s| ≤ F.time / δ →
      Amplitude (toAmp c (F.flow y t - F.flow y s)) ∧
      normAmp (toAmp c (F.flow y t - F.flow y s)) ≤ K * |t - s| :=
  F.amplitude_difference (F.dynamics hy hd hδ).1

end QG.Scalar.Geometry.EinsteinFlow
