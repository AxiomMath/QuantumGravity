import QG.Scalar.Geometry.Flow.EinsteinSpacetime
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice

/-! The Cauchy momentum of the physical seed solution at every signed
date, including the equator, in the variables of scalar cone propagation. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open private normalScalar_path from QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem flight_legendre {c : Constants} (G : EinsteinFlow c)
    {y : Amp} {d t : ℝ} (hy : SmoothEnergy y) (hSize : xNorm 6 y ≤ d)
    (hd : d ∈ Ioc 0 G.size) (ht : |t| ≤ G.time / d) (r : Space3) :
    let f := G.flow y
    let a := fun s => G.base.lift (f s)
    let h := fun p : Four => spatialMetric c (f p.1) (a p.1) p.2
    let N := fun p : Four => 1 + (a p.1).2.1 p.2
    let V := fun j (p : Four) => (a p.1).2.2 j p.2
    scalarLegendreRate h N V (scalarPath f) (t,r) = velocity (f t) sc r := by
  intro f a h N V
  let I := Ioo (-(4 * G.time / d)) (4 * G.time / d)
  have hi : t ∈ I := abs_lt.mp (ht.trans_lt (G.public_time hd.1))
  have hp : (t,r) ∈ I ×ˢ (Set.univ : Set Space3) := ⟨hi,mem_univ r⟩
  have hφ : DifferentiableAt ℝ (scalarPath f) (t,r) :=
    ((G.smooth_fields hy hSize hd).scalar.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨hb, hs, _⟩ := (G.solved y hy d hSize (G.public_size hd)).1.2 t (Ioo_subset_Icc_self hi)
  obtain ⟨hsp,hn,_,_⟩ := (G.base.constrained (f t)
    ⟨hb.1,hb.2.trans_le (G.subset.trans G.gradient.subset)⟩ hs).1.margins r
  have hnormal : normalD V (scalarPath f) (t,r) / N (t,r) =
      velocity (f t) sc r / Real.sqrt (h (t,r)).det := by
    simp only [normalD, d4_time hφ, d4_space hφ]
    exact normalScalar_path (c := c) (lift := G.base.lift) (f := f)
      (G.scalar_equations hy hSize hd ht r).1 hn
  have hdet : 0 < Real.sqrt (h (t,r)).det := Real.sqrt_pos.mpr hsp.det_pos
  rw [scalarLegendreRate, div_mul_eq_mul_div, mul_div_assoc, hnormal,
    mul_div_cancel₀ _ hdet.ne']

end QG.Scalar.Fields
