import QG.Scalar.Geometry.Flow.KernelVariation

/-! Differentiate the moving input of a propagator, allowing the base
to move at the same time. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {F : EinsteinFlow c} {d K δ r ℓ : ℝ}

/-- The derivative of a difference of propagated inputs is the
propagation of their derivative when they agree at the base parameter. -/
theorem direction_derivative (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    {y v : ℝ → Amp} {a : Amp} (hr : 0 < r) (hℓ : |ℓ| < F.time / δ)
    (hy : ∀ h ∈ Icc (-r) r, SmoothEnergy (y h) ∧ xNorm 6 (y h) ≤ δ)
    (hv : ∀ h ∈ Icc (-r) r, SmoothEnergy (v h))
    (cy : ∀ m, ContinuousOn (coordinates m ∘ y) (Icc (-r) r))
    (cv : ∀ m, ContinuousOn (coordinates m ∘ v) (Icc (-r) r))
    (ha : SmoothEnergy a)
    (hd : ∀ m, HasDerivAt (coordinates m ∘ v) (coordinates m a) 0)
    (m : ℕ) :
    HasDerivAt (fun h => coordinates m (F.tangent (y h) (v h) ℓ) -
      coordinates m (F.tangent (y h) (v 0) ℓ))
      (coordinates m (F.tangent (y 0) a ℓ)) 0 := by
  let J := Icc (-r) r
  let z (h : ℝ) := v h - v 0
  have hJ : J ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have h0 : (0 : ℝ) ∈ J := mem_of_mem_nhds hJ
  have hJe : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ J := hJ
  have hz (h : ℝ) (hh : h ∈ J) : SmoothEnergy (z h) := fun j => x_sub (hv h hh j) (hv 0 h0 j)
  have hz0 : z 0 = 0 := sub_self (v 0)
  have hcoord (j : ℕ) (h : ℝ) (hh : h ∈ J) :
      (coordinates j ∘ z) h = coordinates j (v h) - coordinates j (v 0) :=
    coordinates_sub (hv h hh j) (hv 0 h0 j)
  have hzD (j : ℕ) : HasDerivAt (coordinates j ∘ z) (coordinates j a) 0 :=
    ((hd j).sub_const _).congr_of_eventuallyEq (hJe.mono (hcoord j))
  have hS0 : SmoothEnergy (0 : Amp) := fun j => x_zero j
  have hZ (h : ℝ) (hh : h ∈ J) : F.tangent (y h) 0 ℓ =ᵐ[volume] (0 : Amp) := by
    have H := W.interval hδ (hy h hh).1 (hy h hh).2
    simpa only [zero_smul] using H.apply_smul hℓ.le hS0 (0 : ℝ)
  have hTan := W.propagated_slope (a := z) (b := fun _ => 0) (t := fun _ => ℓ)
    (f := fun h => F.tangent (y h) (z h) ℓ) (w := a) hδ hr
    (fun h hh => ⟨(hy h hh).1, hz h hh, hS0, (hy h hh).2, hℓ⟩)
    cy continuousOn_const (fun j => ((cv j).sub continuousOn_const).congr (hcoord j) |>.sub continuousOn_const)
    ha (fun j => (hzD j).sub_const _) (by rw [hz0])
    (fun h hh => ⟨EventuallyEq.rfl, (show F.tangent (y 0) (z 0) ℓ =ᵐ[volume] (0 : Amp) by rw [hz0]; exact hZ 0 h0).trans (hZ h hh).symm⟩) m
  apply hTan.congr_of_eventuallyEq
  filter_upwards [hJ] with h hh
  have H := W.interval hδ (hy h hh).1 (hy h hh).2
  have ha' := (H.equation _ (hv h hh) ℓ hℓ.le).1 m
  have hb' := (H.equation _ (hv 0 h0) ℓ hℓ.le).1 m
  exact ((SmallBranch.coordinates_congr ((H.equation _ (hz h hh) ℓ hℓ.le).1 m)
    (x_sub ha' hb') (H.apply_sub hℓ (hv h hh) (hv 0 h0))).trans (coordinates_sub ha' hb')).symm

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
