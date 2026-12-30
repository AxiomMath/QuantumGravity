import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch

/-! The constant zero path for vacuum initial data. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace HamiltonianBranch
variable {c : Constants} (H : HamiltonianBranch c)

/-- The chosen gradient has zero physical amplitude at the vacuum. -/
theorem grad_zero_ae : H.gradient.grad 0 =ᵐ[volume] (0 : Amp) := by
  let G := H.gradient
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  exact (strongVacuum (c := c) (E := H.base.E) (grad := G.grad)
    G.positive (G.grad_X 0)
    (fun z hz hy => H.base.agrees z hz ⟨hy.1, hy.2.trans_le G.subset⟩)
    (fun z => G.slope h0 (CarrierLabels.smoothLabels c z 2))).2

/-- Every representative of the vacuum admits the constant zero trajectory
on every signed time interval. -/
theorem solves_vacuum {y : Amp} {T : ℝ} (hy : y =ᵐ[volume] (0 : Amp)) :
    solves H.radius H.gradient.grad y (fun _ => 0) T := by
  have hV : vectorField (H.gradient.grad 0) =ᵐ[volume] (0 : Amp) := by
    filter_upwards [H.grad_zero_ae] with k hk
    funext i
    simp [vectorField, hk]
  refine ⟨hy.symm, fun _ _ => ⟨⟨x_zero _, by simpa only [xNorm_zero] using H.positive⟩, x_zero, ?_⟩⟩
  intro m
  have hw : xWeight m (vectorField (H.gradient.grad 0)) =ᵐ[volume] (0 : Amp) := by
    filter_upwards [hV] with k hk
    simp only [xWeight, weightedAmp, hk, Pi.zero_apply, smul_zero]
  have hl : normAmp (-xWeight m (vectorField (H.gradient.grad 0))) = 0 := by
    have hneg : -xWeight m (vectorField (H.gradient.grad 0)) =ᵐ[volume] (0 : Amp) := by
      filter_upwards [hw] with k hk
      simp only [Pi.neg_apply, hk, Pi.zero_apply, neg_zero]
    rw [normAmp, realFrame_pair_congr hneg hneg, ← normAmp, normAmp_zero]
  simp only [sub_self, smul_zero, xWeight_zero]
  exact ⟨x_of_ae (x_zero m) hV.symm, Eventually.of_forall fun _ => zero_amplitude,
    by simpa only [zero_sub, hl] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ _)⟩

end HamiltonianBranch
end QG.Scalar.Geometry
