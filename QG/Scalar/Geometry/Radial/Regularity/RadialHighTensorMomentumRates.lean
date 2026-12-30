import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumCommuted

/-! Analytic realization of the scaled native tensor momentum derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tensor_momentum_generator_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => units.kappa * (r.gen s x).momentum i j) :=
  ((momentum_transport_ray (A := A) (C := C) hK hC hm i j).sub
    (tensor_stress_ray hK hC hm i j)).scale units.kappa

/-- A common compact-date bound for the pointwise selected tensor
momentum derivative, before applying the physical TT projection. -/
theorem selected_tensor_momentum_jet_price (hK : IsCompact K) (hC : 0 ≤ C)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∃ X : SelectedScalarDirection A K C → RadialTensorIndex → Function3,
      ∀ r (i j : Axis), RateJets m (B * xNorm (m+1) r.w) (X r (i,j)) ∧
        ∀ x, HasDerivAt (fun s : ℝ => units.kappa * (r.gen s x).momentum i j) (X r (i,j) x) 0 := by
  have h (a : RadialTensorIndex) : RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => units.kappa * (r.gen s x).momentum a.1 a.2) :=
    tensor_momentum_generator_ray hK hC hm a.1 a.2
  choose B hB d hd using h
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hB a), fun r a => d a r,
    fun r i j => ⟨?_, (hd (i,j) r).1⟩⟩
  apply (hd (i,j) r).2.2.2.mono
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ (i,j)))
    (weight_nonneg m r)

/-- The native scaled momentum rate of each literal affine generator is
smooth in space and has Lebesgue L² derivatives for every ordered word
through `m` at cost `xNorm (m+1)` of the smooth direction. -/
theorem radial_affine_tensor_momentum_jet_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ X : RadialTensorIndex → Function3,
        (∀ a, SpatialLpJets 2 m (X a)) ∧
        (∀ a (l : List Axis), l.length ≤ m →
          lpNorm (spatialDerivative (X a) l) 2 volume ≤ B * xNorm (m+1) w) ∧
        ∀ i j x, HasDerivAt
          (fun s : ℝ => units.kappa * (radialAffineGenerator A t w s x).momentum i j)
          (X (i,j) x) 0 := by
  obtain ⟨C,hC,hDirection⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,X,hX⟩ := selected_tensor_momentum_jet_price (A := A) hK hC m hm
  refine ⟨B,hB,fun t ht w hw => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hDirection t ht w hw
  refine ⟨X r, ?_, ?_, fun i j x => ?_⟩
  · rintro ⟨i,j⟩
    exact ⟨(hX r i j).1.smooth, fun l hl => ((hX r i j).1.bound l hl).1⟩
  · rintro ⟨i,j⟩ l hl
    simpa only [hw'] using ((hX r i j).1.bound l hl).2
  · rw [← hr, ← hw']
    exact (hX r i j).2 x

/-- Every analytic realization of the native tensor momentum derivative
satisfies the existing order-six commuted momentum estimates, with
the same frozen principal terms and the order-six remainder price. -/
theorem selected_tensor_momentum_matches_orderSix (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (i j : Axis) (X : Function3),
      (∀ x, HasDerivAt (fun s : ℝ => units.kappa * (r.gen s x).momentum i j) (X x) 0) →
      ∀ l : List Axis, l.length ≤ 6 →
        let R : Function3 := fun x => spatialDerivative X l x - ∑ k,
          ((A.a r.t).2.2 k x * spatialDerivative (partialD (velocity r.w (tt i j)) k) l x +
          radialPrincipalWeight A r.t x (tt i j) (some k) *
            spatialDerivative (partialD (partialD (position r.w (tt i j)) k) k) l x)
        MemLp R 2 volume ∧ lpNorm R 2 volume ≤ D * xNorm 6 r.w := by
  choose D hD V hV using fun a : RadialTensorIndex =>
    SelectedScalarDirection.tensor_momentum_commuted_price (A := A) hK hC a.1 a.2
  refine ⟨∑ a, D a, Finset.sum_nonneg (fun a _ => hD a), fun r i j X hX l hl => ?_⟩
  have he : X = V (i,j) r := funext fun x => (hX x).unique ((hV (i,j) r).1 x)
  subst X
  obtain ⟨hMem,hNorm⟩ := (hV (i,j) r).2.2 l hl
  exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun a _ => hD a) (Finset.mem_univ (i,j))) (xNorm_nonneg _ _))⟩

end QG.Scalar.Geometry.Dirichlet.HighScalar
