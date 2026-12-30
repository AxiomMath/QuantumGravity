import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExpansion
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate
import QG.Geometry.Constraints.Gauge

/-! Stability of the finite carrier expansion under a Cartesian derivative. -/

noncomputable section

open QG.ScalarModel QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations.StationAngularExpansion

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Differentiation acts on the fixed coefficient, the height phase or the
azimuthal phase. Only the last two terms carry a frequency factor. -/
theorem derivative {A : Function3} {d : ℕ} {T : Function3 → Function3}
    (h : StationAngularExpansion A d T) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (k : Axis) :
    StationAngularExpansion A (d+1) (fun f => partialD (T f) k) := by
  obtain ⟨J,_,B,hB,h⟩ := h
  have hsB (j : J) : ∀ x ∈ tsupport (B j), x 0 ≠ 0 :=
    fun x hx => hs x ((hB j).2 hx)
  let D (l : Axis) (j : J) : Function3 := fun x =>
    B j x * partialD (fun y => stationAngularCoord y l) k x
  let coeff : J ⊕ J ⊕ J → Function3 :=
    Sum.elim (fun j => partialD (B j) k) (Sum.elim (D 1) (D 2))
  have hD (l : Axis) (j : J) : ContDiff ℝ ∞ (D l j) ∧ tsupport (D l j) ⊆ tsupport A :=
    ⟨stationAngularCoord_mul_smooth (hB j).1 (hsB j) l k,
      (show tsupport (D l j) ⊆ tsupport (B j) from tsupport_mul_subset_left).trans (hB j).2⟩
  refine ⟨J ⊕ J ⊕ J,inferInstance,coeff,?_,?_⟩
  · rintro (j|j|j)
    · have hc : ContDiff ℝ ∞ (partialD (B j) k) :=
        ((hB j).1.fderiv_right (by simp)).clm_apply contDiff_const
      exact ⟨hc,(tsupport_fderiv_apply_subset ℝ (axis k)).trans (hB j).2⟩
    · exact hD 1 j
    · exact hD 2 j
  intro ι _ R p m hR hm θ a
  obtain ⟨ψ,b,hb,he⟩ := h m hR hm θ a
  let shift (j : J) (i : ι) := ψ j i + Real.pi/2
  let change (u : ι → ℕ) (j : J) (i : ι) := b j i * (p * (u i:ℝ))
  have hChange (u : ι → ℕ) (hu : ∀ i, |p * (u i:ℝ)| ≤ R) (j : J) (i : ι) :
      |change u j i| ≤ R^(d+1) * |a i| := by
    have hR' : 0 ≤ R := zero_le_one.trans hR
    dsimp only [change]
    rw [abs_mul,pow_succ,mul_right_comm (R^d)]
    exact mul_le_mul (hb j i) (hu i) (abs_nonneg _) (by positivity)
  refine ⟨Sum.elim ψ (Sum.elim shift shift),
    Sum.elim b (Sum.elim (change (fun i => (m i).1)) (change (fun i => (m i).2))),?_,?_⟩
  · rintro (j|j|j) i
    · exact (hb j i).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.le_succ d)) (abs_nonneg _))
    · exact hChange _ (fun i => (hm i).1) j i
    · exact hChange _ (fun i => (hm i).2) j i
  intro x
  let f (j : J) := stationAngularWave (B j) p m (ψ j) (b j)
  have hf (j : J) : DifferentiableAt ℝ (f j) x :=
    (stationAngularWave_smooth (hB j).1 (hsB j) p m (ψ j) (b j)).differentiable (by simp) x
  change partialD (T (stationAngularWave A p m θ a)) k x = _
  rw [funext he,partialD_sum Finset.univ (f := f) (fun j _ => hf j) k]
  simp only [f,fun j => stationAngularWave_partial (hB j).1 (hsB j) p m (ψ j) (b j) k,
    Pi.add_apply,Finset.sum_add_distrib,Fintype.sum_sum_type,coeff,Sum.elim_inl,Sum.elim_inr,
    shift,change,D,add_assoc]

end QG.Scalar.Measurements.Stations.StationAngularExpansion
