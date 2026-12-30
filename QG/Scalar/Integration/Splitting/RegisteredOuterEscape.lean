import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Transport.FieldCellPartition
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.Gram

/-! The shared colour comparison and local signed actions give the free
and split premises for the installed outer product. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering Canonical.CellFrame
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut

set_option autoImplicit false

/-- A common comparison on any escaping family gives the defect limit
of the ordered colour product. -/
theorem outerColour_defect_of_common {H : Hilbert} (U₀ Ug : Unitary H H)
    {l : Filter ℝ} {u w : ℝ → H.E}
    (h₀ : Tendsto (fun t => U₀.symm (u t) - w t) l (𝓝 0))
    (hg : Tendsto (fun t => Ug.symm (u t) - w t) l (𝓝 0)) :
    Tendsto (fun t => (U₀.symm.trans Ug) (u t) - u t) l (𝓝 0) := by
  have hDifference := h₀.sub hg
  rw [sub_zero] at hDifference
  have h := (Ug.continuous.tendsto 0).comp hDifference
  rw [map_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, sub_sub_sub_cancel_right, map_sub,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem tendsto_symm_defect {H : Hilbert} (U : Unitary H H)
    {l : Filter ℝ} {u : ℝ → H.E}
    (h : Tendsto (fun t => U (u t) - u t) l (𝓝 0)) :
    Tendsto (fun t => U.symm (u t) - u t) l (𝓝 0) := by
  have hInv := (U.symm.continuous.tendsto 0).comp h
  rw [map_zero] at hInv
  have hNeg := hInv.neg
  rw [neg_zero] at hNeg
  refine hNeg.congr fun t => ?_
  simp only [Function.comp_apply, map_sub, LinearIsometryEquiv.symm_apply_apply, neg_sub]

private theorem tendsto_trans_defect {H : Hilbert} (U V : Unitary H H)
    {l : Filter ℝ} {u : ℝ → H.E}
    (hU : Tendsto (fun t => U (u t) - u t) l (𝓝 0))
    (hV : Tendsto (fun t => V (u t) - u t) l (𝓝 0)) :
    Tendsto (fun t => (U.trans V) (u t) - u t) l (𝓝 0) := by
  have h := ((V.continuous.tendsto 0).comp hU).add hV
  rw [map_zero, add_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, map_sub, sub_add_sub_cancel, LinearIsometryEquiv.trans_apply]

variable {c : Constants} {x : Realized c}

/-- The shared colour approximation and the other three free defects
are required only on the joint finite-energy, finite-count core. -/
theorem outerEscape_free (Q U₀ Ug Sa Ss R : Unitary x.H x.H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    (hColour : ∀ out v, v ∈ collisionCore x → ∃ w : ℝ → x.H.E,
      Tendsto (fun t => U₀.symm (x.F.free t v) - w t) (times out) (𝓝 0) ∧
        Tendsto (fun t => Ug.symm (x.F.free t v) - w t) (times out) (𝓝 0))
    (hSa : ∀ out v, v ∈ collisionCore x →
      Tendsto (fun t => Sa (x.F.free t v) - x.F.free t v) (times out) (𝓝 0))
    (hSs : ∀ out v, v ∈ collisionCore x →
      Tendsto (fun t => Ss (x.F.free t v) - x.F.free t v) (times out) (𝓝 0))
    (hR : ∀ out v, v ∈ collisionCore x →
      Tendsto (fun t => R (x.F.free t v) - x.F.free t v) (times out) (𝓝 0)) :
    decaysOnFree x (unitaryOp Q - 1) := by
  have hCore (out : Bool) (v : x.H.E) (hv : v ∈ collisionCore x) :
      Tendsto (fun t => Q (x.F.free t v) - x.F.free t v) (times out) (𝓝 0) := by
    obtain ⟨w, h₀, hg⟩ := hColour out v hv
    have hC := outerColour_defect_of_common U₀ Ug h₀ hg
    have hS := tendsto_trans_defect Ss.symm Sa.symm
      (tendsto_symm_defect Ss (hSs out v hv)) (tendsto_symm_defect Sa (hSa out v hv))
    rw [hQ, LinearIsometryEquiv.symm_trans]
    exact tendsto_trans_defect _ R.symm (tendsto_trans_defect _ _ hC hS)
      (tendsto_symm_defect R (hR out v hv))
  intro out v
  change Tendsto (fun t => Q (x.F.free t v) - x.F.free t v) (times out) (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨w, hw, hNear⟩ := Metric.mem_closure_iff.mp (dense_collisionCore x v) _ hThird
  filter_upwards [Metric.tendsto_nhds.mp (hCore out w hw) _ hThird] with t ht
  rw [dist_zero_right, ← dist_eq_norm] at ht ⊢
  have hFree : dist (x.F.free t v) (x.F.free t w) = dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, free_norm]
  calc
    _ ≤ dist (Q (x.F.free t v)) (Q (x.F.free t w)) +
        dist (Q (x.F.free t w)) (x.F.free t w) + dist (x.F.free t w) (x.F.free t v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [Q.isometry.dist_eq, dist_comm (x.F.free t w) (x.F.free t v), hFree]
      linarith only [hNear, ht]

/-- The free defect of the inverse follows by applying the inverse
unitary to the forward defect. -/
theorem outerEscape_free_symm (Q : Unitary x.H x.H)
    (h : decaysOnFree x (unitaryOp Q - 1)) :
    decaysOnFree x (unitaryOp Q.symm - 1) :=
  fun out v => tendsto_symm_defect Q (h out v)

private theorem unitaryOp_trans {H : Hilbert} (U V : Unitary H H) :
    unitaryOp (U.trans V) = unitaryOp V * unitaryOp U := rfl

/-- The signed local actions compose in the original outer order, with
the colour product acting first. -/
theorem outerEscape_split (Q U₀ Ug Sa Ss R : Unitary x.H x.H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    (hColour : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (U₀.symm.trans Ug)))
    (hSs : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Ss.symm))
    (hSa : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Sa.symm))
    (hR : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp R.symm)) :
    ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Q) := by
  intro out
  rw [hQ, LinearIsometryEquiv.symm_trans, unitaryOp_trans,
    unitaryOp_trans (U₀.symm.trans Ug), unitaryOp_trans Ss.symm Sa.symm]
  exact (hR out).mul (((hSa out).mul (hSs out)).mul (hColour out))

/-- Local tests need only cover field families with one energy and count
cap valid for all times. The phase on each generator is contractive
uniformly in time, so bounded operators extend to the full span. -/
theorem fieldAction_of_boundedFamilies (T : Op x.H) (out : Bool)
    (h : ∀ D N u, u ∈ fieldFamilies x →
      (∀ t, boundedEnergy x D (u t)) → (∀ t, finiteCount x N (u t)) →
      (fun t => T (u t)) ∈ fieldClose out (fieldFamilies x)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  apply FieldAction.families
  intro k e v
  apply fieldClose_approx
  intro ε hε
  have hScale : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨w, hw, hNear⟩ := Metric.mem_closure_iff.mp (dense_collisionCore x v) _
    (div_pos hε hScale)
  obtain ⟨_, D, hEnergy, _⟩ := hw
  have hE (t : ℝ) : boundedEnergy x D (e.family x w t) := by
    change x.F.energy.P (Set.Iic D) (e.family x w t) = e.family x w t
    rw [← e.energy x measurableSet_Iic, show x.F.energy.P (Set.Iic D) w = w from hEnergy]
  have hN (t : ℝ) : finiteCount x k (e.family x w t) :=
    (finiteCount_iff (x := x) k _).mpr fun _ hn => e.other x w t hn.ne'
  refine ⟨_, h D k _ (e.mem x w) hE hN, Eventually.of_forall fun t => ?_⟩
  rw [← map_sub, show e.family x v t - e.family x w t = e.family x (v - w) t from
    (map_sub (fieldSectorPhase x e.measurable t) v w).symm]
  calc
    _ ≤ ‖T‖ * ‖e.family x (v - w) t‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * ‖v - w‖ := by
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (fieldEnergy_family_norm_le x e (v - w) t) (norm_nonneg _) hScale.le
    _ ≤ ε := (le_div_iff₀' hScale).mp (by simpa only [dist_eq_norm] using hNear.le)

end QG.Scalar.Integration.RegisteredSplitting
