import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! The two physical scalar rows, with the same frozen coefficients as
the variational energy equation. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem frozenConformal_eq (r : SelectedScalarDirection A K C) (x : Space3) :
    r.frozenConformal x = conf (A.D r.t) ‖x‖ ^ 4 := by
  change 1 + (A.a r.t).1.1 x = _
  obtain ⟨_,_,_,hLift,_,_,_⟩ := A.lift r.t
  rw [(hLift x).1]
  ring

theorem volume_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C) (x : Space3) :
    Real.sqrt (r.metric 0 x).det = conf (A.D r.t) ‖x‖ ^ 6 := by
  rw [r.det_zero hK, r.frozenConformal_eq]
  exact (congrArg Real.sqrt (by ring :
    ((conf (A.D r.t) ‖x‖) ^ 4) ^ 3 = ((conf (A.D r.t) ‖x‖) ^ 6) ^ 2)).trans
    (Real.sqrt_sq (pow_nonneg
      (zero_le_one.trans (regularSolve_conformal_ge_one
        (regularSolve_toAmp_of_represents (A.lift r.t)) x)) _))

theorem time_coeff_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C) (x : Space3) :
    r.scalarTimeCoeff 0 x = radialPrincipalWeight A r.t x sc none := by
  unfold scalarTimeCoeff
  rw [r.volume_zero hK]
  change (1 + (r.aux 0).2.1 x) * _ = _
  rw [(r.stationary hK).1]
  rfl

theorem flux_coeff_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (i j : Axis) (x : Space3) :
    r.scalarFluxCoeff 0 i j x = radialPrincipalWeight A r.t x sc (some i) * kr i j := by
  unfold scalarFluxCoeff
  rw [r.volume_zero hK, r.inverse_zero hK, r.frozenConformal_eq, Matrix.smul_apply, smul_eq_mul]
  change (1 + (r.aux 0).2.1 x) * _ * _ = _
  rw [(r.stationary hK).1]
  change _ = ((1 + (A.a r.t).2.1 x) * conf (A.D r.t) ‖x‖ ^ 2) * kr i j
  simp only [Matrix.one_apply, kr]
  have hψ : conf (A.D r.t) ‖x‖ ≠ 0 :=
    (zero_lt_one.trans_le (regularSolve_conformal_ge_one
      (regularSolve_toAmp_of_represents (A.lift r.t)) x)).ne'
  field_simp [hψ]

theorem gen_scalar_config_priced (hK : IsCompact K) (hC : 0 ≤ C) (k : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RadialRateJets (B * r.weight) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => (r.gen s y).phi) k x)
        (d r x + radialPrincipalWeight A r.t x sc none *
          partialD (velocity r.w sc) k x +
          ∑ i, (A.a r.t).2.2 i x * partialD (partialD (position r.w sc) k) i x) 0 := by
  obtain ⟨B,hB,d,hd⟩ := gen_scalar_config_remainder (A := A) hK hC k
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hV := (r.free_velocity_word sc [k] x).const_mul (r.scalarTimeCoeff 0 x)
  have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (r.free_position_word sc [i,k] x).const_mul (r.shift 0 i x)
  have he (i : Axis) : r.shift 0 i x = (A.a r.t).2.2 i x :=
    congrArg (fun a : Aux => a.2.2 i x) (r.stationary hK).1
  have h := (((hd r).1 x).add hV).add hQ
  simp only [spatialDerivative, List.foldr_cons, List.foldr_nil, r.time_coeff_zero hK,
    he] at h
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

theorem gen_scalar_momentum_priced (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RadialRateJets (B * r.weight) (d r) ∧ ∀ x,
      HasDerivAt (fun s => (r.gen s x).pi)
        (d r x + ∑ i, (radialPrincipalWeight A r.t x sc (some i) *
          partialD (partialD (position r.w sc) i) i x +
          (A.a r.t).2.2 i x * partialD (velocity r.w sc) i x)) 0 := by
  obtain ⟨B,hB,d,hd⟩ := gen_scalar_momentum_remainder (A := A) hK hC
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hp := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (r.free_position_word sc [i,j] x).const_mul (r.scalarFluxCoeff 0 i j x)).add
    ((r.free_velocity_word sc [i] x).const_mul (r.shift 0 i x))
  have he (i : Axis) : r.shift 0 i x = (A.a r.t).2.2 i x :=
    congrArg (fun a : Aux => a.2.2 i x) (r.stationary hK).1
  have h := ((hd r).1 x).add hp
  simp only [spatialDerivative, List.foldr_cons, List.foldr_nil, r.flux_coeff_zero hK, he] at h
  have hs (i : Axis) (s : ℝ) :
      (∑ j, radialPrincipalWeight A r.t x sc (some i) * kr i j *
        partialD (partialD (position (r.free s) sc) j) i x) =
      radialPrincipalWeight A r.t x sc (some i) *
        partialD (partialD (position (r.free s) sc) i) i x := by
    simp [kr, mul_ite]
  have hdia (i : Axis) :
      (∑ j, radialPrincipalWeight A r.t x sc (some i) * kr i j *
        partialD (partialD (position r.w sc) j) i x) =
      radialPrincipalWeight A r.t x sc (some i) *
        partialD (partialD (position r.w sc) i) i x := by
    simp [kr, mul_ite]
  simp only [hs, hdia] at h
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
