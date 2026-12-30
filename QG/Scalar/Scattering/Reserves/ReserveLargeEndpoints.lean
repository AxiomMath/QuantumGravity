import QG.Scalar.Scattering.Reserves.CellProfile

/-! The endpoints of the existing large-count profile are continuous locally
on the eligible spatial momenta, including at the lower-edge transition. -/

noncomputable section
open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private middleEnergy endEnergy leftEndpoint energyEndpoint rightEndpoint
  energyLogMass_lt middleEnergy_bounds endEnergy_bounds
  from QG.Scalar.Scattering.Reserves.CellProfile

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

theorem reserve_eligible_open (c : Constants) (M : UpperMesh) (j : ℕ) :
    IsOpen {P | eligible c M j P} :=
  isClosed_singleton.isOpen_compl.inter (isOpen_lt (continuous_norm.div_const _) continuous_const)

private theorem reserve_energyLogMass_continuousAt {E : Space3 → ℝ} {P : Space3}
    (hE : ContinuousAt E P) (h : ‖P‖ / c.mass < E P) :
    ContinuousAt (fun Q => energyLogMass c ϑ Q (E Q)) P := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hpos : ‖P‖ < c.mass * E P := by
    simpa only [mul_comm] using (div_lt_iff₀ hm).mp h
  unfold energyLogMass
  refine ContinuousAt.log (((continuousAt_const.mul hE).pow 2 |>.sub
    (continuous_norm.continuousAt.pow 2)).sqrt.div_const _) ?_
  exact (div_pos (Real.sqrt_pos.2 (sub_pos.mpr
    ((sq_lt_sq₀ (norm_nonneg P) ((norm_nonneg P).trans hpos.le)).mpr hpos))) ϑ.massUnit_pos).ne'

private theorem reserve_right_eq_energy {P : Space3} (hP : eligible c M j P) :
    (largeProfile c M ϑ j m).right P =
      energyEndpoint c M ϑ j (fun _ => Real.exp (-(m : ℝ)^2)) P := by
  let w : Space3 → ℝ := fun _ => Real.exp (-(m : ℝ)^2)
  change rightEndpoint c M ϑ j w (fun _ => 1) P = _
  unfold rightEndpoint
  split
  next h =>
    have hmid := (middleEnergy_bounds c M j hP).1
    have hmiddle := energyLogMass_lt c ϑ P h ((le_max_left _ _).trans_lt hmid)
    have hend := endEnergy_bounds c M j (labWidth := w) hP (Real.exp_pos (-(m : ℝ)^2))
    have hright := energyLogMass_lt c ϑ P
      ((le_max_right _ _).trans_lt (hmid.trans hend.1)) hend.2
    apply min_eq_left
    change energyLogMass c ϑ P (endEnergy c M j w P) ≤
      energyLogMass c ϑ P (middleEnergy c M j P) + 1 *
        (energyLogMass c ϑ P (M.edge (j+1)) - energyLogMass c ϑ P (M.edge j))
    linarith
  next _ => rfl

theorem reserve_largeEndpoints_continuousAt {P : Space3} (hP : eligible c M j P) :
    ContinuousAt (largeProfile c M ϑ j m).left P ∧
      ContinuousAt (largeProfile c M ϑ j m).right P := by
  let w : Space3 → ℝ := fun _ => Real.exp (-(m : ℝ)^2)
  have hmid : Continuous (middleEnergy c M j) := by
    unfold middleEnergy
    fun_prop
  have hend : Continuous (endEnergy c M j w) := by
    unfold endEnergy w
    exact hmid.add (continuous_const.min ((continuous_const.sub hmid).div_const _))
  have hleft := (le_max_right (M.edge j) (‖P‖ / c.mass)).trans_lt
    (middleEnergy_bounds c M j hP).1
  have hright := hleft.trans (endEnergy_bounds c M j (labWidth := w) hP (Real.exp_pos (-(m : ℝ)^2))).1
  refine ⟨reserve_energyLogMass_continuousAt hmid.continuousAt hleft, ?_⟩
  apply (reserve_energyLogMass_continuousAt (ϑ := ϑ) (E := endEnergy c M j w) hend.continuousAt hright).congr
  filter_upwards [(reserve_eligible_open c M j).mem_nhds hP] with Q hQ
  exact (reserve_right_eq_energy hQ).symm

theorem reserve_largeEndpoints_neg (P : Space3) :
    (largeProfile c M ϑ j m).left (-P) = (largeProfile c M ϑ j m).left P ∧
      (largeProfile c M ϑ j m).right (-P) = (largeProfile c M ϑ j m).right P := by
  change leftEndpoint c M ϑ j (-P) = leftEndpoint c M ϑ j P ∧
    rightEndpoint c M ϑ j (fun _ => Real.exp (-(m : ℝ)^2)) (fun _ => 1) (-P) =
      rightEndpoint c M ϑ j (fun _ => Real.exp (-(m : ℝ)^2)) (fun _ => 1) P
  simp only [rightEndpoint, energyEndpoint, endEnergy, leftEndpoint, middleEnergy, energyLogMass, norm_neg, and_self]

end QG.Scalar.Scattering
