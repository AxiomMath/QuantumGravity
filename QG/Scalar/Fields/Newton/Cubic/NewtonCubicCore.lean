import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! The joint fluctuation domain for the two sides of a Newton rotation.
An additive band estimate in the scaled picture acts on this same domain. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- Forget only the number weight. The underlying vector is unchanged. -/
def newtonJointToFree {H : Hilbert} (S : Sectors H) (c : Constants) :
    movingEnergyCore (S.jointEnergy c.hbar 1) →ₗ[ℂ]
      movingEnergyCore (S.fock c.hbar).energy :=
  Submodule.inclusion fun v hv => (Submodule.mem_iInf _).mpr fun m => by
    have h := movingCorePower_graph (S.jointEnergy c.hbar 1) m ⟨v,hv⟩
    exact (QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum (Nat.cast_nonneg m) h).2.choose_spec.1.1

theorem newton_joint_to_free_power {H : Hilbert} (S : Sectors H) (c : Constants)
    (m : ℕ) (v : movingEnergyCore (S.jointEnergy c.hbar 1)) :
    ‖movingCorePower (S.fock c.hbar).energy m (newtonJointToFree S c v)‖ ≤
      ‖movingCorePower (S.jointEnergy c.hbar 1) m v‖ := by
  obtain ⟨z,hz,hzN⟩ := (QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum (Nat.cast_nonneg m)
    (movingCorePower_graph _ m v)).2
  rw [graphUnique (movingCorePower_graph _ m (newtonJointToFree S c v)) hz]
  exact hzN

/-- Transport a polynomial cap estimate back through dilation at every power.
The input to the laboratory operator is the same graph point as in
`newton_cubic_translation`. -/
theorem newton_cubic_comoving (c : Constants) (k : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ {L : ℝ} (hL : 1 ≤ L),
      let J := completedSectors.jointEnergy c.hbar 1
      let E := completedSectors.jointEnergy (L*c.hbar) 1
      let D := (idealColourEnergyPower completedSectors c).domain
      ∀ (T : D →ₗ[ℂ] completedHilbert.E) {K : ℝ}, 0 ≤ K →
        (∀ u v : D, ⟪T u,(v:completedHilbert.E)⟫_ℂ = ⟪(u:completedHilbert.E),T v⟫_ℂ) →
        (∀ t ≥ (0:ℝ), ∀ v : D, E.P (Iic t) v.val = v.val →
          E.P (Iic (t+d)) (T v) = T v ∧ ‖T v‖ ≤ K*(1+t)^k*‖v.val‖) →
        ∃ A : Module.End ℂ (movingEnergyCore J),
          (∀ v, (A v).val = (completedSectors.scaling L).symm
            (T (newtonCubicScaled c hL (newtonJointToFree completedSectors c v)))) ∧
          ∀ m, movingCoreBound A m (m+k+2) (C m * K) := by
  choose C hC price using fun m => newton_cubic_power_degree m k d hd
  refine ⟨C,hC,?_⟩
  intro L hL J E D T K hK hSym hCap
  let S := completedSectors
  let V := S.scaling L
  let u := (newtonCubicScaled c hL).comp (newtonJointToFree S c)
  let A := V.symm.toLinearMap.comp (T.comp u)
  have hL₀ := zero_lt_one.trans_le hL
  have hE := S.joint_nonnegative (mul_pos hL₀ c.quantum) zero_le_one
  have hD (t : ℝ) (ht : 0 ≤ t) (v : completedHilbert.E) (hv : E.P (Iic t) v = v) :
      v ∈ D := newton_cubic_scaled_joint_domain S c hL₀ ht hv
  have bound (m : ℕ) (v : movingEnergyCore J) :
      J.graphBound m (A v) (C m * K * ‖movingCorePower J (m+k+2) v‖) := by
    let y := movingCorePower J (m+k+2) v
    have hy : Graph (E.power ((m+k+2:ℕ):ℝ)) (u v).val (V y) :=
      (rareReturn_incident_joint_dilation S hL₀ (m+k+2) v.val y).mpr
        (movingCorePower_graph J (m+k+2) v)
    obtain ⟨z,hz,hzN⟩ := price m E hE D hD T hSym hK
      (fun t ht w hw => (hCap t ht w hw).1) (fun t ht w hw => (hCap t ht w hw).2) (u v) hy
    refine ⟨V.symm z,(rareReturn_incident_joint_dilation S hL₀ m _ _).mp ?_,?_⟩
    · change Graph (E.power m) (V (V.symm (T (u v)))) (V (V.symm z))
      rwa [V.apply_symm_apply,V.apply_symm_apply]
    · rw [V.symm.norm_map]
      rwa [V.norm_map] at hzN
  have mem (v : movingEnergyCore J) : A v ∈ movingEnergyCore J :=
    (Submodule.mem_iInf _).mpr fun m => (bound m v).choose_spec.1.1
  let B := A.codRestrict (movingEnergyCore J) mem
  refine ⟨B,fun _ => rfl,?_⟩
  intro m v
  obtain ⟨z,hz,hzN⟩ := bound m v
  rw [graphUnique (movingCorePower_graph J m (B v)) hz]
  exact hzN

end QG.Scalar.Fields
