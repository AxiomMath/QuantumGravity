import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore

/-! Power bounds for multiplicative energy transfer. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
open private cubic_power_dyad_capped cubic_power_dyad_norm cubic_power_dyad_price cubic_power_dyad_sum
  from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- A cap of size d(1+t) costs a factor d^m in the order-m graph bound. -/
theorem broad_power_degree (m k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (d : ℝ), 1 ≤ d → ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (D : Submodule ℂ H.E),
        (∀ (t : ℝ), 0 ≤ t → ∀ u : H.E, E.P (Iic t) u = u → u ∈ D) →
      ∀ (Q : D →ₗ[ℂ] H.E),
        (∀ x v : D, ⟪Q x, (v : H.E)⟫_ℂ = ⟪(x : H.E), Q v⟫_ℂ) →
      ∀ {K : ℝ}, 0 ≤ K →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          E.P (Iic (d*(1+t))) (Q v) = Q v) →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          ‖Q v‖ ≤ K*(1+t)^k*‖v.val‖) →
      ∀ (v : D) {y : H.E}, Graph (E.power ((m+k+2 : ℕ) : ℝ)) v.val y →
        E.graphBound (m : ℝ) (Q v) (C*d^m*K*‖y‖) := by
  let A := (2 : ℝ)^(m+k+2)*2^k*(2+1)^m
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A / (1-1/4), by positivity, ?_⟩
  intro d hd H E hE D hD Q hSym K hK hTransfer hNorm v y hy
  let band (u : H.E) (j : ℕ) : D :=
    ⟨E.P (responseIncidentDyad j) u,
      hD ((2 : ℝ)^j) (by positivity) _ (cubic_power_dyad_capped E j u)⟩
  have hRows (j : ℕ) : E.graphBound (m : ℝ) (Q (band v.val j))
      ((A*d^m*K*‖y‖) * (1/4 : ℝ)^j) := by
    let b := (2 : ℝ)^j
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hCap : E.P (Iic b) (band v.val j).val = (band v.val j).val :=
      cubic_power_dyad_capped E j v.val
    obtain ⟨z, hz, hzN⟩ := reached_wait_capped_power E hE
      (show 0 ≤ d*(1+b) by positivity) (Nat.cast_nonneg m) (hTransfer b hb _ hCap)
    refine ⟨z, hz, hzN.trans ?_⟩
    rw [Real.rpow_natCast]
    let cost := K*(1+b)^k * ((2 : ℝ)^(m+k+2) / b^(m+k+2) * ‖y‖)
    have hBand : ‖(band v.val j).val‖ ≤ ((2 : ℝ)^(m+k+2) / b^(m+k+2)) * ‖y‖ :=
      cubic_power_dyad_norm E hE j (m+k+2) hy
    have hWidth : 1+d*(1+b) ≤ d*(1+b+1) := by
      rw [mul_add d (1+b) 1, mul_one]
      linarith only [hd]
    have hPrice : (1+b+1)^m * cost ≤ (A*K*‖y‖) * (1/4 : ℝ)^j :=
      cubic_power_dyad_price m k j le_rfl hK (norm_nonneg y)
    calc
      _ ≤ (1+d*(1+b))^m * cost :=
        mul_le_mul_of_nonneg_left
          ((hNorm b hb _ hCap).trans (mul_le_mul_of_nonneg_left hBand (by positivity)))
          (by positivity)
      _ ≤ (d*(1+b+1))^m * cost := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hWidth _) (by dsimp only [cost]; positivity)
      _ = d^m * ((1+b+1)^m * cost) := by rw [mul_pow, mul_assoc]
      _ ≤ d^m * ((A*K*‖y‖) * (1/4 : ℝ)^j) := mul_le_mul_of_nonneg_left hPrice (by positivity)
      _ = _ := by ring
  obtain ⟨u, hu, z, hz, hzN⟩ := response_graph_geometric_series E hE
    (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) _ hRows
  have hTest (x : D) : ⟪(x : H.E), u⟫_ℂ = ⟪(x : H.E), Q v⟫_ℂ := by
    have hLeft := hu.mapL (innerSL ℂ (x : H.E))
    have hRight := (cubic_power_dyad_sum E v.val).mapL (innerSL ℂ (Q x))
    simp only [innerSL_apply_apply] at hLeft hRight
    rw [← hSym x v]
    refine hLeft.unique (hRight.congr_fun ?_)
    intro j
    exact (hSym x (band v.val j)).symm
  have hEq : u = Q v := by
    apply ext_inner_left ℂ
    intro x
    have hLeft := (cubic_power_dyad_sum E x).mapL (innerSLFlip ℂ u)
    have hRight := (cubic_power_dyad_sum E x).mapL (innerSLFlip ℂ (Q v))
    simp only [innerSLFlip_apply_apply] at hLeft hRight
    exact hLeft.unique (hRight.congr_fun fun j => hTest (band x j))
  refine ⟨z, hEq ▸ hz, hzN.trans_eq ?_⟩
  ring

/-- Carry the multiplicative cap estimate back to the joint fluctuation core. -/
theorem broad_comoving (c : Constants) (k : ℕ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (d : ℝ), 1 ≤ d → ∀ {L : ℝ} (hL : 1 ≤ L),
      let J := completedSectors.jointEnergy c.hbar 1
      let E := completedSectors.jointEnergy (L*c.hbar) 1
      let D := (idealColourEnergyPower completedSectors c).domain
      ∀ (T : D →ₗ[ℂ] completedHilbert.E) {K : ℝ}, 0 ≤ K →
        (∀ u v : D, ⟪T u,(v:completedHilbert.E)⟫_ℂ = ⟪(u:completedHilbert.E),T v⟫_ℂ) →
        (∀ t ≥ (0:ℝ), ∀ v : D, E.P (Iic t) v.val = v.val →
          E.P (Iic (d*(1+t))) (T v) = T v ∧ ‖T v‖ ≤ K*(1+t)^k*‖v.val‖) →
        ∃ A : Module.End ℂ (movingEnergyCore J),
          (∀ v, (A v).val = (completedSectors.scaling L).symm
            (T (newtonCubicScaled c hL (newtonJointToFree completedSectors c v)))) ∧
          ∀ m, movingCoreBound A m (m+k+2) (C m * d^m * K) := by
  choose C hC price using fun m => broad_power_degree m k
  refine ⟨C,hC,?_⟩
  intro d hd L hL J E D T K hK hSym hCap
  let S := completedSectors
  let V := S.scaling L
  let u := (newtonCubicScaled c hL).comp (newtonJointToFree S c)
  let A := V.symm.toLinearMap.comp (T.comp u)
  have hL₀ := zero_lt_one.trans_le hL
  have hE := S.joint_nonnegative (mul_pos hL₀ c.quantum) zero_le_one
  have hD (t : ℝ) (ht : 0 ≤ t) (v : completedHilbert.E) (hv : E.P (Iic t) v = v) :
      v ∈ D := newton_cubic_scaled_joint_domain S c hL₀ ht hv
  have bound (m : ℕ) (v : movingEnergyCore J) :
      J.graphBound m (A v) (C m * d^m * K * ‖movingCorePower J (m+k+2) v‖) := by
    let y := movingCorePower J (m+k+2) v
    have hy : Graph (E.power ((m+k+2:ℕ):ℝ)) (u v).val (V y) :=
      (rareReturn_incident_joint_dilation S hL₀ (m+k+2) v.val y).mpr
        (movingCorePower_graph J (m+k+2) v)
    obtain ⟨z,hz,hzN⟩ := price m d hd E hE D hD T hSym hK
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

end QG.Scalar.Dynamics.Radiation
