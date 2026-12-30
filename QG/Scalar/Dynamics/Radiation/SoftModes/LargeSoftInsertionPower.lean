import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReachedEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseColourIncidentGraph

/-! A graph price for the radial energy insertion in a displaced, dilated frame. -/
noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private responseColour_inverseScaling_energy from QG.Scalar.Fields.Probes.Moments.ResponseColourIncidentGraph
open private graphBound_smul_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem softEnergy_raw_order {p : ℕ} {v : x.H.E} {H : ℝ}
    (h : x.F.energy.graphBound (↑(p+1 : ℕ)) v H) :
    ∃ a, Graph x.F.energy.operator v a ∧ x.F.energy.graphBound p a (2*H) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨u,hu,huN⟩ := h
  have hu' : Graph (E.power (1+(p:ℝ))) v u := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hu
  obtain ⟨z,hz,hzp⟩ := (powerAdd hE 1 (Nat.cast_nonneg p) v u).mp hu'
  obtain ⟨w,hw,hwN⟩ := powerMono hE (Nat.cast_le.mpr (Nat.le_succ p)) hu
  refine ⟨z-v, (powerOne E _ _).mp (by rwa [sub_add_cancel]), u-w, graphSub hzp hw, ?_⟩
  exact (norm_sub_le _ _).trans ((add_le_add huN (hwN.trans huN)).trans_eq (by ring))

private theorem softEnergy_scaled_raw (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {v a : x.H.E} (h : Graph x.F.energy.operator v a) :
    Graph x.F.energy.operator (S.scaling L v) (S.scaling L ((L : ℂ)⁻¹ • a)) := by
  rw [hF] at h ⊢
  apply (responseColour_inverseScaling_energy c S hL _ _).mp
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_smul]
  exact h

set_option maxHeartbeats 1000000 in
/-- A displacement ball and one additional incident order pay the two
conjugated energy actions. Dilation contributes a common inverse scale. -/
theorem softEnergy_insertion_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (p : ℕ)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hForward : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ (↑(p+1 : ℕ)) (↑(p+1 : ℕ)))
    (hBackward : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ p p) :
    ∃ C ≥ (1 : ℝ), ∀ {L R H : ℝ}, 0 < L → 1 ≤ R → ∀ {g : Amp}, Amplitude g →
      1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R →
      Amplitude (weightAmp (softConcentrationWeight c (p+3)) g) →
      normAmp (weightAmp (softConcentrationWeight c (p+3)) g) ≤ Real.sqrt R →
      Amplitude (weightAmp (softConcentrationWeight c (p+2)) g) →
      normAmp (weightAmp (softConcentrationWeight c (p+2)) g) ≤ Real.sqrt R →
      ∀ {v : x.H.E}, ‖v‖ ≤ H → x.F.energy.graphBound (↑(p+1 : ℕ)) v (H*R^(p+1)) →
        let D := (S.displacement g).trans (S.scaling L)
        ∃ a err, Graph x.F.energy.operator (D v) (D a) ∧
          Graph x.F.energy.operator (f.radial (D v)) (f.radial (D (a+err))) ∧
          x.F.energy.graphBound p err (C*L⁻¹*H*R^(2*p+1)) := by
  obtain ⟨C₁,hC₁,hDisp₁⟩ := softBall_displacement (c := c) S (p+1)
  obtain ⟨C₂,hC₂,hDisp₂⟩ := softBall_displacement (c := c) S p
  obtain ⟨A,hA,hFor⟩ := softHomogeneous_scaled S hF f.radial hd₀
    (Nat.cast_nonneg (p+1)) hRadial hForward
  obtain ⟨B,hB,hInv⟩ := softHomogeneous_scaled S hF f.radial.symm hd₀
    (Nat.cast_nonneg p) hRadialInv hBackward
  let K := 2*C₁*(1+B*A)
  have hK : 1 ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr hC₁) (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hB))]
  refine ⟨C₂*K, one_le_mul_of_one_le_of_one_le hC₂ hK, ?_⟩
  intro L R H hL hR g hg hD hw₁ hn₁ hw₂ hn₂ v hv ht D
  let W := S.scaling L
  let Z := S.displacement g
  let V := (W.trans f.radial).trans W.symm
  let scale : ℂ := (L : ℂ)⁻¹
  let u := Z v
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  have hH := (norm_nonneg v).trans hv
  have hR₀ := zero_le_one.trans hR
  have h₁ : E.graphBound (↑(p+1 : ℕ)) u (C₁*H*R^(p+1)) := by
    rw [hF] at ht
    simpa only [E,hF,u,Z] using (hDisp₁ hR hg hD hw₁ hn₁ hv ht).1
  have hPrice₁ := h₁
  obtain ⟨w,hw,hwN⟩ := h₁
  have h₂ : E.graphBound (↑(p+1 : ℕ)) (V u) (A*(C₁*H*R^(p+1))) := by
    obtain ⟨z,hz,hzN⟩ := hFor hL hw
    exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left hwN (zero_le_one.trans hA))⟩
  obtain ⟨a,ha,haP⟩ := softEnergy_raw_order hPrice₁
  obtain ⟨b,hb,hbP⟩ := softEnergy_raw_order h₂
  obtain ⟨s,hs,hsN⟩ := haP
  obtain ⟨t,ht,htN⟩ := hbP
  obtain ⟨z,hz,hzN⟩ := hInv hL ht
  let e := V.symm b-a
  have he : Graph (E.power p) e (z-s) := graphSub hz hs
  have heN : ‖z-s‖ ≤ K*H*R^(p+1) := by
    refine (norm_sub_le _ _).trans ((add_le_add
      (hzN.trans (mul_le_mul_of_nonneg_left htN (zero_le_one.trans hB))) hsN).trans_eq ?_)
    dsimp only [K]
    ring
  have hNorm : ‖e‖ ≤ K*H*R^(p+1) := (powerExpansive hE (Nat.cast_nonneg p) he).trans heN
  have heP : (S.fock c.hbar).energy.graphBound p e ((K*H*R^(p+1))*R^p) := by
    refine ⟨z-s, by simpa only [E,hF] using he, ?_⟩
    exact heN.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  have hOut := (hDisp₂ hR hg hD hw₂ hn₂ hNorm heP).2
  have hOut' : E.graphBound p (Z.symm e) (C₂*(K*H*R^(p+1))*R^p) := by
    simpa only [E,hF,Z] using hOut
  have hFinish := graphBound_smul_rare (a := scale) hOut'
  have hscale : ‖scale‖ = L⁻¹ := by
    simp only [scale, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
  let a₀ := scale • Z.symm a
  let err := scale • Z.symm e
  have hInput : D a₀ = W (scale • a) := by
    simp only [D,a₀,Z,W,LinearIsometryEquiv.trans_apply,map_smul,LinearIsometryEquiv.apply_symm_apply]
  have hSum : a₀+err = scale • Z.symm (V.symm b) := by
    rw [show a₀+err = scale • Z.symm (a+e) by simp only [a₀,err,map_add,smul_add]]
    dsimp only [e]
    abel
  have hOutEq : f.radial (D (a₀+err)) = W (scale • b) := by
    simp only [hSum,D,V,Z,W,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,map_smul,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_symm]
  have hUv : W (V u) = f.radial (D v) := by
    simp only [W,V,u,Z,D,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  refine ⟨a₀,err, ?_, ?_, ?_⟩
  · rw [hInput]
    exact softEnergy_scaled_raw S hF hL ha
  · rw [hOutEq, ← hUv]
    exact softEnergy_scaled_raw S hF hL hb
  · apply graphBound_mono_carry E hFinish
    rw [hscale, show 2*p+1 = (p+1)+p by omega, pow_add]
    ring_nf
    exact le_rfl

end QG.Scalar.Dynamics.Radiation
