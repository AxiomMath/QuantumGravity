import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached

/-! The raw radial energy insertion on reached columns with a norm and graph price. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private softReached_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1300000 in
/-- The bounded-energy insertion estimate extends to reached columns
with the same stage threshold and the cubic price at their original radius. -/
theorem softEnergy_reached_radial_band (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {ξ : ℝ}, 0 < ξ → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10 : ℝ) →
      ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H → x.F.energy.graphBound k v (H*R^k) →
      let z := S.scaling L (S.displacement (L • toAmp c y) v)
      ∃ u e, Graph x.F.energy.operator z u ∧
        Graph x.F.energy.operator (f.radial z) (f.radial u + e) ∧
        ‖e‖ ≤ L^(-3+ξ) * R^3 * H := by
  obtain ⟨ε, hε, hBand⟩ := softEnergy_radial_band R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε, hε, ?_⟩
  intro M hM ξ hξ
  let η := min (1/100) (ξ/8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/100 := min_le_left ..
  have hη₂ : η ≤ ξ/8 := min_le_right ..
  obtain ⟨k, hk⟩ := exists_nat_ge (1+10/η)
  have hk₁ : (1 : ℝ) ≤ k := (le_add_of_nonneg_right (by positivity)).trans hk
  have hk₁' : 1 ≤ k := by exact_mod_cast hk₁
  have hGap : (10:ℝ) ≤ η*((k:ℝ)-(1:ℕ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (by norm_num at ⊢; linarith)
  have hGap₀ : (10:ℝ) ≤ η*((k:ℝ)-(0:ℕ)) :=
    hGap.trans (mul_le_mul_of_nonneg_left (by norm_num) hη.le)
  obtain ⟨C, hC, hDisp⟩ := softBall_displacement (c := c) S 1
  obtain ⟨K, hK, hRadial⟩ := hOrder
  let B := (K+1)*(2*(1+C))
  refine ⟨k, hk₁', ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hBand M hM (show 0 < ξ/8 by positivity),
    softLabel_radius c M hM 3 (show (0:ℝ) < 1 by norm_num), softLabel_maximum M,
    eventually_ge_atTop B,
    (tendsto_rpow_atTop (show 0 < ξ/2 by positivity)).eventually_ge_atTop 2]
      with L hL hBand hLabel hMax hAbsorb hTwo
  intro y hy hY ha hStage R hR hRTop v H hv hTop z
  let E := x.F.energy
  let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
  let r := R*L^η
  let I := Icc (0:ℝ) r
  let w := E.P I v
  let t := E.P Iᶜ v
  have hE := (freeOrbit x.F c.quantum).positive
  have hH := (norm_nonneg v).trans hv
  have hLp := zero_lt_one.trans_le hL
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow hL hη.le)
  have hrTop : r ≤ L^(91/100 : ℝ) := calc
    _ ≤ L^(9/10 : ℝ)*L^η := mul_le_mul_of_nonneg_right hRTop (by positivity)
    _ = L^(9/10+η) := (Real.rpow_add hLp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hw : boundedEnergy x r w := by
    change (E.P (Iic r) * E.P I) v = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
      inter_eq_right.mpr (fun _ h => h.2)]
  obtain ⟨u, e, hu, he, heN⟩ := hBand hy hY ha hStage hr hrTop hw
  have hwN : ‖w‖ ≤ H := (response_projection_contract E measurableSet_Icc v).trans hv
  have hePrice : ‖e‖ ≤ L^(-3+ξ/2)*R^3*H := calc
    _ ≤ L^(-3+ξ/8)*r^3*H := heN.trans (mul_le_mul_of_nonneg_left hwN (by positivity))
    _ = L^(-3+ξ/8+3*η)*R^3*H := by
      dsimp only [r]
      rw [mul_pow, ← Real.rpow_mul_natCast hLp.le]
      calc
        _ = (L^(-3+ξ/8) * L^(η*(3:ℕ)))*R^3*H := by ring
        _ = _ := by
          rw [← Real.rpow_add hLp]
          congr 3
          push_cast
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)) hH
  have htN : ‖t‖ ≤ L^(-10:ℝ)*H := by
    obtain ⟨p,hp,hpN⟩ := softReached_tail E hE hL hR hH (Nat.zero_le k) hGap₀ hTop
    rw [Nat.cast_zero, powerZero] at hp
    simpa only [t, I, r, hp, pow_zero, mul_one] using hpN
  have hR₄ : R ≤ L^(4:ℕ) := by
    rw [← Real.rpow_natCast]
    exact hRTop.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have htP : E.graphBound 1 t ((L^(-10:ℝ)*H)*L^(4:ℕ)) := by
    obtain ⟨p,hp,hpN⟩ := softReached_tail E hE hL hR hH hk₁' hGap hTop
    exact ⟨p, by simpa only [Nat.cast_one] using hp, by
      rw [pow_one] at hpN
      exact hpN.trans (mul_le_mul_of_nonneg_left hR₄ (by positivity))⟩
  obtain ⟨hg, hPair, hWeighted, hWeightN⟩ := hLabel hy hY ha
  have hd := hMax hY
  have hd₄ : (1+L^2*normAmp y^2)*L ≤ L^(4:ℕ) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) from rfl, Real.rpow_natCast] at hd
    exact (mul_le_mul_of_nonneg_right hd hLp.le).trans_eq (by ring)
  have hPair₄ : 1 + (pairAmp (L • toAmp c y)
      (weightAmp (fun k => c.hbar*‖k‖) (L • toAmp c y))).re ≤ L^(4:ℕ) := by
    rw [hPair]
    exact (le_mul_of_one_le_right (by positivity) hL).trans hd₄
  change x.F.energy.graphBound 1 t _ at htP
  rw [hF] at htP
  obtain ⟨p, hp, hpN⟩ := (hDisp (one_le_pow₀ hL) hg hPair₄ hWeighted
    (hWeightN.trans (Real.sqrt_le_sqrt (by rwa [Real.rpow_one]))) htN
    (by simpa only [pow_one, Nat.cast_one] using htP)).1
  obtain ⟨s, hs, hsN⟩ := outgoing_scaling_absorbs_moment (c := c) S hLp 1 hp
  rw [Nat.cast_one, Real.rpow_one, Real.rpow_one, LinearIsometryEquiv.norm_map] at hsN
  have hsPrice : ‖s‖ ≤ 2*(1+C)*L^(-6:ℝ)*H := by
    have hBase : L^(-10:ℝ)*H ≤ L^(-6:ℝ)*H :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hH
    have hInv : L⁻¹ ≤ 1 := (inv_le_one₀ hLp).mpr hL
    have hpPrice : ‖p‖ ≤ C * (L^(-6:ℝ)*H) := by
      refine hpN.trans_eq ?_
      rw [pow_one, ← Real.rpow_natCast L 4, Nat.cast_ofNat]
      calc
        _ = C * ((L^(-10:ℝ)*L^(4:ℝ))*H) := by ring
        _ = _ := by rw [← Real.rpow_add hLp]; norm_num
    calc
      _ ≤ 2*(‖t‖ + ‖p‖) :=
        hsN.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_of_le_one_left (norm_nonneg p) hInv)) (by norm_num))
      _ ≤ 2*(L^(-6:ℝ)*H + C*(L^(-6:ℝ)*H)) :=
        mul_le_mul_of_nonneg_left (add_le_add (htN.trans hBase) hpPrice) (by norm_num)
      _ = _ := by ring
  have htShift : Graph (E.power 1) (D t) s := by
    change Graph (x.F.energy.power 1) (D t) s
    rw [hF]
    simpa only [Nat.cast_one, D, LinearIsometryEquiv.trans_apply] using hs
  obtain ⟨q, hq, hqN⟩ := hRadial (D t) (mem_univ _) s htShift
  have htRaw : Graph E.operator (D t) (s - D t) :=
    (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have htRadial : Graph E.operator (f.radial (D t)) (q - f.radial (D t)) :=
    (powerOne E _ _).mp (by rwa [sub_add_cancel])
  let eTail := q - f.radial s
  have hTailPrice : ‖eTail‖ ≤ L^(-3+ξ/2)*R^3*H := by
    calc
      _ ≤ K*‖s‖ + ‖s‖ := (norm_sub_le _ _).trans
        (by rw [LinearIsometryEquiv.norm_map]; exact add_le_add hqN le_rfl)
      _ = (K+1)*‖s‖ := by ring
      _ ≤ B*L^(-6:ℝ)*H := (mul_le_mul_of_nonneg_left hsPrice (by positivity)).trans_eq
        (by dsimp only [B]; ring)
      _ ≤ L*L^(-6:ℝ)*H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAbsorb (by positivity)) hH
      _ = L^(-5:ℝ)*H := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hLp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hL
        (by linarith)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))) hH
  have hSplit : D w + D t = D v := by
    rw [← map_add, response_projection_complement I measurableSet_Icc v]
  change Graph E.operator (D w) u at hu
  change Graph E.operator (f.radial (D w)) (f.radial u+e) at he
  have hInput := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hu) (graphMem.mp htRaw))
  have hOutput := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp he) (graphMem.mp htRadial))
  rw [hSplit] at hInput
  rw [← map_add f.radial (D w) (D t), hSplit] at hOutput
  have hSum : f.radial u + e + (q-f.radial (D t)) =
      f.radial (u+(s-D t)) + (e+eTail) := by
    simp only [eTail, map_add, map_sub]
    abel
  rw [hSum] at hOutput
  refine ⟨u+(s-D t), e+eTail, hInput, hOutput, (norm_add_le _ _).trans ?_⟩
  calc
    _ ≤ L^(-3+ξ/2)*R^3*H + L^(-3+ξ/2)*R^3*H := add_le_add hePrice hTailPrice
    _ = (2 * L^(-3+ξ/2))*R^3*H := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hH
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show L^(-3+ξ) = L^(ξ/2)*L^(-3+ξ/2) by
        rw [← Real.rpow_add hLp]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right hTwo (by positivity)

/-- Pull the same energy defect back through the radial map and the
moving frame without changing its norm. -/
theorem softEnergy_reached_radial_pullback (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {ξ : ℝ}, 0 < ξ → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10 : ℝ) →
      ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H → x.F.energy.graphBound k v (H*R^k) →
      let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
      ∀ {a : x.H.E}, Graph x.F.energy.operator (D v) (D a) →
        ∃ err, Graph x.F.energy.operator (f.radial (D v)) (f.radial (D (a+err))) ∧
          ‖err‖ ≤ L^(-3+ξ) * R^3 * H := by
  obtain ⟨ε, hε, hBand⟩ :=
    softEnergy_reached_radial_band R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε,hε,?_⟩
  intro M hM ξ hξ
  obtain ⟨k,hk,hBand⟩ := hBand M hM hξ
  refine ⟨k,hk,?_⟩
  filter_upwards [hBand] with L hL
  intro y hy hY hAmp hStage R hR hRange v H hv hTop D a ha
  obtain ⟨u,e,hu,he,heN⟩ := hL hy hY hAmp hStage hR hRange hv hTop
  have hu' : Graph x.F.energy.operator (D v) u := hu
  rw [graphUnique hu' ha] at he
  change Graph x.F.energy.operator (f.radial (D v)) (f.radial (D a) + e) at he
  refine ⟨D.symm (f.radial.symm e), ?_, by simpa only [LinearIsometryEquiv.norm_map] using heN⟩
  simpa only [map_add, LinearIsometryEquiv.apply_symm_apply] using he

end QG.Scalar.Dynamics.Radiation
