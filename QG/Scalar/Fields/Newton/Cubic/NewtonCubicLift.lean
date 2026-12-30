import QG.Scalar.Fields.Newton.Cubic.NewtonCubicInput
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentJointGraph

/-! Lift the free graph estimates for the Newton profile polynomial to the
joint graph by summing exact number sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private cubic_input_energy_slice from QG.Scalar.Fields.Newton.Cubic.NewtonCubicInput
open private energy_bounded_wave joint_power_wave from QG.Boson.JointFlight
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

private theorem cubic_lift_slice_price (S : Sectors H) (c : Constants) (p d j : ℕ)
    {v y z : H.E} (hy : Graph ((S.jointEnergy c.hbar 1).power (↑(p+d) : ℝ)) v y)
    (hz : Graph ((S.fock c.hbar).energy.power p) (orderedCount S j v) z) :
    ‖z‖ ≤ ((1+(j : ℝ))^d)⁻¹ * ‖y‖ := by
  let h := c.hbar
  let E := (S.fock h).energy
  let a : ℝ := 1+j
  have ha : 0 < a := by positivity
  let ψ (e : ℝ) : ℂ := (((1+max e 0)^p/(1+max e 0+(j : ℝ))^(p+d) : ℝ) : ℂ)
  have hBound (e : ℝ) : ‖ψ e‖ ≤ (a^d)⁻¹ := by
    let x := 1+max e 0
    have hx : 1 ≤ x := le_add_of_nonneg_right (le_max_right _ _)
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hPos : 0 < x+(j : ℝ) := by linarith
    have hPair : x^p*a^d ≤ (x+(j : ℝ))^(p+d) := calc
      _ ≤ (x+(j : ℝ))^p*(x+(j : ℝ))^d :=
        mul_le_mul (pow_le_pow_left₀ hx₀ (le_add_of_nonneg_right hj) p)
          (pow_le_pow_left₀ ha.le (show a ≤ x+(j : ℝ) by dsimp only [a]; linarith) d)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]
    change ‖((x^p/(x+(j : ℝ))^(p+d) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (x+(j : ℝ))^(p+d)/(a^d)/(x+(j : ℝ))^(p+d) :=
        div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos ha d)).mpr hPair) (by positivity)
      _ = _ := by field_simp
  have hψ : IsBoundedBorel ψ := ⟨by dsimp only [ψ]; fun_prop, _, hBound⟩
  have hWave := (joint_power_wave S h 1 (p+d : ℕ) v y).mp hy
  have hZ := (S.energy_graph (hbar := h) (powerMeas p) _ _).mp hz
  have hEq : z = E.bounded ψ (orderedCount S j y) := by
    apply S.ext
    intro k
    have hMult := energy_bounded_wave S (h := h) hψ k (orderedCount S j y)
    by_cases hk : k = j
    · subst k
      filter_upwards [hWave j, hZ j, hMult, orderedCount_wave_same S j v,
        orderedCount_wave_same S j y] with k hy hz hm hv hjy
      have hNonneg : 0 ≤ (freeTotal h k).1 := by
        rw [freeTotal_time]
        exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
      have hDen : (1+(freeTotal h k).1+(j : ℝ)) ≠ 0 := by positivity
      have hScalar : ψ (freeTotal h k).1 * powerSymbol (p+d : ℕ) ((shellEnergy h 1).value j k) =
          powerSymbol p (freeTotal h k).1 := by
        rw [shellEnergy_value, mul_one]
        simp only [ψ, max_eq_left hNonneg, powerSymbol, Real.rpow_natCast, ← Complex.ofReal_mul,
          ← add_assoc]
        exact congrArg Complex.ofReal (div_mul_cancel₀ _ (pow_ne_zero (p+d) hDen))
      rw [hm, hz, hv, hjy, hy, smul_smul, hScalar]
    · filter_upwards [hZ k, hMult, orderedCount_wave_other S hk v, orderedCount_wave_other S hk y]
        with x hz hm hv hy
      rw [hm, hz, hv, hy, Pi.zero_apply, smul_zero, smul_zero]
  have hContract : ‖orderedCount S j y‖ ≤ ‖y‖ :=
    (fromSpectral (S.fock h).number).toEvents.contract (measurableSet_singleton _) y
  rw [hEq]
  exact ((E.bounded ψ).le_of_opNorm_le (boundedNorm E hψ (by positivity) hBound) _).trans
    (mul_le_mul_of_nonneg_left hContract (by positivity))

private theorem cubic_lift_cap_price (S : Sectors H) (h : ℝ) (m : ℕ) {a : ℝ}
    (ha : 0 ≤ a) {v : H.E} (hv : (S.fock h).number.P (Iic a) v = v) :
    (S.fock h).number.graphBound m v ((1+a)^m * ‖v‖) := by
  let N := (S.fock h).number
  let f (e : ℝ) : ℂ := ((((1+min (max e 0) a)^m) : ℝ) : ℂ)
  have hF (e : ℝ) : ‖f e‖ ≤ (1+a)^m := by
    have hValue : 0 ≤ min (max e 0) a := le_min (le_max_right _ _) ha
    dsimp only [f]
    have hBase : 0 ≤ 1+min (max e 0) a := add_nonneg zero_le_one hValue
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hBase _)]
    exact pow_le_pow_left₀ hBase (add_le_add_right (min_le_right _ _) 1) m
  have hf : IsBoundedBorel f := ⟨by dsimp only [f]; fun_prop, _, hF⟩
  let w := N.bounded f v
  refine ⟨w, (S.number_graph (hbar := h) (powerMeas m) v w).mpr ?_,
    (N.bounded f).le_of_opNorm_le (boundedNorm N hf (by positivity) hF) v⟩
  intro j
  have hCut := (S.fock h).count (Iic a) measurableSet_Iic j v
  rw [hv] at hCut
  filter_upwards [ShellObservable.number.spectral_bounded S hf j v, hCut] with k hW hC
  change S.wave j w k = f j • S.wave j v k at hW
  change S.wave j v k = (if (j : ℝ) ∈ Iic a then S.wave j v k else 0) at hC
  rw [hW]
  by_cases hj : (j : ℝ) ≤ a
  · simp only [f, max_eq_left (Nat.cast_nonneg j), min_eq_left hj, powerSymbol, Real.rpow_natCast]
  · have hZero : S.wave j v k = 0 := hC.trans (ite_eq_right hj)
    rw [hZero, smul_zero, smul_zero]

/-- A fixed number transfer together with the two free graph estimates
lifts to the maximal joint graph on a general moving-core input. -/
theorem newton_cubic_lift (m n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c : Constants,
      let E := (completedSectors.fock c.hbar).energy
      let J := completedSectors.jointEnergy c.hbar 1
      let N := (completedSectors.fock c.hbar).number
      ∀ (P : Module.End ℂ (movingEnergyCore E)) {B : ℝ}, 0 ≤ B →
        movingCoreBound P 0 n B → movingCoreBound P m (m+n) B →
        (∀ a ≥ (0:ℝ), ∀ u : movingEnergyCore E, N.P (Iic a) u.1 = u.1 →
          N.P (Iic (a+11)) (P u).1 = (P u).1) →
        ∀ (v : movingEnergyCore E) {y : completedHilbert.E},
          Graph (J.power ((m+n+3:ℕ):ℝ)) v.1 y →
          J.graphBound (m:ℝ) (P v).1 (C*B*‖y‖) := by
  let b (j : ℕ) : ℝ := ((1+(j : ℝ))^3)⁻¹
  have hb (j : ℕ) : 0 ≤ b j := by dsimp only [b]; positivity
  have hSummable : Summable b := by
    have h := (Real.summable_one_div_nat_add_rpow 1 3).mpr (by norm_num)
    have hAbs (j : ℕ) : |(j : ℝ)+1| = (j : ℝ)+1 := abs_of_nonneg (by positivity)
    simpa only [b, hAbs, Real.rpow_ofNat, one_div, add_comm (1:ℝ)] using h
  have hTsum : 0 ≤ ∑' j, b j := tsum_nonneg hb
  let D : ℝ := 2^m * (1+12^m)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D*(∑' j, b j), mul_nonneg hD hTsum, ?_⟩
  intro c E J N P B hB hP₀ hPₘ hTransfer v y hy
  let S := completedSectors
  let V (j : ℕ) : movingEnergyCore E := ⟨orderedCount S j v.1,
    (Submodule.mem_iInf _).mpr fun p =>
      (cubic_input_energy_slice S c.hbar p j (movingCorePower_graph E p v)).1⟩
  have hSingle (j : ℕ) : N.P (Iic (j : ℝ)) (V j).1 = (V j).1 := by
    change N.P (Iic (j : ℝ)) (N.P {(j : ℝ)} v.1) = N.P {(j : ℝ)} v.1
    have hSet : Iic (j : ℝ) ∩ {(j : ℝ)} = {(j : ℝ)} :=
      inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
    rw [← mul_apply_eq_comp, ← N.inter _ _ measurableSet_Iic (measurableSet_singleton _), hSet]
  have hRaw (u : movingEnergyCore E) : ‖(P u).1‖ ≤ B * ‖movingCorePower E n u‖ := by
    have hZero : Graph (E.power 0) (P u).1 (movingCorePower E 0 (P u)) := by
      simpa only [Nat.cast_zero] using movingCorePower_graph E 0 (P u)
    rw [(powerZero E _ _).mp hZero]
    exact hP₀ u
  have hPiece (j : ℕ) : J.graphBound (m:ℝ) (P (V j)).1 (D*b j*B*‖y‖) := by
    have hPriceₙ : ‖movingCorePower E n (V j)‖ ≤ ((1+(j : ℝ))^(m+3))⁻¹*‖y‖ :=
      cubic_lift_slice_price S c n (m+3) j
        (by rwa [show n+(m+3) = m+n+3 by omega]) (movingCorePower_graph E n (V j))
    have hPriceₘ : ‖movingCorePower E (m+n) (V j)‖ ≤ b j*‖y‖ :=
      cubic_lift_slice_price S c (m+n) 3 j hy (movingCorePower_graph E (m+n) (V j))
    have he := (hPₘ (V j)).trans (mul_le_mul_of_nonneg_left hPriceₘ hB)
    have hCap := hTransfer j (Nat.cast_nonneg j) (V j) (hSingle j)
    obtain ⟨w, hw, hW⟩ := cubic_lift_cap_price S c.hbar m (by positivity) hCap
    have hzRaw := (hRaw (V j)).trans (mul_le_mul_of_nonneg_left hPriceₙ hB)
    have hBase : 1+((j : ℝ)+11) ≤ 12*(1+(j : ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+((j : ℝ)+11)) hBase m
    have hNumber : ‖w‖ ≤ (12:ℝ)^m*B*(b j*‖y‖) := calc
      _ ≤ (1+((j : ℝ)+11))^m * ‖(P (V j)).1‖ := hW
      _ ≤ (12*(1+(j : ℝ)))^m * (B * (((1+(j : ℝ))^(m+3))⁻¹*‖y‖)) :=
        mul_le_mul hPow hzRaw (norm_nonneg _) (by positivity)
      _ = _ := by
        have ha : (1+(j : ℝ)) ≠ 0 := by positivity
        dsimp only [b]
        rw [mul_pow, pow_add]
        field_simp [ha]
    obtain ⟨z, hz, hZ⟩ := rareReturn_incident_joint_of_marginal_graphs S c.quantum m
      (movingCorePower_graph E m (P (V j))) hw
    refine ⟨z, hz, hZ.trans ?_⟩
    calc
      _ ≤ (2:ℝ)^m * (B*(b j*‖y‖) + (12:ℝ)^m*B*(b j*‖y‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add he hNumber) (by positivity)
      _ = _ := by dsimp only [D]; ring
  let Vsum (k : ℕ) : movingEnergyCore E := ∑ j ∈ Finset.range k, V j
  have hCommute (j : ℕ) : movingCorePower E n (V j) = orderedCount S j (movingCorePower E n v) :=
    graphUnique (movingCorePower_graph E n (V j))
      (cubic_input_energy_slice S c.hbar n j (movingCorePower_graph E n v))
  have hInput : Tendsto (fun k => movingCorePower E n (Vsum k)) atTop
      (𝓝 (movingCorePower E n v)) := by
    have h : Tendsto (fun k => ∑ j ∈ Finset.range k, orderedCount S j (movingCorePower E n v))
        atTop (𝓝 (movingCorePower E n v)) :=
      (wickVertexDyadic_numberSector_sum S (movingCorePower E n v)).tendsto_sum_nat
    exact h.congr (fun k => by simp only [Vsum, map_sum, hCommute])
  have hOutput : Tendsto (fun k => (P (Vsum k)).1) atTop (𝓝 (P v).1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hInput).const_mul B
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa only [mul_zero] using h)
    simpa only [map_sub, Submodule.coe_sub] using hRaw (Vsum k-v)
  apply rareReturn_incident_graph_of_finite_bounds J m hOutput (by positivity)
  intro k
  choose z hz hzN using hPiece
  have hGraph : Graph (J.power m) (∑ j ∈ Finset.range k, (P (V j)).1)
      (∑ j ∈ Finset.range k, z j) := by
    simpa only [one_smul] using graphSum (Finset.range k) (fun _ => (1:ℂ)) hz
  have hApply : ∑ j ∈ Finset.range k, (P (V j)).1 = (P (Vsum k)).1 := by
    simp only [Vsum, map_sum, Submodule.coe_sum]
  rw [hApply] at hGraph
  refine ⟨∑ j ∈ Finset.range k, z j, hGraph, ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range k, ‖z j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, D*b j*B*‖y‖ := Finset.sum_le_sum fun j _ => hzN j
    _ = D*(∑ j ∈ Finset.range k, b j)*B*‖y‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      exact hSummable.sum_le_tsum (Finset.range k) (fun j _ => hb j)

end QG.Scalar.Fields
