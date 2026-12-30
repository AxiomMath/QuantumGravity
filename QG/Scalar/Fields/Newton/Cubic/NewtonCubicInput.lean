import Mathlib.Analysis.PSeries
import QG.Boson.JointFlight
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJoint
import QG.Scalar.Integration.Propagation.RegisteredTripleDilation
import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Spectral.Weights

/-! The third number graph of the dilated Newton profile column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private energy_bounded_wave joint_power_wave from QG.Boson.JointFlight
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private number_cut_of_joint_cut from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJoint
open private profile_insertion_count profile_polynomial_count from QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem cubic_input_energy_slice (S : Sectors H) (h p : ℝ) (n : ℕ)
    {v z : H.E} (hz : Graph ((S.fock h).energy.power p) v z) :
    Graph ((S.fock h).energy.power p) (orderedCount S n v) (orderedCount S n z) := by
  have hW := (S.energy_graph (hbar := h) (powerMeas p) v z).mp hz
  apply (S.energy_graph (hbar := h) (powerMeas p) _ _).mpr
  intro j
  by_cases hj : j = n
  · subst j
    filter_upwards [orderedCount_wave_same S n v, orderedCount_wave_same S n z, hW n]
      with k hv hz hw
    rw [hv, hz, hw]
  · filter_upwards [orderedCount_wave_other S hj v, orderedCount_wave_other S hj z]
      with k hv hz
    rw [hv, hz, Pi.zero_apply, smul_zero]

private theorem cubic_input_slice_price (S : Sectors H) (c : Constants) (n : ℕ) {v y z : H.E}
    (hy : Graph ((S.jointEnergy c.hbar 1).power 50) v y)
    (hz : Graph ((S.fock c.hbar).energy.power 44) (orderedCount S n v) z) :
    ‖z‖ ≤ ((1+(n : ℝ))^6)⁻¹ * ‖y‖ := by
  let h := c.hbar
  let E := (S.fock h).energy
  let a := 1+(n : ℝ)
  have ha : 0 < a := by positivity
  -- The exact count turns the joint multiplier into a function of free energy.
  let ψ (e : ℝ) : ℂ := (((1+max e 0)^44/(1+max e 0+(n : ℝ))^50 : ℝ) : ℂ)
  have hBound (e : ℝ) : ‖ψ e‖ ≤ (a^6)⁻¹ := by
    let x := 1+max e 0
    have hx : 1 ≤ x := le_add_of_nonneg_right (le_max_right _ _)
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hPos : 0 < x+(n : ℝ) := by linarith
    have hPair : x^44*a^6 ≤ (x+(n : ℝ))^50 := calc
      _ ≤ (x+(n : ℝ))^44*(x+(n : ℝ))^6 :=
        mul_le_mul (pow_le_pow_left₀ hx₀ (le_add_of_nonneg_right hN) 44)
          (pow_le_pow_left₀ ha.le (show a ≤ x+(n : ℝ) by dsimp only [a]; linarith) 6) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]
    change ‖((x^44 / (x+(n : ℝ))^50 : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (x+(n : ℝ))^50/(a^6)/(x+(n : ℝ))^50 :=
        div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos ha 6)).mpr hPair) (by positivity)
      _ = _ := by field_simp
  have hψ : IsBoundedBorel ψ := ⟨by dsimp only [ψ]; fun_prop, _, hBound⟩
  have hWave := (joint_power_wave S h 1 50 v y).mp hy
  have hZ := (S.energy_graph (hbar := h) (powerMeas 44) _ _).mp hz
  have hEq : z = E.bounded ψ (orderedCount S n y) := by
    apply S.ext
    intro j
    have hMult := energy_bounded_wave S (h := h) hψ j (orderedCount S n y)
    by_cases hj : j = n
    · subst j
      filter_upwards [hWave n, hZ n, hMult, orderedCount_wave_same S n v,
        orderedCount_wave_same S n y] with k hy hz hm hv hny
      have hNonneg : 0 ≤ (freeTotal h k).1 := by
        rw [freeTotal_time]
        exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
      have hDen : (1+(freeTotal h k).1+(n : ℝ)) ≠ 0 := by positivity
      have hScalar : ψ (freeTotal h k).1 * powerSymbol 50 ((shellEnergy h 1).value n k) =
          powerSymbol 44 (freeTotal h k).1 := by
        rw [shellEnergy_value, mul_one]
        simp only [ψ, max_eq_left hNonneg, powerSymbol, Real.rpow_ofNat, ← Complex.ofReal_mul,
          ← add_assoc]
        exact congrArg Complex.ofReal (div_mul_cancel₀ _ (pow_ne_zero 50 hDen))
      rw [hm, hz, hv, hny, hy, smul_smul, hScalar]
    · filter_upwards [hZ j, hMult, orderedCount_wave_other S hj v, orderedCount_wave_other S hj y]
        with k hz hm hv hy
      rw [hm, hz, hv, hy, Pi.zero_apply, smul_zero, smul_zero]
  have hContract : ‖orderedCount S n y‖ ≤ ‖y‖ :=
    (fromSpectral (S.fock h).number).toEvents.contract (measurableSet_singleton _) y
  rw [hEq]
  exact ((E.bounded ψ).le_of_opNorm_le (boundedNorm E hψ (by positivity) hBound) _).trans
    (mul_le_mul_of_nonneg_left hContract (by positivity))

private theorem cubic_input_cap_price (S : Sectors H) (h : ℝ) {a : ℝ} (ha : 0 ≤ a) {v : H.E}
    (hv : (S.fock h).number.P (Iic a) v = v) :
    (S.fock h).number.graphBound 3 v ((1+a)^3 * ‖v‖) := by
  let N := (S.fock h).number
  let f (e : ℝ) : ℂ := ((((1+min (max e 0) a)^3) : ℝ) : ℂ)
  have hF (e : ℝ) : ‖f e‖ ≤ (1+a)^3 := by
    have hValue : 0 ≤ min (max e 0) a := le_min (le_max_right _ _) ha
    dsimp only [f]
    have hBase : 0 ≤ 1+min (max e 0) a := add_nonneg zero_le_one hValue
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hBase 3)]
    exact pow_le_pow_left₀ hBase (add_le_add_right (min_le_right _ _) 1) 3
  have hf : IsBoundedBorel f := ⟨by dsimp only [f]; fun_prop, _, hF⟩
  let w := N.bounded f v
  refine ⟨w, (S.number_graph (hbar := h) (powerMeas 3) v w).mpr ?_,
    (N.bounded f).le_of_opNorm_le (boundedNorm N hf (by positivity) hF) v⟩
  intro n
  have hCut := (S.fock h).count (Iic a) measurableSet_Iic n v
  rw [hv] at hCut
  filter_upwards [ShellObservable.number.spectral_bounded S hf n v, hCut] with k hW hC
  change S.wave n w k = f n • S.wave n v k at hW
  change S.wave n v k = (if (n : ℝ) ∈ Iic a then S.wave n v k else 0) at hC
  rw [hW]
  by_cases hn : (n : ℝ) ≤ a
  · simp only [f, max_eq_left (Nat.cast_nonneg n), min_eq_left hn, powerSymbol, Real.rpow_ofNat]
  · have hZero : S.wave n v k = 0 := hC.trans (ite_eq_right hn)
    rw [hZero, smul_zero, smul_zero]

/-- On the finite joint input band, a free graph loss of 44 and a number
transfer of eleven give an order-three number bound after dilation. The
constant is independent of the band, the polynomial and the dilation. -/
theorem newton_cubic_input :
    ∃ C ≥ (0 : ℝ), ∀ (c : Constants),
      let E := (completedSectors.fock c.hbar).energy
      let J := completedSectors.jointEnergy c.hbar 1
      let N := (completedSectors.fock c.hbar).number
      ∀ (P : Module.End ℂ (movingEnergyCore E)) {B : ℝ}, 0 ≤ B →
        movingCoreBound P 0 44 B →
        (∀ a ≥ (0 : ℝ), ∀ u : movingEnergyCore E, N.P (Iic a) u.1 = u.1 →
          N.P (Iic (a+11)) (P u).1 = (P u).1) →
        ∀ (v : movingEnergyCore E) {d : ℝ} {y : completedHilbert.E},
          J.P (Iic d) v.1 = v.1 → Graph (J.power 50) v.1 y → ∀ {L : ℝ}, 0 < L →
          N.graphBound 3 (completedSectors.scaling L (P v).1) (C*B*‖y‖) := by
  let b (n : ℕ) : ℝ := ((1+(n : ℝ))^3)⁻¹
  have hb (n : ℕ) : 0 ≤ b n := by dsimp only [b]; positivity
  have hSummable : Summable b := by
    have h := (Real.summable_one_div_nat_add_rpow 1 3).mpr (by norm_num)
    have hAbs (n : ℕ) : |(n : ℝ)+1| = (n : ℝ)+1 := abs_of_nonneg (by positivity)
    simpa only [b, hAbs, Real.rpow_ofNat, one_div, add_comm (1 : ℝ)] using h
  have hNonneg : 0 ≤ ∑' n, b n := tsum_nonneg hb
  refine ⟨12^3 * ∑' n, b n, by positivity, ?_⟩
  intro c E J N P B hB hP hTransfer v d y hv hy L hL
  let S := completedSectors
  let K := ⌈d⌉₊
  let s := Finset.range (K+1)
  have hCount := number_cut_of_joint_cut S c.quantum.le hv
  have hLow : v.1 ∈ orderedLow S K := by
    intro n hn
    have hOutside : d < (n : ℝ) := (Nat.le_ceil d).trans_lt (Nat.cast_lt.mpr hn)
    have hMeas := measurableSet_singleton (n : ℝ)
    have hDis : ({(n : ℝ)} : Set ℝ) ∩ Iic d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro e ⟨he, hd⟩
      rw [Set.mem_singleton_iff.mp he] at hd
      exact hOutside.not_ge hd
    change N.P {(n : ℝ)} v.1 = 0
    calc
      _ = N.P {(n : ℝ)} (N.P (Iic d) v.1) := congrArg _ hCount.symm
      _ = _ := by
        rw [← mul_apply_eq_comp, ← N.inter _ _ hMeas measurableSet_Iic, hDis]
        exact (lawZero N MeasurableSet.empty v.1).mp measure_empty
  let V (n : ℕ) : movingEnergyCore E := ⟨orderedCount S n v.1,
    (Submodule.mem_iInf _).mpr fun m =>
      (cubic_input_energy_slice S c.hbar m n (movingCorePower_graph E m v)).1⟩
  have hSum : ∑ n ∈ s, V n = v := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using orderedLow_sum S hLow
  have hSingle (n : ℕ) : N.P (Iic (n : ℝ)) (V n).1 = (V n).1 := by
    change N.P (Iic (n : ℝ)) (N.P {(n : ℝ)} v.1) = N.P {(n : ℝ)} v.1
    have hSet : Iic (n : ℝ) ∩ {(n : ℝ)} = {(n : ℝ)} :=
      inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
    rw [← mul_apply_eq_comp, ← N.inter _ _ measurableSet_Iic (measurableSet_singleton _), hSet]
  have hRaw (n : ℕ) : ‖(P (V n)).1‖ ≤ B * (((1+(n : ℝ))^6)⁻¹ * ‖y‖) := by
    have hGraphZero : Graph (E.power 0) (P (V n)).1 (movingCorePower E 0 (P (V n))) := by
      simpa only [Nat.cast_zero] using movingCorePower_graph E 0 (P (V n))
    have hZero := ((powerZero E _ _).mp hGraphZero).symm
    rw [← hZero]
    apply (hP (V n)).trans
    exact mul_le_mul_of_nonneg_left
      (cubic_input_slice_price S c n hy (movingCorePower_graph E 44 (V n))) hB
  -- The six spare input powers pay the three output powers and leave a summable weight.
  have hPiece (n : ℕ) : N.graphBound 3 (P (V n)).1 (12^3 * b n * B * ‖y‖) := by
    have hCap := hTransfer n (Nat.cast_nonneg n) (V n) (hSingle n)
    obtain ⟨z, hz, hzN⟩ := cubic_input_cap_price S c.hbar (by positivity) hCap
    refine ⟨z, hz, hzN.trans ?_⟩
    have hBase : 1+((n : ℝ)+11) ≤ 12*(1+(n : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+((n : ℝ)+11)) hBase 3
    calc
      _ ≤ (12*(1+(n : ℝ)))^3 * (B * (((1+(n : ℝ))^6)⁻¹ * ‖y‖)) :=
        mul_le_mul hPow (hRaw n) (norm_nonneg _) (by positivity)
      _ = _ := by
        have ha : (1+(n : ℝ)) ≠ 0 := by positivity
        dsimp only [b]
        field_simp [ha]
  choose z hz hzN using hPiece
  have hGraph : Graph (N.power 3) (∑ n ∈ s, (P (V n)).1) (∑ n ∈ s, z n) := by
    simpa only [one_smul] using graphSum s (fun _ => (1 : ℂ)) hz
  have hApply : ∑ n ∈ s, (P (V n)).1 = (P v).1 := by
    rw [← hSum, map_sum, Submodule.coe_sum]
  rw [hApply] at hGraph
  refine ⟨S.scaling L (∑ n ∈ s, z n), QG.Scalar.Integration.RegisteredQuiet.triple_scaled_number c S hL 3 hGraph, ?_⟩
  rw [(S.scaling L).norm_map]
  calc
    _ ≤ ∑ n ∈ s, ‖z n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, 12^3 * b n * B * ‖y‖ := Finset.sum_le_sum fun n _ => hzN n
    _ = 12^3 * (∑ n ∈ s, b n) * B * ‖y‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      exact hSummable.sum_le_tsum s (fun n _ => hb n)

/-- The degree-eleven profile polynomial transfers each sharp cap to the original cap plus
eleven. -/
theorem newton_profile_polynomial_count_eleven {S : Sectors H} {c : Constants}
    {L R t : ℝ} {f : Amp} (T : NewtonProfileInsertion S c L R t f)
    (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (ψ : ℝ → ℝ) (x ε : ℝ) :
    let E := (S.fock c.hbar).energy
    let N := (S.fock c.hbar).number
    let P := newtonProfilePolynomial ψ x 11
      ((ε : ℂ) • T.linear + (ε : ℂ)^2 • T.additive)
    ∀ a : ℝ, ∀ v : movingEnergyCore E, N.P (Iic a) v.1 = v.1 →
      N.P (Iic (a+11)) (P v).1 = (P v).1 := by
  intro E N P a v hv
  simpa only [Nat.cast_ofNat] using
    profile_polynomial_count N ψ x 11 _ (profile_insertion_count T hf hfW ε) a v hv

end QG.Scalar.Fields
