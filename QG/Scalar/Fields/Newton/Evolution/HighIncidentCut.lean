import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
import QG.Scalar.Scattering.Collision.Generators.FullDatedOrdinary
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadCompression
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! Spectral cutoffs on broad incident columns and on joint columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private energy_graph_of_energy_commute from QG.Scalar.Scattering.Collision.Generators.FullDatedOrdinary
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem high_cut_tail {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {L R ε A D : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hRL : R ≤ L)
    (hD : 0 ≤ D) (hA : A ≤ L^2*D) (m d k : ℕ)
    (hOrder : (k:ℝ)+m+2 ≤ ε*d)
    {v z : H.E} (hz : Graph (E.power ((m+d:ℕ):ℝ)) v z) (hzN : ‖z‖ ≤ A*R^(m+d)) :
    E.graphBound m (v - E.P (Iic (L^ε*R)) v) ((L^k)⁻¹*D) := by
  let B := L^ε*R
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hL₀ _) hR₀
  have hIndicator : ind (Iic B) + ind (Ioi B) = (1 : ℝ → ℂ) := by
    funext t
    by_cases ht : t ≤ B <;> simp [ind, ht, not_lt_of_ge, lt_of_not_ge]
  have hSplit : v - E.P (Iic B) v = E.P (Ioi B) v := by
    have hSum := graphAdd (indBB (measurableSet_Iic (a := B))).1
      (indBB (measurableSet_Ioi (a := B))).1
      (graphBounded E (indBB (measurableSet_Iic (a := B))) v)
      (graphBounded E (indBB (measurableSet_Ioi (a := B))) v)
    rw [hIndicator, boundedInd E measurableSet_Iic, boundedInd E measurableSet_Ioi] at hSum
    rw [sub_eq_iff_eq_add, add_comm]
    exact graphUnique (graphOne E v) hSum
  obtain ⟨y, hy, hyN⟩ := reached_wait_tail_power E hE hB.le (Nat.cast_nonneg d)
    (by simpa only [Nat.cast_add] using hz)
  refine ⟨y, hSplit.symm ▸ hy, hyN.trans ?_⟩
  have hInv : (1+B)^(-(d:ℝ)) ≤ (B^d)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hB _) (pow_le_pow_left₀ hB.le (by linarith) _)
  have hCoeff : (B^d)⁻¹ * ((L^2*D)*R^(m+d)) =
      L^(-(ε*d)) * (L^2*D) * R^m := by
    rw [show B = L^ε*R from rfl, mul_pow, pow_add,
      ← Real.rpow_mul_natCast hL₀.le, Real.rpow_neg hL₀.le]
    field_simp
  calc
    _ ≤ (B^d)⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
    _ ≤ (B^d)⁻¹ * ((L^2*D)*R^(m+d)) :=
      mul_le_mul_of_nonneg_left
        (hzN.trans (mul_le_mul_of_nonneg_right hA (pow_nonneg hR₀.le _)))
        (inv_nonneg.mpr (pow_nonneg hB.le _))
    _ = L^(-(ε*d)) * (L^2*D) * R^m := hCoeff
    _ ≤ L^(-(ε*d)) * (L^2*D) * L^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hRL m) (by positivity)
    _ = L^(-(ε*d)+2+m) * D := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L m,
        Real.rpow_add hL₀, Real.rpow_add hL₀]
      norm_num
      ring
    _ ≤ L^(-(k:ℝ)) * D :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hD
    _ = _ := by rw [Real.rpow_neg hL₀.le, Real.rpow_natCast]

variable {c : Constants}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy

private theorem high_cut_free_commute (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    Commute ((J).P (Iic a)) ((E).P B) := by
  rw [((S).fock c.hbar).totalEnergy B hB]
  exact shell_commute S (shellEnergy c.hbar 1) (ShellObservable.charge c.hbar)
    measurableSet_Iic (measurable_fst hB)

/-- The actual free cap and an independently chosen joint cap approximate
the incident column at every fixed free graph order. -/
theorem high_incident_cut {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → movingEnergyCore J,
      BroadInputs (base c) L R D (fun n => (w n).val) ∧
      (∀ᶠ n in atTop, (E).P (Iic (L n^ε*R n)) (w n).val = (w n).val) ∧
      ∀ k m : ℕ, ∀ᶠ n in atTop, (E).graphBound m (v n - (w n).val) ((L n^k)⁻¹*D n) := by
  classical
  let b (n : ℕ) := L n^ε*R n
  let P (n : ℕ) := (E).P (Iic (b n))
  let u (n : ℕ) := P n (v n)
  -- The last factor pays for lifting the joint projection error to free orders up to n.
  let δ (n : ℕ) := ((max 1 (L n))^n)⁻¹ * D n * ((1 + max 0 (b n))^n)⁻¹
  have hJ : (J).nonnegative := (S).joint_nonnegative c.quantum zero_le_one
  have hE : (E).nonnegative := ((S).energyScale c.quantum).nonnegative
  have hPick (n : ℕ) : ∃ j : ℕ, 0 < D n →
      ‖u n - (J).P (Iic (j:ℝ)) (u n)‖ ≤ δ n := by
    by_cases hn : 0 < D n
    · have hδ : 0 < δ n := by dsimp [δ]; positivity
      have hConv := tendsto_iff_norm_sub_tendsto_zero.mp (spectrum_Iic_tendsto J (u n))
      obtain ⟨j, hj⟩ := (hConv.eventually_lt_const hδ).exists
      exact ⟨j, fun _ => (norm_sub_rev _ _).trans_le hj.le⟩
    · exact ⟨0, fun h' => (hn h').elim⟩
  choose j hj using hPick
  let Q (n : ℕ) := (J).P (Iic (j n : ℝ))
  let w (n : ℕ) := broadCutCore hJ (j n) (u n)
  have hRead (n : ℕ) : (w n).val = Q n (u n) := rfl
  have hP (n : ℕ) : P n (u n) = u n :=
    outer_projection_of_subset E measurableSet_Iic measurableSet_Iic Subset.rfl (v n)
  have hPw (n : ℕ) : P n (w n).val = (w n).val := by
    rw [hRead]
    have hm : P n (Q n (u n)) = Q n (P n (u n)) :=
      DFunLike.congr_fun (high_cut_free_commute (c := c) (j n) (measurableSet_Iic (a := b n))).symm.eq _
    rw [hm, hP]
  refine ⟨w, ⟨?_, ?_⟩, Eventually.of_forall hPw, ?_⟩
  · filter_upwards [h.1] with n hn
    refine ⟨hn.1, hn.2.1, ?_⟩
    exact ((fromSpectral J).toEvents.contract measurableSet_Iic (u n)).trans
      (((fromSpectral E).toEvents.contract measurableSet_Iic (v n)).trans hn.2.2)
  · intro m
    filter_upwards [h.2 m] with n hn
    obtain ⟨y, hy, hyN⟩ := hn
    have hStep : Graph ((E).power m) (u n) (P n y) :=
      projectionGraph measurableSet_Iic (powerMeas m) hy
    have hGraph : Graph ((E).power m) (w n).val (Q n (P n y)) :=
      energy_graph_of_energy_commute (x := base c) (Q n)
        (fun _ => high_cut_free_commute (j n)) (powerMeas m) hStep
    exact ⟨_, hGraph, ((fromSpectral J).toEvents.contract measurableSet_Iic _).trans
      (((fromSpectral E).toEvents.contract measurableSet_Iic y).trans hyN)⟩
  · intro k m
    obtain ⟨d, hd⟩ := exists_nat_ge (((k:ℝ)+1+m+2)/ε)
    have hd' : ((k+1:ℕ):ℝ)+m+2 ≤ ε*d := by
      rw [Nat.cast_add, Nat.cast_one]
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hd
    filter_upwards [hL.eventually_ge_atTop 2, h.1, h.2 (m+d),
      eventually_ge_atTop (max m (k+1))] with n hLn hn hMoment hn'
    have hl : 1 ≤ L n := (by norm_num : (1:ℝ) ≤ 2).trans hLn
    have hl₀ := zero_lt_one.trans_le hl
    obtain ⟨hR, hRL, hD⟩ := hn
    have hD₀ := (norm_nonneg _).trans hD
    have hRad : R n ≤ L n := calc
      _ ≤ L n^(41/100:ℝ) := hRL
      _ ≤ L n^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = _ := Real.rpow_one _
    by_cases hDPos : 0 < D n
    · obtain ⟨z, hz, hzN⟩ := hMoment
      have hA : 2*D n ≤ L n^2*D n :=
        mul_le_mul_of_nonneg_right (hLn.trans (le_self_pow₀ hl (by decide))) hD₀
      obtain ⟨a, ha, haN⟩ := high_cut_tail E hE hl hR hRad hD₀ hA m d (k+1) hd' hz hzN
      have hDiff : (E).P (Iic (max 0 (b n))) (u n - (w n).val) = u n - (w n).val := by
        have hg : P n (u n - (w n).val) = u n - (w n).val := by rw [map_sub, hP, hPw]
        rw [← hg]
        exact outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
          (Iic_subset_Iic.mpr (le_max_right 0 _)) _
      obtain ⟨e, he, heN⟩ := reached_wait_capped_power E hE (le_max_left 0 (b n))
        (Nat.cast_nonneg m) hDiff
      have hCut : ‖e‖ ≤ (L n^(k+1))⁻¹*D n := by
        let M := 1 + max 0 (b n)
        have hM : 1 ≤ M := le_add_of_nonneg_right (le_max_left 0 (b n))
        have hClose := hj n hDPos
        rw [← hRead] at hClose
        rw [Real.rpow_natCast] at heN
        calc
          _ ≤ M^m * δ n := heN.trans (mul_le_mul_of_nonneg_left hClose
            (pow_nonneg (zero_le_one.trans hM) _))
          _ ≤ M^n * δ n := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hM ((le_max_left _ _).trans hn')) (by dsimp [δ]; positivity)
          _ = (L n^n)⁻¹*D n := by
            change M^n * (((max 1 (L n))^n)⁻¹ * D n * (M^n)⁻¹) = _
            rw [max_eq_right hl, mul_comm (M^n), mul_assoc, inv_mul_cancel₀
              (pow_ne_zero _ (zero_lt_one.trans_le hM).ne'), mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hl₀ _)
            (pow_le_pow_right₀ hl ((le_max_right _ _).trans hn'))) hD₀
      have hSum : (v n - u n) + (u n - (w n).val) = v n - (w n).val := by abel
      have hGraph := graphMem.mpr (((E).power m).graph.add_mem (graphMem.mp ha) (graphMem.mp he))
      change Graph ((E).power m) ((v n - u n) + (u n - (w n).val)) (a+e) at hGraph
      refine ⟨a+e, hSum ▸ hGraph, (norm_add_le _ _).trans ((add_le_add haN hCut).trans ?_)⟩
      rw [← two_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm 2]
      calc
        _ = ((L n^k)⁻¹*D n)*(2*(L n)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (by rw [← div_eq_mul_inv]; exact (div_le_one hl₀).mpr hLn)
    · have hZero : D n = 0 := le_antisymm (le_of_not_gt hDPos) hD₀
      have hv : v n = 0 := norm_eq_zero.mp (le_antisymm (hD.trans_eq hZero) (norm_nonneg _))
      have hw : (w n).val = 0 := by simp [hRead, u, hv]
      rw [hv, hw, sub_zero, hZero, mul_zero]
      exact ⟨0, graphMem.mpr ((E).power m).graph.zero_mem, by simp⟩

/-- Cutting a joint column at the prescribed power preserves the joint
column estimates and gives every inverse-power graph approximation. -/
theorem high_joint_cut {L : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : QG.Scalar.Dynamics.Einstein.JointColumn J L v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → movingEnergyCore J,
      QG.Scalar.Dynamics.Einstein.JointColumn J L (fun n => (w n).val) ∧
      (∀ᶠ n in atTop, (J).P (Iic (L n^ε)) (w n).val = (w n).val) ∧
      ∀ k m : ℕ, ∀ᶠ n in atTop, (J).graphBound m (v n - (w n).val) ((L n^k)⁻¹) := by
  let b (n : ℕ) := L n^ε
  let P (n : ℕ) := (J).P (Iic (b n))
  have hJ : (J).nonnegative := (S).joint_nonnegative c.quantum zero_le_one
  let w (n : ℕ) : movingEnergyCore J := ⟨P n (v n), (Submodule.mem_iInf _).mpr fun m => by
    have hCap : (J).P (Iic (max 0 (b n))) (P n (v n)) = P n (v n) :=
      outer_projection_of_subset J measurableSet_Iic measurableSet_Iic
        (Iic_subset_Iic.mpr (le_max_right 0 _)) _
    exact (reached_wait_capped_power J hJ (le_max_left 0 (b n)) (Nat.cast_nonneg m)
      hCap).choose_spec.1.1⟩
  refine ⟨w, ?_, Eventually.of_forall (fun n => ?_), ?_⟩
  · intro m p hp
    obtain ⟨C, hC, hGraph⟩ := h m p hp
    refine ⟨C, hC, ?_⟩
    filter_upwards [hGraph] with n hn
    obtain ⟨y, hy, hyN⟩ := hn
    exact ⟨P n y, projectionGraph measurableSet_Iic (powerMeas m) hy,
      ((fromSpectral J).toEvents.contract measurableSet_Iic y).trans hyN⟩
  · exact outer_projection_of_subset J measurableSet_Iic measurableSet_Iic Subset.rfl _
  · intro k m
    obtain ⟨d, hd⟩ := exists_nat_ge (((k:ℝ)+m+2)/ε)
    have hd' : (k:ℝ)+m+2 ≤ ε*d := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hd
    obtain ⟨C, hC, hGraph⟩ := h (m+d) 1 zero_lt_one
    filter_upwards [hL.eventually_ge_atTop (max 1 C), hGraph] with n hLn hn
    have hl : 1 ≤ L n := (le_max_left _ _).trans hLn
    have hCn : C ≤ L n := (le_max_right _ _).trans hLn
    obtain ⟨z, hz, hzN⟩ := hn
    have hA : C * L n ≤ L n^2 * 1 := by
      rw [mul_one, pow_two]
      exact mul_le_mul_of_nonneg_right hCn (zero_le_one.trans hl)
    have hY : ‖z‖ ≤ (C*L n)*(1:ℝ)^(m+d) := by simpa only [Real.rpow_one, one_pow, mul_one] using hzN
    simpa only [mul_one] using
      high_cut_tail J hJ hl le_rfl hl zero_le_one hA m d k hd' hz hY

end QG.Scalar.Fields
