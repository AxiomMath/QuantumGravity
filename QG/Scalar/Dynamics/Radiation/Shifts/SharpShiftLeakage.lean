import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakageSchur
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftedTail

/-! Dyadic leakage gives a maximal shifted graph estimate for the actual word. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 800000

open private leakageKernel leakage_schur from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakageSchur
open private shifted_projection_squares from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesis

variable {H : Hilbert}

private def leakageRadius (j : ℕ) : ℝ := 2^j

private theorem leakageRadius_ge_one (j : ℕ) : 1 ≤ leakageRadius j :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem leakageRadius_pos (j : ℕ) : 0 < leakageRadius j :=
  zero_lt_one.trans_le (leakageRadius_ge_one j)

private theorem leakageRadius_mono : Monotone leakageRadius :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h

private theorem leakageRadius_rpow (j : ℕ) (p : ℝ) :
    (leakageRadius j)^p = ((2:ℝ)^p)^j := by
  rw [leakageRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

private def leakageBand (a : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  disjointed (fun i => Iic (a i)) j

private theorem leakageBand_meas (a : ℕ → ℝ) (j : ℕ) : MeasurableSet (leakageBand a j) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Iic) j

private theorem leakageBand_subset (a : ℕ → ℝ) (j : ℕ) : leakageBand a j ⊆ Iic (a j) :=
  disjointed_le _ _

private theorem leakageBand_succ {a : ℕ → ℝ} (ha : Monotone a) (j : ℕ) :
    leakageBand a (j+1) = Ioc (a j) (a (j+1)) := by
  have hMono : Monotone (fun i => Iic (a i)) := fun _ _ h => Iic_subset_Iic.mpr (ha h)
  have hNotMax : ¬ IsMax j := fun h => Nat.not_succ_le_self j (h (Nat.le_succ j))
  change disjointed (fun i => Iic (a i)) (Order.succ j) = _
  rw [hMono.disjointed_succ hNotMax]
  ext e
  simp

private theorem leakageBand_hasSum (E : Spectrum H) (a : ℕ → ℝ)
    (ha : ∀ e, ∃ j, e ≤ a j) (v : H.E) :
    HasSum (fun j => E.P (leakageBand a j) v) v := by
  have hU : (⋃ j, leakageBand a j) = univ := by
    unfold leakageBand
    rw [iUnion_disjointed, eq_univ_iff_forall]
    exact fun e => mem_iUnion.mpr (ha e)
  simpa only [hU, E.unit, one_apply_eq_self] using
    E.add (leakageBand a) (leakageBand_meas a) (fun _ _ h => disjoint_disjointed _ h) v

private theorem leakageBand_overlap (a : ℕ → ℝ) (J : Finset ℕ) (e : ℝ) :
    ∑ j ∈ J, ‖ind (leakageBand a j) e‖^2 ≤ 1 := by
  by_cases hex : ∃ j ∈ J, e ∈ leakageBand a j
  · obtain ⟨j, hj, he⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [ind, he]
    · intro i _ hij
      have hne : e ∉ leakageBand a i :=
        fun hi => Set.disjoint_left.mp (disjoint_disjointed (fun k => Iic (a k)) hij) hi he
      simp [ind, hne]
  · have hNone (i : ℕ) (hi : i ∈ J) : e ∉ leakageBand a i := fun he => hex ⟨i, hi, he⟩
    rw [Finset.sum_eq_zero (fun i hi => by simp [ind, hNone i hi])]
    norm_num

private theorem leakage_project (E : Spectrum H) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (v : H.E) :
    E.P B (E.P A v) = E.P A v := by
  change (E.P B * E.P A) v = _
  rw [← E.inter _ _ hB hA, inter_eq_right.mpr hAB]

private theorem leakage_support (E : Spectrum H) {A : Set ℝ}
    (hA : MeasurableSet A) (v : H.E) : ∀ᵐ e ∂E.law (E.P A v), e ∈ A := by
  change A ∈ ae (E.law (E.P A v))
  rw [mem_ae_iff, lawZero E hA.compl]
  change (E.P Aᶜ * E.P A) v = 0
  rw [← E.inter _ _ hA.compl hA, compl_inter_self]
  exact (lawZero E MeasurableSet.empty v).mp measure_empty

private theorem leakage_contract (E : Spectrum H) {A : Set ℝ}
    (hA : MeasurableSet A) (v : H.E) : ‖E.P A v‖ ≤ ‖v‖ := by
  rw [← boundedInd E hA, ← one_mul ‖v‖]
  exact (E.bounded (ind A)).le_of_opNorm_le (boundedNorm E (indBB hA) zero_le_one
    (fun e => by by_cases he : e ∈ A <;> simp [ind, he])) v

private def leakageInputCap (s : ℝ) (j : ℕ) : ℝ := leakageRadius j - 1 - s

private def leakageOutputCap (D : ℝ) (k : ℕ) : ℝ := D * (leakageRadius k)^(5/3:ℝ)

private theorem leakageOutput_mono {D : ℝ} (hD : 0 ≤ D) : Monotone (leakageOutputCap D) :=
  fun j k h => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (leakageRadius_pos j).le (leakageRadius_mono h) (by norm_num)) hD

private theorem leakage_input_norm (E : Spectrum H) (hE : E.nonnegative)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {v z : H.E}
    (hz : Graph (E.mult fun e => powerSymbol p (s+e)) v z) (j : ℕ) :
    let I := leakageBand (leakageInputCap s) j
    (leakageRadius j)^p * ‖E.P I v‖ ≤ (2:ℝ)^p * ‖E.P I z‖ := by
  intro I
  have hI : MeasurableSet I := leakageBand_meas _ _
  have hfm : Measurable (fun e : ℝ => powerSymbol p (s+e)) := (powerMeas p).comp (by fun_prop)
  have hDom : ∀ᵐ e ∂E.law (E.P I v), leakageRadius j ≤ 2 * (1+(s+e)) := by
    filter_upwards [leakage_support E hI v, positiveAE hE (E.P I v)] with e he hpos
    cases j with
    | zero =>
      change (1:ℝ) ≤ _
      linarith
    | succ j =>
      change e ∈ leakageBand (leakageInputCap s) (j+1) at he
      rw [leakageBand_succ (show Monotone (leakageInputCap s) from
          fun _ _ h => sub_le_sub_right (sub_le_sub_right (leakageRadius_mono h) 1) s)] at he
      have hlow : leakageRadius j - 1 - s < e := he.1
      rw [leakageRadius, pow_succ, ← leakageRadius]
      linarith
  have hR := leakageRadius_pos j
  let A := (leakageRadius j)^(-p) * (2:ℝ)^p
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨u, hu, huN⟩ := graphOfDomination bbOne.1 hfm (projectionGraph hI hfm hz) hA (by
    filter_upwards [hDom, positiveAE hE (E.P I v)] with e he hpos
    have hBase : 0 ≤ 1+(s+e) := by positivity
    simp only [Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hBase p), A, mul_assoc]
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hBase]
    calc
      1 = (leakageRadius j)^(-p) * (leakageRadius j)^p := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le he hp) (Real.rpow_nonneg hR.le _))
  rw [graphUnique hu (graphOne E _)] at huN
  refine (mul_le_mul_of_nonneg_left huN (Real.rpow_nonneg hR.le _)).trans_eq ?_
  unfold A
  have hCancel : (leakageRadius j)^p * (leakageRadius j)^(-p) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, ← mul_assoc, hCancel, one_mul]

private theorem leakage_output_graph (E : Spectrum H) (hE : E.nonnegative)
    {D m : ℝ} (hD : 1 ≤ D) (hm : 0 ≤ m) (v : H.E) (k : ℕ) :
    let O := leakageBand (leakageOutputCap D) k
    E.graphBound m (E.P O v)
      ((2:ℝ)^m * D^m * (leakageRadius k)^(5*m/3) * ‖E.P O v‖) := by
  intro O
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hGeom : 1 ≤ (leakageRadius k)^(5/3:ℝ) :=
    Real.one_le_rpow (leakageRadius_ge_one k) (by norm_num)
  have hCap : 1 ≤ leakageOutputCap D k := one_le_mul_of_one_le_of_one_le hD hGeom
  have hCap₀ : 0 ≤ leakageOutputCap D k := zero_le_one.trans hCap
  have hw : 0 ≤ (2:ℝ)^m * D^m * (leakageRadius k)^(5*m/3) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hD₀ _))
      (Real.rpow_nonneg (leakageRadius_pos k).le _)
  refine graphOfDomination (powerMeas m) bbOne.1 (graphOne E _) hw ?_
  filter_upwards [leakage_support E (leakageBand_meas (leakageOutputCap D) k) v,
    positiveAE hE (E.P O v)] with e he hpos
  have he' : e ≤ leakageOutputCap D k := leakageBand_subset _ _ he
  have hBase : 0 ≤ 1+e := by positivity
  simp only [powerSymbol, Complex.norm_real, Pi.one_apply, norm_one, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg hBase m)]
  calc
    _ ≤ (2 * leakageOutputCap D k)^m := Real.rpow_le_rpow hBase (by linarith) hm
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hCap₀, leakageOutputCap,
        Real.mul_rpow hD₀ (Real.rpow_nonneg (leakageRadius_pos k).le _),
        ← Real.rpow_mul (leakageRadius_pos k).le, ← mul_assoc]
      congr 2
      ring

private theorem leakage_block (E : Spectrum H) (hE : E.nonnegative)
    {s C D p N : ℝ} (hs : 0 ≤ s) (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 0 < p) (hN : p < N)
    (V : Unitary H H)
    (hLeak : ∀ {A T : ℝ}, 1+s ≤ A → 1 ≤ T → ∀ v, E.P (Iic A) v = v →
      ‖E.P (Ioi (D * (A*T)^(5/3:ℝ))) (V v)‖ ≤ C * T^(-N) * ‖v‖)
    (v : H.E) (k j : ℕ) :
    let u := E.P (leakageBand (leakageInputCap s) j) v
    let O := leakageBand (leakageOutputCap D) k
    let r := (2:ℝ)^(-min p (N-p))
    (leakageRadius k)^p * ‖E.P O (V u)‖ ≤
      (2:ℝ)^N * C * (leakageKernel r k j * ((leakageRadius j)^p * ‖u‖)) := by
  intro u O r
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hN₀ : 0 ≤ N := (hp.trans hN).le
  have hTwoN : 1 ≤ (2:ℝ)^N := Real.one_le_rpow (by norm_num) hN₀
  have hNPos : 0 ≤ (2:ℝ)^N := zero_le_one.trans hTwoN
  have hR (i : ℕ) : 0 ≤ (leakageRadius i)^p := Real.rpow_nonneg (leakageRadius_pos i).le _
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hO : MeasurableSet O := leakageBand_meas _ _
  by_cases hjk : k ≤ j
  · let n := j-k
    have hj : k+n = j := Nat.add_sub_of_le hjk
    have hRatio : (leakageRadius k)^p =
        (leakageRadius j)^p * ((2:ℝ)^(-p))^n := by
      rw [leakageRadius_rpow, leakageRadius_rpow, ← hj, pow_add, mul_assoc, ← mul_pow,
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_pow, mul_one]
    have hDecay : ((2:ℝ)^(-p))^n ≤ leakageKernel r k j := by
      simp only [leakageKernel, Nat.sub_eq_zero_of_le hjk, zero_max]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (min_le_left _ _))) _
    have hProj : ‖E.P O (V u)‖ ≤ ‖u‖ := (leakage_contract E hO _).trans_eq (V.norm_map _)
    calc
      _ ≤ (leakageRadius k)^p * ‖u‖ := mul_le_mul_of_nonneg_left hProj (hR _)
      _ ≤ _ := by
        rw [hRatio, mul_assoc, mul_left_comm ((leakageRadius j)^p)]
        exact (mul_le_mul_of_nonneg_right hDecay (mul_nonneg (hR _) (norm_nonneg _))).trans
          (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hr₀ _) (mul_nonneg (hR _) (norm_nonneg _)))
            (one_le_mul_of_one_le_of_one_le hTwoN hC))
  · have hkj : j < k := Nat.lt_of_not_ge hjk
    by_cases hc : 1+s ≤ leakageRadius j
    · let n := k-j
      let T := leakageRadius (n-1)
      have hn : 0 < n := Nat.sub_pos_of_lt hkj
      have hk : j+n = k := Nat.add_sub_of_le hkj.le
      have hk' : j+(n-1)+1 = k := by omega
      have hT : 1 ≤ T := leakageRadius_ge_one _
      have hProd : leakageRadius j * T = leakageRadius (j+(n-1)) := by
        simp only [T, leakageRadius, pow_add]
      have hBelow : O ⊆ Ioi (D * (leakageRadius j*T)^(5/3:ℝ)) := by
        rw [hProd]
        change leakageBand (leakageOutputCap D) k ⊆ Ioi (leakageOutputCap D (j+(n-1)))
        rw [← hk', leakageBand_succ (leakageOutput_mono hD₀)]
        exact fun _ hx => hx.1
      have hIn : E.P (Iic (leakageRadius j)) u = u := by
        apply leakage_project E (leakageBand_meas _ _) measurableSet_Iic _ v
        exact (leakageBand_subset _ _).trans (Iic_subset_Iic.mpr (by
          change leakageRadius j - 1 - s ≤ leakageRadius j
          linarith))
      have hTail := hLeak hc hT u hIn
      have hProj : ‖E.P O (V u)‖ ≤ C * T^(-N) * ‖u‖ := by
        have hCom : E.P O (E.P (Ioi (D * (leakageRadius j*T)^(5/3:ℝ))) (V u)) = E.P O (V u) := by
          change (E.P O * E.P (Ioi _)) (V u) = _
          rw [← E.inter _ _ hO measurableSet_Ioi, inter_eq_left.mpr hBelow]
        rw [← hCom]
        exact (leakage_contract E hO _).trans hTail
      have hPrice : (leakageRadius k)^p * T^(-N) =
          (2:ℝ)^N * (leakageRadius j)^p * ((2:ℝ)^(p-N))^n := by
        have hScale : T^(-N) * ((2:ℝ)^(-N)) = ((2:ℝ)^(-N))^n := by
          rw [show n = (n-1)+1 by omega, pow_succ]
          congr 1
          exact leakageRadius_rpow _ _
        have hCancel : ((2:ℝ)^(-N)) * (2:ℝ)^N = 1 := by
          rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), neg_add_cancel, Real.rpow_zero]
        have hTprice : T^(-N) = ((2:ℝ)^(-N))^n * (2:ℝ)^N := by
          rw [← hScale, mul_assoc, hCancel, mul_one]
        rw [leakageRadius_rpow k, ← hk, pow_add, hTprice, leakageRadius_rpow j, sub_eq_add_neg,
          Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_pow]
        ring
      have hDecay : ((2:ℝ)^(p-N))^n ≤ leakageKernel r k j := by
        simp only [leakageKernel, Nat.sub_eq_zero_of_le hkj.le, max_zero]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            linarith [min_le_right p (N-p)])) _
      calc
        _ ≤ (leakageRadius k)^p * (C * T^(-N) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hProj (hR _)
        _ = (2:ℝ)^N * C * (((2:ℝ)^(p-N))^n * ((leakageRadius j)^p * ‖u‖)) := by
          calc
            _ = ((leakageRadius k)^p * T^(-N)) * (C * ‖u‖) := by ring
            _ = _ := by rw [hPrice]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hDecay (mul_nonneg (hR _) (norm_nonneg _))) (mul_nonneg hNPos hC₀)
    · have hEmpty : u = 0 := by
        have hIio : leakageBand (leakageInputCap s) j ⊆ Iio (0 : ℝ) :=
          (leakageBand_subset _ _).trans (fun e he => by
            change e ≤ leakageRadius j - 1 - s at he
            exact (he.trans_lt (by linarith only [lt_of_not_ge hc])))
        have hFix := leakage_project E (leakageBand_meas (leakageInputCap s) j)
          measurableSet_Iio hIio v
        rwa [hE, zero_apply, eq_comm] at hFix
      simp [hEmpty]

/-- Uniform leakage beyond the polynomial outgoing cap controls the entire
order-`m` graph at the shifted incident order `5*m/3`. -/
theorem shiftedWord_of_leakage {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {m N : ℝ} (hm : 0 < m) (hN : 5*m/3 < N) :
    ∃ K ≥ (1:ℝ), ∀ {s C D : ℝ}, 0 ≤ s → 1 ≤ C → 1 ≤ D → ∀ V : Unitary H H,
      (∀ {A T : ℝ}, 1+s ≤ A → 1 ≤ T → ∀ v, E.P (Iic A) v = v →
        ‖E.P (Ioi (D * (A*T)^(5/3:ℝ))) (V v)‖ ≤ C * T^(-N) * ‖v‖) →
      ShiftedWord E V s m (K*C*D^m) := by
  let p : ℝ := 5*m/3
  have hp : 0 < p := by dsimp [p]; positivity
  have hN' : p < N := hN
  let r := (2:ℝ)^(-min p (N-p))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (lt_min hp (sub_pos.mpr hN')))
  let M := 2 / (1-r)
  let K₀ := (2:ℝ)^m * (2:ℝ)^N * (2:ℝ)^p
  have hM : 1 ≤ M := (le_div_iff₀ (sub_pos.mpr hr')).mpr (by linarith)
  have hK₀ : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hm.le)
      (Real.one_le_rpow (by norm_num) (hp.trans hN').le))
    (Real.one_le_rpow (by norm_num) hp.le)
  refine ⟨K₀*M, one_le_mul_of_one_le_of_one_le hK₀ hM, ?_⟩
  intro s C D hs hC hD V hLeak v z hz
  let I := leakageBand (leakageInputCap s)
  let O := leakageBand (leakageOutputCap D)
  let a (j : ℕ) := ‖E.P (I j) z‖
  let w (k : ℕ) := (2:ℝ)^m * D^m * (leakageRadius k)^p
  let A := K₀*C*D^m
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (zero_le_one.trans hK₀) hC₀) (Real.rpow_nonneg hD₀ _)
  have hw (k : ℕ) : 0 ≤ w k := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hD₀ _))
    (Real.rpow_nonneg (leakageRadius_pos k).le _)
  have hB (J : Finset ℕ) : ∑ j ∈ J, (a j)^2 ≤ ‖z‖^2 := by
    simpa only [one_mul] using shifted_projection_squares E I (leakageBand_meas _) J
      (leakageBand_overlap _ J) z
  have hInSum : HasSum (fun j => E.P (I j) v) v := leakageBand_hasSum E _ (fun e => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (e+1+s) (by norm_num : (1:ℝ) < 2)
    exact ⟨j, by change e ≤ (2:ℝ)^j - 1 - s; linarith⟩) v
  have hOutSum : HasSum (fun k => E.P (O k) (V v)) (V v) := leakageBand_hasSum E _ (fun e => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt e (by norm_num : (1:ℝ) < 2)
    have hPow : leakageRadius k ≤ (leakageRadius k)^(5/3:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (leakageRadius_ge_one k) (by norm_num : (1:ℝ) ≤ 5/3)
    exact ⟨k, hk.le.trans (hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg (leakageRadius_pos k).le _) hD))⟩) (V v)
  let f (k j : ℕ) := E.P (O k) (V (E.P (I j) v))
  let b (k : ℕ) := E.P (O k) (V v)
  have hb (k : ℕ) : HasSum (f k) (b k) :=
    (hInSum.map V V.continuous).map (E.P (O k)) (E.P (O k)).continuous
  have hf (k j : ℕ) : w k * ‖f k j‖ ≤ A * (leakageKernel r k j * a j) := by
    have hBlock := leakage_block E hE hs hC hD hp hN' V hLeak v k j
    have hIn := leakage_input_norm E hE hs hp.le hz j
    have hOut₀ : 0 ≤ (2:ℝ)^m * D^m :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hD₀ _)
    have hBlock₀ : 0 ≤ (2:ℝ)^N * C :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC₀
    have hKernel₀ : 0 ≤ leakageKernel r k j := pow_nonneg hr _
    calc
      _ = ((2:ℝ)^m * D^m) * ((leakageRadius k)^p * ‖f k j‖) := by simp only [w, mul_assoc]
      _ ≤ ((2:ℝ)^m * D^m) * ((2:ℝ)^N * C *
          (leakageKernel r k j * ((leakageRadius j)^p * ‖E.P (I j) v‖))) :=
        mul_le_mul_of_nonneg_left hBlock hOut₀
      _ ≤ ((2:ℝ)^m * D^m) * ((2:ℝ)^N * C * (leakageKernel r k j * ((2:ℝ)^p * a j))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIn hKernel₀) hBlock₀) hOut₀
      _ = _ := by dsimp only [A, K₀]; ring
  let q (k : ℕ) := w k * ‖b k‖
  have hSq (J : Finset ℕ) : ∑ k ∈ J, (q k)^2 ≤ (A*M)^2 * ‖z‖^2 :=
    leakage_schur hr hr' a w hw hB f b hb hf J
  have hQ : Summable (fun k => (q k)^2) := summable_of_sum_le (fun k => sq_nonneg _) hSq
  obtain ⟨y, hy, hyN⟩ : ∃ y : ℕ → H.E, (∀ k, Graph (E.power m) (b k) (y k)) ∧
      ∀ k, ‖y k‖ ≤ q k := by
    choose y hy hyN using leakage_output_graph E hE hD hm.le (V v)
    exact ⟨y, hy, hyN⟩
  have hyShift (k : ℕ) : Graph ((impulseShiftedEnergy E 0).power m) (b k) (y k) := by
    apply (impulseShiftedEnergy_graph E 0 m _ _).mpr
    simp only [zero_add]
    exact hy k
  have hFixed (k : ℕ) : E.P (O k) (b k) = b k :=
    leakage_project E (leakageBand_meas _ _) (leakageBand_meas _ _) Subset.rfl _
  obtain ⟨_, _, hGraph, hNorm⟩ := response_shifted_energy_series hE (s := 0) le_rfl hm.le
    O (leakageBand_meas _) (N := 1) zero_le_one (leakageBand_overlap _) b y hFixed hyShift q hyN hQ
  refine ⟨∑' k, y k, ?_, ?_⟩
  · rw [hOutSum.tsum_eq] at hGraph
    have h := (impulseShiftedEnergy_graph E 0 m _ _).mp hGraph
    simp only [zero_add] at h
    exact h
  · rw [Real.sqrt_one, one_mul] at hNorm
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    refine hNorm.trans ((Real.sqrt_le_sqrt (hQ.tsum_le_of_sum_le hSq)).trans_eq ?_)
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg (mul_nonneg hA hM₀) (norm_nonneg _))]
    dsimp only [A]
    ring

end QG.Scalar.Dynamics.Radiation
