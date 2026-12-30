import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentCollisionCount
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSummedGraph
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! Exact signed count shifts and the first relative occupation defect. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering QG.Spectral
open Canonical.CellRegion Canonical.RadialDelay
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  distinguishedGraphInverseSymbol_apply from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph
open private incident_collision_count_sandwich from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentCollisionCount

/-- Opposite signed transfer bounds on the two orientations imply the
exact cut shift. -/
theorem trial_exact_cut_shift {H : Hilbert} {N : Spectrum H} {T : Op H} {d : ℝ}
    (hT : TrialTransferUp N T d) (hT' : TrialTransferUp N (star T) (-d)) (b : ℝ) :
    N.P (Iic (b+d)) * T = T * N.P (Iic b) := by
  have h := congrArg star (hT' (b+d))
  rw [add_neg_cancel_right] at h
  simp only [star_mul, star_star, (N.symm _ measurableSet_Iic).star_eq] at h
  exact h.symm.trans (hT b)

/-- The literal separated collision row has an exact signed cut shift
before pairing. The reversal gives the opposite signed shift. -/
theorem movingOrderedWait_separated_collision_count_shift {H : Hilbert} {c : Constants}
    {j : ℕ} (A : MixedCollisionRow j) (F : Fock H c.hbar) {V : Set Space3}
    (hV : MeasurableSet V) {r B : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) r)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (b : ℝ) :
    let T := A.separatedCountRow F hV hSoft hr hB
    F.number.P (Iic (b+((A.m : ℝ)-A.n))) * T = T * F.number.P (Iic b) := by
  apply trial_exact_cut_shift (rareReturn_incident_collision_separated_count_transfer hV F hSoft hr hB A)
  change TrialTransferUp F.number (A.separatedCountRow F hV hSoft hr hB).adjoint (-((A.m : ℝ)-A.n))
  rw [A.separatedCountRow_reverse F hV hSoft hr hB, neg_sub]
  exact rareReturn_incident_collision_separated_count_transfer hV F hSoft hr hB A.reverse

/-- Both exterior multipliers leave the exact signed shift of a literal
measured collision orientation unchanged. -/
theorem movingOrderedWait_tapered_collision_count_shift {c : Constants} {M : UpperMesh}
    (x : Realized c) (D : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)
    {j : ℕ} (A : MixedCollisionRow j) {V : Set Space3} (hV : MeasurableSet V)
    {r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) r)
    (hr : 1 ≤ r) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hχC : ∀ e, |χ e| ≤ C) (b : ℝ) :
    let T := movingOrderedWait_collisionSandwich x D F a start i χ
      (A.separatedCountRow x.F hV hSoft hr hB)
    x.F.number.P (Iic (b+((A.m : ℝ)-A.n))) * T = T * x.F.number.P (Iic b) := by
  intro T
  apply trial_exact_cut_shift
  · exact incident_collision_count_sandwich x D F a start i hχ hχC
      (rareReturn_incident_collision_separated_count_transfer hV x.F hSoft hr hB A)
  · rw [show T = _ from rfl, movingOrderedWait_collisionSandwich_star x D F a start i hχ hχC]
    change TrialTransferUp x.F.number (movingOrderedWait_collisionSandwich x D F a start i χ
      (A.separatedCountRow x.F hV hSoft hr hB).adjoint) _
    rw [A.separatedCountRow_reverse x.F hV hSoft hr hB,neg_sub]
    exact incident_collision_count_sandwich x D F a start i hχ hχC
      (rareReturn_incident_collision_separated_count_transfer hV x.F hSoft hr hB A.reverse)

variable {H : Hilbert}

private theorem count_interval_eq_sub (S : Sectors H) (h : ℝ) (a b : ℝ) (hab : a ≤ b) :
    (S.fock h).number.P (Ioc a b) = (S.fock h).number.P (Iic b) - (S.fock h).number.P (Iic a) := by
  ext v : 1
  apply S.ext
  intro n
  filter_upwards [(S.fock h).count (Ioc a b) measurableSet_Ioc n v,
    (S.fock h).count (Iic a) measurableSet_Iic n v,
    (S.fock h).count (Iic b) measurableSet_Iic n v,
    S.wave_add n ((S.fock h).number.P (Iic b) v) (-((S.fock h).number.P (Iic a) v)),
    S.wave_smul n (-1 : ℂ) ((S.fock h).number.P (Iic a) v)] with k hi ha hb hAdd hNeg
  change S.wave n ((S.fock h).number.P (Ioc a b) v) k =
    S.wave n ((S.fock h).number.P (Iic b) v - (S.fock h).number.P (Iic a) v) k
  rw [sub_eq_add_neg,hAdd,Pi.add_apply,← neg_one_smul ℂ ((S.fock h).number.P (Iic a) v),hNeg,
    Pi.smul_apply,neg_one_smul]
  change S.wave n ((S.fock h).number.P (Ioc a b) v) k = _ at hi
  change S.wave n ((S.fock h).number.P (Iic a) v) k = _ at ha
  change S.wave n ((S.fock h).number.P (Iic b) v) k = _ at hb
  rw [hi,ha,hb]
  by_cases hA : (n : ℝ) ≤ a
  · have hB := hA.trans hab
    simp [hA, hB, not_lt_of_ge hA]
  · by_cases hB : (n : ℝ) ≤ b
    · simp [hA, hB, lt_of_not_ge hA]
    · simp [hA, hB]

/-- An integer signed shift differentiates the original number graph by
exactly that integer. This uses the complete Fock sectors. -/
theorem trial_shift_number_graph (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {v w : H.E} (hw : Graph (S.fock h).number.operator v w) :
    Graph (S.fock h).number.operator (T v) (T w + (d : ℂ) • T v) := by
  let N := (S.fock h).number
  apply (S.number_graph (hbar := h) freqMeas _ _).mpr
  intro n
  let J := Ioc ((n : ℝ)-(d : ℝ)-1) ((n : ℝ)-(d : ℝ))
  let I := Ioc ((n : ℝ)-1) (n : ℝ)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hNat : (n : ℝ) ∈ I := ⟨by change (n : ℝ)-1 < n; linarith,le_rfl⟩
  have hShift : N.P I * T = T * N.P J := by
    rw [show I = _ from rfl,show J = _ from rfl,
      count_interval_eq_sub S h _ _ (by linarith),
      count_interval_eq_sub S h _ _ (by linarith),sub_mul,mul_sub]
    change (N.P (Iic (n : ℝ))) * T - (N.P (Iic ((n : ℝ)-1))) * T = _
    rw [← hT ((n : ℝ)-(d : ℝ)), ← hT ((n : ℝ)-(d : ℝ)-1)]
    rw [show (n : ℝ)-(d : ℝ)+(d : ℝ) = n by ring,
      show (n : ℝ)-(d : ℝ)-1+(d : ℝ) = n-1 by ring]
  have hQ : N.P J w = ((n : ℂ)-(d : ℂ)) • N.P J v := by
    apply S.ext
    intro m
    filter_upwards [(S.fock h).count J hJ m w,(S.fock h).count J hJ m v,
      (S.number_graph (hbar := h) freqMeas _ _).mp hw m,
      S.wave_smul m ((n : ℂ)-(d : ℂ)) (N.P J v)] with k hwJ hvJ hwg hs
    rw [hs,Pi.smul_apply]
    change S.wave m (N.P J w) k = _ at hwJ
    change S.wave m (N.P J v) k = _ at hvJ
    rw [hwJ,hvJ]
    by_cases hm : (m : ℝ) ∈ J
    · have hm₁ : (n : ℝ)-(d : ℝ)-1 < m := hm.1
      have hm₂ : (m : ℝ) ≤ (n : ℝ)-(d : ℝ) := hm.2
      have hm₁' : ((n : ℤ)-(d : ℤ)-1) < (m : ℤ) := by exact_mod_cast hm₁
      have hm₂' : (m : ℤ) ≤ (n : ℤ)-d := by exact_mod_cast hm₂
      have hm' : (m : ℤ) = (n : ℤ)-d := by omega
      have hc : (m : ℂ) = (n : ℂ)-(d : ℂ) := by exact_mod_cast hm'
      rw [ite_eq_left hm,ite_eq_left hm]
      change S.wave m w k = _ • S.wave m v k
      simpa only [freq,Complex.ofReal_natCast,hc] using hwg
    · simp only [ite_eq_right hm,smul_zero]
  have hwQ : N.P I (T w) = ((n : ℂ)-(d : ℂ)) • N.P I (T v) := by
    change (N.P I * T) w = ((n : ℂ)-(d : ℂ)) • (N.P I * T) v
    rw [hShift]
    change T (N.P J w) = ((n : ℂ)-(d : ℂ)) • T (N.P J v)
    rw [hQ,map_smul]
  filter_upwards [(S.fock h).count I hI n (T v),(S.fock h).count I hI n (T w),
    S.wave_add n (T w) ((d : ℂ) • T v), S.wave_smul n (d : ℂ) (T v),
    S.wave_smul n ((n : ℂ)-(d : ℂ)) (N.P I (T v))] with k h₁ h₂ ha hs hDiff
  change S.wave n (N.P I (T v)) k = _ at h₁
  change S.wave n (N.P I (T w)) k = _ at h₂
  rw [ite_eq_left hNat] at h₁ h₂
  change S.wave n (N.P I (T v)) k = S.wave n (T v) k at h₁
  change S.wave n (N.P I (T w)) k = S.wave n (T w) k at h₂
  have he : S.wave n (T w) k = ((n : ℂ)-(d : ℂ)) • S.wave n (T v) k := by
    rw [← h₂,hwQ,hDiff,Pi.smul_apply,h₁]
  rw [ha]
  change S.wave n (T w) k + S.wave n ((d : ℂ) • T v) k = _
  rw [hs,Pi.smul_apply,he,← add_smul,sub_add_cancel]
  simp only [freq,Complex.ofReal_natCast]

/-- The first inverse power is smaller by the exact occupation floor on
the support of the original count projection. -/
theorem trial_inverse_on_count_floor (S : Sectors H) (h : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    let N := (S.fock h).number
    let P := N.P (Ici b)
    Commute P (graphInverse N 1) ∧ ‖P * graphInverse N 1‖ ≤ (1+b)⁻¹ := by
  intro N P
  let g := distinguishedGraphInverseSymbol 1
  have hg := distinguishedGraphInverseSymbol_borel 1
  have hP := indBB (measurableSet_Ici (a := b))
  have hProd : P * graphInverse N 1 = N.bounded (ind (Ici b) * g) := by
    ext v : 1
    change P (N.bounded g v) = _
    rw [show P = N.bounded (ind (Ici b)) from (boundedInd N measurableSet_Ici).symm, boundedMul N hP hg]
  constructor
  · show P * graphInverse N 1 = graphInverse N 1 * P
    rw [hProd]
    ext v : 1
    change N.bounded (ind (Ici b) * g) v = N.bounded g (P v)
    rw [show P = N.bounded (ind (Ici b)) from (boundedInd N measurableSet_Ici).symm,
      boundedMul N hg hP,mul_comm]
  · rw [hProd]
    apply boundedNorm _ (bbMul hP hg) (by positivity)
    intro e
    by_cases he : e ∈ Ici b
    · have he₀ : 0 ≤ e := hb.trans he
      rw [Pi.mul_apply,ind,indicator_of_mem he,Pi.one_apply,one_mul,
        distinguishedGraphInverseSymbol_apply 1 he₀,
        pow_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (add_le_add_right he 1)
    · simp only [Pi.mul_apply,ind,indicator_of_notMem he,zero_mul,norm_zero]
      positivity

/-- First-order signed shift and the tested occupation floor give the
exact conjugation operator on every fixed integral occupation power. -/
theorem trial_shift_number_conjugation (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T) (m : ℕ) :
    let N := (S.fock h).number
    let R := (d : ℂ) • (N.P (Ici b) * graphInverse N 1)
    T * graphInverse N m = graphInverse N m * (T * (1+R)^m) ∧ ‖R‖ ≤ |(d : ℝ)| / (1+b) := by
  intro N R
  let P := N.P (Ici b)
  let G := graphInverse N 1
  have hN := number_nonnegative (S.fock h)
  have hP := trial_inverse_on_count_floor S h hb
  have hP' : Commute P G := hP.1
  have hR' : Commute (1+R) G := (Commute.one_left G).add_left
    ((hP'.mul_left (Commute.refl G)).smul_left (d : ℂ))
  have hBase : T * G = G * (T * (1+R)) := by
    ext v : 1
    have hv : Graph (N.power 1) (G v) v := by
      simpa only [Nat.cast_one] using (graphInverse_iff hN 1 (G v) v).mpr rfl
    have hu : Graph N.operator (G v) (v-G v) := (powerOne N _ _).mp (by rwa [sub_add_cancel])
    have hw := (powerOne N _ _).mpr (trial_shift_number_graph S h T d hT hu)
    change Graph (N.power 1) (T (G v)) ((T (v-G v) + (d : ℂ) • T (G v)) + T (G v)) at hw
    have hw' : (T (v-G v) + (d : ℂ) • T (G v)) + T (G v) = T ((1+R) v) := by
      have he : T (P (G v)) = T (G v) := DFunLike.congr_fun hSupport (G v)
      change _ = T (v + (d : ℂ) • P (G v))
      rw [map_add,map_smul,he,map_sub]
      abel
    rw [hw'] at hw
    change T (G v) = G (T ((1+R) v))
    exact (graphInverse_iff hN 1 (T (G v)) (T ((1+R) v))).mp
      (by simpa only [Nat.cast_one] using hw)
  have hPow (k : ℕ) : graphInverse N k = G^k := by
    induction k with
    | zero =>
        ext v : 1
        exact ((graphInverse_iff hN 0 v v).mp (by
          simpa only [Nat.cast_zero] using (powerZero N v v).mpr rfl)).symm
    | succ k ih =>
        rw [pow_succ,← ih]
        ext v : 1
        exact graphInverse_add hN k 1 v
  constructor
  · rw [hPow]
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ G,← mul_assoc,ih,pow_succ (1+R),
          show G^m * (T * (1+R)^m) * G = G^m * (T * ((1+R)^m * G)) by noncomm_ring,
          ((hR'.pow_left m).eq),← mul_assoc T G,hBase]
        have hComm : Commute (1+R) ((1+R)^m) := (Commute.refl (1+R)).pow_right m
        simp only [mul_assoc]
        rw [hComm.eq]
  · have he : ‖(d : ℂ)‖ = |(d : ℝ)| := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    rw [show ‖R‖ = _ from norm_smul (d : ℂ) (P*G),he,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hP.2 (abs_nonneg _)

private theorem trial_small_pow_defect (R : Op H) (hR : ‖R‖ ≤ 1) (m : ℕ) :
    ‖(1+R)^m-1‖ ≤ ((2 : ℝ)^m-1)*‖R‖ := by
  have hOne : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hTwo : ‖1+R‖ ≤ 2 := by
    have ht := norm_add_le (1 : Op H) R
    linarith only [ht,hOne,hR]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show (1+R)^(m+1)-1 = ((1+R)^m-1)*(1+R)+R by rw [pow_succ]; noncomm_ring]
      calc
        _ ≤ ‖((1+R)^m-1)*(1+R)‖+‖R‖ := norm_add_le _ _
        _ ≤ ‖(1+R)^m-1‖*‖1+R‖+‖R‖ := add_le_add_left (norm_mul_le _ _) _
        _ ≤ ((2 : ℝ)^m-1)*‖R‖*2+‖R‖ := by
          exact add_le_add_left (mul_le_mul ih hTwo (norm_nonneg _)
            ((norm_nonneg _).trans ih)) _
        _ = ((2 : ℝ)^(m+1)-1)*‖R‖ := by rw [pow_succ]; ring

/-- The occupation-weighted defect of the shifted row gains the inverse
occupation floor. The constant depends only on the fixed graph order. -/
theorem trial_shift_number_defect (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T)
    (hSmall : |(d : ℝ)| / (1+b) ≤ 1) (m : ℕ) :
    let N := (S.fock h).number
    let R := (d : ℂ) • (N.P (Ici b) * graphInverse N 1)
    ‖T*(1+R)^m-T‖ ≤ ((2 : ℝ)^m-1)*‖T‖*(|(d : ℝ)| / (1+b)) := by
  intro N R
  have hR := (trial_shift_number_conjugation S h T d hT hb hSupport m).2
  have h := trial_small_pow_defect R (hR.trans hSmall) m
  rw [show T*(1+R)^m-T = T*((1+R)^m-1) by rw [mul_sub,mul_one]]
  have hK : 0 ≤ (2 : ℝ)^m-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ‖T‖*‖(1+R)^m-1‖ := norm_mul_le _ _
    _ ≤ ‖T‖*(((2 : ℝ)^m-1)*‖R‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ ‖T‖*(((2 : ℝ)^m-1)*(|(d : ℝ)| / (1+b))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hK) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
