import QG.Scalar.Scattering.Clustering.FastConversionOperatorCore

/-! Uniform operator bounds and stability under kernel perturbations. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition Canonical.LogMass

set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

open private conversionRestMass conversion_slotBound conversion_slotGenerator_inner
  conversion_activeOp conversion_entryOp conversion_activeOp_inner conversion_entryOp_inner
  conversion_activeOp_tendsto from QG.Scalar.Scattering.Clustering.FastConversionOperatorCore
open private LowerClockSlotBound lowerClock_slotForm lowerClock_slotForm_apply
  lowerClock_slotTerm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private LowerClockCartesianL2 lowerClock_cartesianRow lowerClock_rawColumn
  lowerClock_conjugateColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockRestL2 lowerClock_restConjugate lowerClock_restPhase lowerClock_screenedConjugate
  from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private restBaseVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_slotPair lowerClock_slotPair_inner lowerClock_slotGenerator
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit

private theorem conversion_screenedConjugate_norm_le (c : Constants) (ϑ : Cutoff)
    (w : ℝ) (n : ℕ) (t : ℝ) :
    ‖lowerClock_screenedConjugate c ϑ w 0 n t‖ ≤ radialMultiplierBound ϑ := by
  let T := lowerClock_restConjugate c ϑ w 0 n t
  let U := lowerClock_restPhase ϑ 0 n (t / c.hbar)
  let S : LowerClockRestL2 0 n →L[ℂ] LowerClockRestL2 0 n :=
    radialProductOperator ((volume : Measure (Shell n)).prod (restBaseVolume 0))
      (radialFourierOperator ϑ w)
  have hS : ‖S‖ ≤ radialMultiplierBound ϑ :=
    (norm_radialProductOperator_le (μ := (volume : Measure (Shell n)).prod (restBaseVolume 0))
      (radialFourierOperator ϑ w)).trans (radialFourierOperator_norm_le ϑ w)
  have hT : ‖T‖ ≤ radialMultiplierBound ϑ := by
    apply opNorm_le_bound _ (radialMultiplierBound_nonneg ϑ)
    intro f
    change ‖U.symm (S (U f))‖ ≤ _
    rw [U.symm.norm_map, ← U.norm_map f]
    exact (S.le_opNorm (U f)).trans (mul_le_mul_of_nonneg_right
      hS (norm_nonneg _))
  apply opNorm_le_bound _ (radialMultiplierBound_nonneg ϑ)
  intro u
  change ‖fun i : Spins 2 => T (u.val i)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (radialMultiplierBound_nonneg ϑ) (norm_nonneg _))).mpr
  intro i
  exact ((T.le_opNorm (u.val i)).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f := u.val) i) (radialMultiplierBound_nonneg ϑ))

private def conversion_columnBound (x : Realized c) (ϑ : Cutoff) {n : ℕ}
    (a : Spins n) (i : Spins 2) : ℝ :=
  ‖lowerClock_cartesianRow c ϑ 0 n i‖ * ((1 + radialMultiplierBound ϑ) *
    ‖lowerClock_restInputCLM (x := x) ϑ 0 n a‖)

private theorem conversion_columnBound_nonneg (ϑ : Cutoff) {n : ℕ} (a : Spins n) (i : Spins 2) :
    0 ≤ conversion_columnBound x ϑ a i := by
  unfold conversion_columnBound
  have := radialMultiplierBound_nonneg ϑ
  positivity

private theorem conversion_rawColumn_norm_le (ϑ : Cutoff) {n : ℕ} (a : Spins n) (i : Spins 2) :
    ‖lowerClock_rawColumn (x := x) ϑ 0 n a i‖ ≤ conversion_columnBound x ϑ a i := by
  unfold lowerClock_rawColumn conversion_columnBound
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (radialMultiplierBound_nonneg ϑ)))
    (norm_nonneg _))

private theorem conversion_conjugateColumn_norm_le (ϑ : Cutoff) (w : ℝ)
    {n : ℕ} (a : Spins n) (i : Spins 2) :
    ‖lowerClock_conjugateColumn (x := x) ϑ w 0 n a i 0‖ ≤ conversion_columnBound x ϑ a i := by
  unfold lowerClock_conjugateColumn conversion_columnBound
  refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (conversion_screenedConjugate_norm_le c ϑ w n 0).trans (le_add_of_nonneg_left zero_le_one)

private theorem conversion_norm_le_of_inner_bound (T : Op x.H) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ u v : x.H.E, ‖⟪v, T u⟫_ℂ‖ ≤ D * ‖u‖ * ‖v‖) : ‖T‖ ≤ D := by
  apply opNorm_le_bound _ hD
  intro u
  have hu := h u (T u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hu
  by_cases hz : T u = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hD (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hu) (norm_pos_iff.mpr hz)

private theorem conversion_slotForm_bound (p : Packets x) (K : KernelRS 2 2)
    {n : ℕ} (i j : Spins 2) {D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : LowerClockSlotBound p (m := 0) (l := 0) K n i j D)
    (U V : x.H.E →L[ℂ] LowerClockCartesianL2 0 n) (hU : ‖U‖ ≤ A) (hV : ‖V‖ ≤ B)
    (u v : x.H.E) :
    ‖lowerClock_slotForm p (m := 0) (l := 0) K n i j h (U u) (V v)‖ ≤
      (A * B * D) * ‖u‖ * ‖v‖ := by
  rw [lowerClock_slotForm_apply]
  have hu := (U.le_opNorm u).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg u))
  have hv := (V.le_opNorm v).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg v))
  calc
    _ ≤ D * ‖U u‖ * ‖V v‖ := (h (U u) (V v)).2
    _ ≤ D * (A * ‖u‖) * (B * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu hD) hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem conversion_slot_opNorm (p : Packets x) (K : KernelRS 2 2)
    (ϑ : Cutoff) (w : ℝ) {n : ℕ} (a : Spins n) (i j : Spins 2)
    {D : ℝ} (hD : 0 ≤ D) (h : LowerClockSlotBound p (m := 0) (l := 0) K n i j D) :
    let R := conversion_columnBound x ϑ a i * conversion_columnBound x ϑ a j * D
    ‖lowerClock_slotGenerator p (m := 0) (l := 0) K ϑ w a i j h‖ ≤ R ∧
    ‖lowerClock_slotPair p (m := 0) (l := 0) K ϑ a i j h‖ ≤ R := by
  let R := conversion_columnBound x ϑ a i * conversion_columnBound x ϑ a j * D
  have hi := conversion_columnBound_nonneg (x := x) ϑ a i
  have hj := conversion_columnBound_nonneg (x := x) ϑ a j
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hi hj) hD
  have hform := conversion_slotForm_bound p K i j (B := conversion_columnBound x ϑ a j) hD hi h
  constructor
  · apply conversion_norm_le_of_inner_bound _ hR
    intro u v
    rw [conversion_slotGenerator_inner p K ϑ w, norm_div,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hL := hform _ _ (conversion_rawColumn_norm_le ϑ a i)
      (conversion_conjugateColumn_norm_le ϑ w a j) u v
    have hR' := hform _ _ (conversion_conjugateColumn_norm_le ϑ w a i)
      (conversion_rawColumn_norm_le ϑ a j) u v
    change _ ≤ R * ‖u‖ * ‖v‖
    calc
      _ ≤ (R * ‖u‖ * ‖v‖ + R * ‖u‖ * ‖v‖) / 4 :=
        div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hL hR')) (by norm_num)
      _ = (R * ‖u‖ * ‖v‖) / 2 := by ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  · apply conversion_norm_le_of_inner_bound _ hR
    intro u v
    rw [lowerClock_slotPair_inner]
    exact hform _ _ (conversion_rawColumn_norm_le ϑ a i) (conversion_rawColumn_norm_le ϑ a j) u v

private def conversion_operatorBound (x : Realized c) (ϑ : Cutoff) (n : ℕ) : ℝ :=
  ‖(RadialForms.coefficient 2 2 n : ℂ)‖ *
    ∑ a : Spins n, ∑ i : Spins 2, ∑ j : Spins 2,
      conversion_columnBound x ϑ a i * conversion_columnBound x ϑ a j

private theorem conversion_operatorBound_nonneg (ϑ : Cutoff) (n : ℕ) :
    0 ≤ conversion_operatorBound x ϑ n := by
  apply mul_nonneg (norm_nonneg _)
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (conversion_columnBound_nonneg ϑ a i) (conversion_columnBound_nonneg ϑ a j)

private theorem conversion_sum_bound (ϑ : Cutoff) (n : ℕ) {D : ℝ}
    (T : Spins n → Spins 2 → Spins 2 → Op x.H)
    (hT : ∀ a i j, ‖T a i j‖ ≤ conversion_columnBound x ϑ a i * conversion_columnBound x ϑ a j * D) :
    ‖(RadialForms.coefficient 2 2 n : ℂ) • ∑ a, ∑ i, ∑ j, T a i j‖ ≤
      conversion_operatorBound x ϑ n * D := by
  rw [norm_smul, conversion_operatorBound, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT a i j)

private theorem conversion_slotForm_sub (p : Packets x) (K L : KernelRS 2 2) (n : ℕ) (i j : Spins 2)
    {D E F : ℝ} (hK : LowerClockSlotBound p (m := 0) (l := 0) K n i j D)
    (hL : LowerClockSlotBound p (m := 0) (l := 0) L n i j E)
    (hKL : LowerClockSlotBound p (m := 0) (l := 0) (K - L) n i j F)
    (u v : LowerClockCartesianL2 0 n) :
    lowerClock_slotForm p (m := 0) (l := 0) (K - L) n i j hKL u v =
      lowerClock_slotForm p (m := 0) (l := 0) K n i j hK u v -
        lowerClock_slotForm p (m := 0) (l := 0) L n i j hL u v := by
  simp only [lowerClock_slotForm_apply]
  rw [← integral_sub (hK u v).1 (hL u v).1]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [lowerClock_slotTerm, Pi.sub_apply, mul_sub, sub_mul]

private theorem conversion_activeOp_sub (p : Packets x) (K L : KernelRS 2 2)
    (ϑ : Cutoff) (w : ℝ) (n : ℕ) {D E F : ℝ}
    (hK : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D)
    (hL : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) L n i j E)
    (hKL : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) (K - L) n i j F) :
    conversion_activeOp p (K - L) ϑ w n hKL =
      conversion_activeOp p K ϑ w n hK - conversion_activeOp p L ϑ w n hL := by
  have hs (a : Spins n) (i j : Spins 2) :
      lowerClock_slotGenerator p (m := 0) (l := 0) (K - L) ϑ w a i j (hKL i j) =
        lowerClock_slotGenerator p (m := 0) (l := 0) K ϑ w a i j (hK i j) -
        lowerClock_slotGenerator p (m := 0) (l := 0) L ϑ w a i j (hL i j) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    simp only [_root_.sub_apply, inner_sub_right, conversion_slotGenerator_inner,
      conversion_slotForm_sub p K L n i j (hK i j) (hL i j) (hKL i j)]
    ring
  simp only [conversion_activeOp, hs, Finset.sum_sub_distrib, smul_sub]

/-- At fixed spectator count, bounded measurable conserving kernels give
bounded lifts with a common bound uniform in the width. The same bound
controls changes of the active lift in the conserving kernel supremum. -/
theorem fastConversion_operators (p : Packets x) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℝ), WidthValid (some w) →
      ∀ (K : KernelRS 2 2),
        (∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j)) →
      ∀ B : ℝ, 0 ≤ B → (∀ u v i j, total u = total v → ‖K u v i j‖ ≤ B) →
      ∃ X Y : Op x.H,
        (∀ u v, ⟪v, X u⟫_ℂ = RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v) ∧
        (∀ u v, ⟪v, Y u⟫_ℂ = RadialForms.lifted x (RadialForms.entry p K) n u v) ∧
        (∀ out u, Tendsto (fun t => delayFreeConjugate x X t u) (times out)
          (𝓝 ((if out then -Complex.I / 2 else Complex.I / 2) • Y u))) ∧
        ‖X‖ ≤ C * B ∧ ‖Y‖ ≤ C * B ∧
        ∀ (L : KernelRS 2 2),
          (∀ i j, Measurable (fun z : Shell 2 × Shell 2 => L z.1 z.2 i j)) →
          ∀ δ : ℝ, 0 ≤ δ →
          (∀ u v i j, total u = total v → ‖K u v i j - L u v i j‖ ≤ δ) →
          ∀ Z : Op x.H,
            (∀ u v, ⟪v, Z u⟫_ℂ = RadialForms.lifted x (RadialForms.active p ϑ (some w) L) n u v) →
            ‖X - Z‖ ≤ C * δ := by
  let C₀ := conversion_operatorBound x ϑ n
  have hC₀ : 0 ≤ C₀ := conversion_operatorBound_nonneg ϑ n
  have hmass : 0 ≤ conversionRestMass := ENNReal.toReal_nonneg
  refine ⟨C₀ * conversionRestMass, mul_nonneg hC₀ hmass, ?_⟩
  intro w hw K hK B hB hb
  let h := conversion_slotBound p K n hK hB hb
  let X := conversion_activeOp p K ϑ w n h
  let Y := conversion_entryOp p K ϑ n h
  have hX (J : KernelRS 2 2) {b : ℝ} (hb' : 0 ≤ b)
      (hJ : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) J n i j (b * conversionRestMass)) :
      ‖conversion_activeOp p J ϑ w n hJ‖ ≤ C₀ * conversionRestMass * b := by
    have hnorm := conversion_sum_bound ϑ n
      (fun a i j => lowerClock_slotGenerator p (m := 0) (l := 0) J ϑ w a i j (hJ i j))
      (fun a i j => (conversion_slot_opNorm p J ϑ w a i j (mul_nonneg hb' hmass) (hJ i j)).1)
    exact hnorm.trans_eq (by change C₀ * (b * conversionRestMass) = _; ring)
  refine ⟨X, Y, conversion_activeOp_inner p K ϑ hw n h, conversion_entryOp_inner p K ϑ n h,
    conversion_activeOp_tendsto p K ϑ hw n h, hX K hB h, ?_, ?_⟩
  · have hnorm := conversion_sum_bound ϑ n
      (fun a i j => lowerClock_slotPair p (m := 0) (l := 0) K ϑ a i j (h i j))
      (fun a i j => (conversion_slot_opNorm p K ϑ w a i j (mul_nonneg hB hmass) (h i j)).2)
    exact hnorm.trans_eq (by change C₀ * (B * conversionRestMass) = _; ring)
  · intro L hL δ hδ hclose Z hZ
    have hLbound (u v : Shell 2) (i j : Spins 2) (hc : total u = total v) :
        ‖L u v i j‖ ≤ B + δ := by
      have he : L u v i j = K u v i j - (K u v i j - L u v i j) := by ring
      calc
        _ ≤ ‖K u v i j‖ + ‖K u v i j - L u v i j‖ := by
          simpa only [← he] using norm_sub_le (K u v i j) (K u v i j - L u v i j)
        _ ≤ _ := add_le_add (hb u v i j hc) (hclose u v i j hc)
    let hL' := conversion_slotBound p L n hL (add_nonneg hB hδ) hLbound
    let hKL := conversion_slotBound p (K - L) n (fun i j => (hK i j).sub (hL i j)) hδ hclose
    have hZe : Z = conversion_activeOp p L ϑ w n hL' := by
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_left ℂ
      intro v
      exact (hZ u v).trans (conversion_activeOp_inner p L ϑ hw n hL' u v).symm
    rw [hZe, show X = conversion_activeOp p K ϑ w n h from rfl,
      ← conversion_activeOp_sub p K L ϑ w n h hL' hKL]
    exact hX (K - L) hδ hKL

end QG.Scalar.Scattering
