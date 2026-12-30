import QG.Scalar.Scattering.Shifts.HardShiftReverseSpectatorTruncation

/-! The free hard-shift pairing tends to zero uniformly over the incoming
Hilbert unit ball with the outgoing vector and spectator occupation fixed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private reverseColumnSize reverseColumnSize_sq reverse_spectator_slab_dual from QG.Scalar.Scattering.Shifts.HardShiftReverseSpectatorDual
open private reverse_outgoing_representative reverseCutEnergy reverseCutSection reverseCutSection_measurable
  reverseCutSection_low reverseCutSection_bound reverseCutSection_memLp
  reverseCutSection_error_tendsto from QG.Scalar.Scattering.Shifts.HardShiftReverseSpectatorTruncation
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private fullSectorLIntegral_le spectatorComponent_le from QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound
open private lowerClock_shiftPair_free from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
open private hardShift_time_marked_memLp from QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem reverse_incoming_norm (n : ℕ) (v : x.H.E) (a : Spins n) {U : Shell n → Sector 2}
    (hU : ∀ i, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 i))
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x v k a =ᵐ[volume] U k) :
    (∀ i, MemLp (fun z : Shell n × Shell 2 => cartesian c (U z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume)) ∧
      Real.sqrt (∫ k, (reverseColumnSize c U k)^2) ≤ Real.sqrt (Fintype.card (Spins 2) : ℝ) * ‖v‖ := by
  let F (k : Shell n) := ∫⁻ p, ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (U k) p j‖^2)
  have hInput : (∫⁻ k, F k) ≤ ENNReal.ofReal (‖v‖^2) := by
    calc
      _ = ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x v k a) p j‖^2) := by
        apply lintegral_congr_ae
        filter_upwards [hE] with k hk
        apply lintegral_congr_ae
        filter_upwards [hardShift_cartesian_congr c hk] with p hp
        rw [hp]
      _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x v k b) p j‖^2) :=
        Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x v k b) p j‖^2))
          (fun _ _ => bot_le) (Finset.mem_univ a)
      _ = _ := lintegral_cartesian_spectator_norm 2 n v
      _ ≤ _ := fullSectorLIntegral_le (2+n) v
  have hL (i : Spins 2) : MemLp (fun z : Shell n × Shell 2 => cartesian c (U z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume) := by
    have hm := measurable_cartesian_joint (c := c) i (hU i)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [lintegral_prod _ (hm.norm.pow_const 2).ennreal_ofReal.aemeasurable]
    refine (lintegral_mono (fun k => lintegral_mono (fun p => ENNReal.ofReal_le_ofReal ?_))).trans_lt
      (hInput.trans_lt ENNReal.ofReal_lt_top)
    exact Finset.single_le_sum (f := fun j : Spins 2 => ‖cartesian c (U k) p j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨hL, ?_⟩
  rw [(reverseColumnSize_sq hL).2, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Spins 2, ‖v‖^2 := Finset.sum_le_sum fun i _ =>
      (Real.sqrt_le_left (norm_nonneg v)).mp
        (spectatorComponent_le U i ‖v‖ (norm_nonneg _) (hL i) hInput)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem reverse_spectator_pairing_error {n : ℕ}
    {W Z : Shell n → Sector 3} {G : Shell n × Shell 3 → Spins 3 → ℂ}
    {C : ℝ}
    (hW : ∀ i, MemLp (fun z : Shell n × Shell 3 => cartesian c (W z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hZ : ∀ i, MemLp (fun z : Shell n × Shell 3 => cartesian c (Z z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hG : ∀ i, MemLp (fun z => G z i) 2 ((volume : Measure (Shell n)).prod volume))
    (hGC : ∀ i, Real.sqrt (∫ z, ‖G z i‖^2 ∂(volume : Measure (Shell n)).prod volume) ≤ C) :
    ‖(∫ k : Shell n, sectorInner (cartesian c (W k)) (fun p => G (k,p))) -
      (∫ k : Shell n, sectorInner (cartesian c (Z k)) (fun p => G (k,p)))‖ ≤
      (∑ i : Spins 3, Real.sqrt (∫ z : Shell n × Shell 3,
        ‖cartesian c (W z.1) z.2 i - cartesian c (Z z.1) z.2 i‖^2
          ∂(volume : Measure (Shell n)).prod volume)) * C := by
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  let F (V : Shell n → Sector 3) (z : Shell n × Shell 3) :=
    ∑ i : Spins 3, conj (cartesian c (V z.1) z.2 i) * G z i
  have hF (V : Shell n → Sector 3)
      (hV : ∀ i, MemLp (fun z : Shell n × Shell 3 => cartesian c (V z.1) z.2 i) 2 μ) :
      Integrable (F V) μ :=
    integrable_finsetSum _ (fun i _ => (hV i).star.integrable_mul (hG i))
  have hEq (V : Shell n → Sector 3) (hV : Integrable (F V) μ) :
      (∫ k : Shell n, sectorInner (cartesian c (V k)) (fun p => G (k,p))) = ∫ z, F V z ∂μ :=
    (integral_prod _ hV).symm
  rw [hEq W (hF W hW), hEq Z (hF Z hZ), ← integral_sub (hF W hW) (hF Z hZ)]
  let E (i : Spins 3) (z : Shell n × Shell 3) := cartesian c (W z.1) z.2 i - cartesian c (Z z.1) z.2 i
  have hE (i : Spins 3) : MemLp (E i) 2 μ := (hW i).sub (hZ i)
  let J (i : Spins 3) (z : Shell n × Shell 3) := conj (E i z) * G z i
  have hJ (i : Spins 3) : Integrable (J i) μ := (hE i).star.integrable_mul (hG i)
  have he (z : Shell n × Shell 3) : F W z - F Z z = ∑ i : Spins 3, J i z := by
    simp only [F, E, J, map_sub, sub_mul, Finset.sum_sub_distrib]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hJ i), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_integral_le_integral_norm (J i)).trans ?_
  simp only [J, norm_mul, RCLike.norm_conj]
  exact (integral_mul_le_sqrt_integral_sq_mul (hE i).norm (hG i).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hGC i) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1000000 in
private theorem hardShift_shiftIntegral_reverse_timed_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u : x.H.E) (a : Spins n) :
    ∃ m : ℝ → ℝ, (∀ t, 0 ≤ m t) ∧ Tendsto m (cocompact ℝ) (𝓝 0) ∧
      ∀ t (v : x.H.E),
        ‖∫ k : Shell n, LowerClock.shiftPair (hardShiftData c hB hsmall)
          (spectator x (x.F.free t v) k a) (spectator x (x.F.free t u) k a)‖ ≤ m t * ‖v‖ := by
  obtain ⟨W, hW, hWL, hWE⟩ := reverse_outgoing_representative n u a
  let D := c.mass
  have hD : 0 < D := planck_pos c
  let Z (j : ℕ) := reverseCutSection D j W
  let ZL (j : ℕ) (i : Spins 3) := reverseCutSection_memLp hW hWL D j i
  have hs (j : ℕ) := reverse_spectator_slab_dual (μ := (volume : Measure (Shell n)))
    hB hsmall (show 0 < reverseCutEnergy D j from lt_min hD (by positivity))
    (min_le_left _ _) (le_refl D) (reverseCutSection_measurable hW D j) (ZL j)
    (reverseCutSection_low D j W) (Nat.cast_nonneg j) (reverseCutSection_bound D j W)
  choose p hp₀ hp hpbd using hs
  let E (j : ℕ) := ∑ i : Spins 3, Real.sqrt (∫ z : Shell n × Shell 3,
    ‖cartesian c (W z.1) z.2 i - cartesian c (Z j z.1) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hi (i : Spins 3) := Real.continuous_sqrt.continuousAt.tendsto.comp
      (reverseCutSection_error_tendsto hW hWL D i)
    simpa only [E, Z, Function.comp_def, Real.sqrt_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hi i)
  let C := Real.sqrt (hardShiftSectionPrice c D).toReal
  let L := Real.sqrt (Fintype.card (Spins 2) : ℝ)
  let P (j : ℕ) (t : ℝ) := Real.sqrt 3 * (p j t * L + E j * C)
  have hP (j t) : 0 ≤ P j t :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (hp₀ j t) (Real.sqrt_nonneg _))
      (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hPL (j : ℕ) : Tendsto (P j) (cocompact ℝ) (𝓝 (Real.sqrt 3 * (E j * C))) := by
    simpa only [P, zero_mul, zero_add] using
      ((((hp j).mul_const L).add_const (E j * C)).const_mul (Real.sqrt 3))
  have hEL : Tendsto (fun j => Real.sqrt 3 * (E j * C)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hE.mul_const C).const_mul (Real.sqrt 3)
  let m (t : ℝ) := sInf (Set.range fun j => P j t)
  have hM₀ (t : ℝ) : 0 ≤ m t :=
    le_csInf (Set.range_nonempty _) (fun _ ⟨j, hj⟩ => hj ▸ hP j t)
  have hM (j : ℕ) (t : ℝ) : m t ≤ P j t :=
    csInf_le ⟨0, fun _ ⟨i, hi⟩ => hi ▸ hP i t⟩ (Set.mem_range_self j)
  refine ⟨m, hM₀, ?_, ?_⟩
  · refine tendsto_order.2 ⟨fun e he => Eventually.of_forall (fun t => he.trans_le (hM₀ t)), fun e he => ?_⟩
    obtain ⟨j, hj⟩ := (hEL.eventually_lt_const he).exists
    exact ((hPL j).eventually_lt_const hj).mono fun t ht => (hM j t).trans_lt ht
  intro t v
  let d := hardShiftData c hB hsmall
  let I := ‖∫ k : Shell n, LowerClock.shiftPair d
    (spectator x (x.F.free t v) k a) (spectator x (x.F.free t u) k a)‖
  obtain ⟨S, hS, hScreen, hEq⟩ := exists_hardShiftSpectator_representative n v a
  obtain ⟨hSV, hSC⟩ := reverse_incoming_norm n v a hS hEq
  let G (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (hardShiftFreeMarked c B D t (S z.1)) z.2 i
  have hG (i : Spins 3) := hardShiftFreeMarked_spectator_sq_le hB hsmall hD le_rfl n v a S hS hScreen hEq i t
  have hGC (i : Spins 3) :
      Real.sqrt (∫ z, ‖G z i‖^2 ∂(volume : Measure (Shell n)).prod volume) ≤ C * ‖v‖ := by
    refine (Real.sqrt_le_sqrt (hG i).2).trans_eq ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)]
  have hMark := ae_all_iff.mpr (fun i : Spins 3 =>
    hardShift_time_marked_memLp hB hsmall t S i hS (hG i).1)
  have hPair := lowerClock_shiftPair_free hB hsmall n v u a t S hEq hMark
  have hPair' : ∀ᵐ k : Shell n ∂volume, LowerClock.shiftPair d
      (spectator x (x.F.free t v) k a) (spectator x (x.F.free t u) k a) =
        (Real.sqrt 3 : ℂ) * sectorInner (cartesian c (W k)) (fun q => G (k,q)) := by
    filter_upwards [hPair,hWE] with k hk hw
    rw [hk, Boson.sectorInner_congr hw EventuallyEq.rfl]
  have hIB (j : ℕ) : I ≤ P j t * ‖v‖ := by
    have err := reverse_spectator_pairing_error
      hWL (ZL j) (fun i => (hG i).1) hGC
    have hz := (hpbd j t S hS hSV hScreen).trans
      (mul_le_mul_of_nonneg_left hSC (hp₀ j t))
    let A := ∫ k : Shell n, sectorInner (cartesian c (W k)) (fun q => G (k,q))
    let A' := ∫ k : Shell n, sectorInner (cartesian c (Z j k)) (fun q => G (k,q))
    change ‖A - A'‖ ≤ E j * (C * ‖v‖) at err
    change ‖A'‖ ≤ p j t * (L * ‖v‖) at hz
    unfold I
    rw [integral_congr_ae hPair', integral_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt 3 * ‖A‖ ≤ _
    calc
      _ ≤ Real.sqrt 3 * (‖A'‖ + ‖A - A'‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        convert norm_add_le A' (A - A') using 2
        abel
      _ ≤ Real.sqrt 3 * (p j t * (L * ‖v‖) + E j * (C * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hz err) (Real.sqrt_nonneg _)
      _ = _ := by unfold P; ring
  change I ≤ m t * ‖v‖
  by_cases hv : ‖v‖ = 0
  · simpa only [hv, mul_zero] using hIB 0
  · have hv₀ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    apply (div_le_iff₀ hv₀).mp
    exact le_csInf (Set.range_nonempty _) fun _ ⟨j, hj⟩ => hj ▸ (div_le_iff₀ hv₀).mpr (hIB j)

end QG.Scalar.Scattering
