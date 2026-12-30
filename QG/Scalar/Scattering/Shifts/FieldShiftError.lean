import QG.Scalar.Scattering.Shifts.FieldShiftKernel
import QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
import QG.Scalar.Scattering.Shifts.HardShiftGatedPairing

/-! Uniform approximation of one spectator pairing by the outgoing slab. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift Canonical.LogMass

open private LowerClockCartesianL2 lowerClock_rawColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private FieldChart.chartDomain FieldChart.chartDomain_measurable
  FieldChart.cartPoint FieldChart.cartPoint_quasi from QG.Scalar.Scattering.Shifts.FieldChart
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private hardShiftFreeMarked_zero_eq from QG.Scalar.Scattering.Shifts.HardShiftGatedPairing
open private lp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

variable {c : Constants} {x : Realized c} {B ε : ℝ}

/-- A supplied Cartesian representative becomes its invariant representative on a chart. -/
private theorem fieldShiftChart_cartesian_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {m n : ℕ} (d : FieldChart μ m) (j : Spins (2+m))
    (V : Shell n → Sector (2+m)) (f : LowerClockCartesianL2 m n)
    (hf : (f : LowerClockCartesian m n → ℂ) =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => cartesian c (V z.1) z.2 j) :
    (d.coord c n f : ((Shell n × Space3) × X) → ℂ) =ᵐ[(fieldChartBase n).prod μ] fun z =>
      d.domain.indicator (fun y => V z.1.1 (d.point y) j) (z.1.2,z.2) := by
  have hq := FieldChart.cartPoint_quasi d c n
  have hd := FieldChart.chartDomain_measurable d n
  have hf' := (ae_restrict_iff' hd).mp (hq.ae hf)
  have hleg := (quasiMeasurePreserving_snd
    (μ := (volume : Measure (Shell n))) (ν := (volume : Measure (Shell (2+m))))).ae
      (ae_shell_leg_ne_zero (2+m))
  have hj' := (ae_restrict_iff' hd).mp (hq.ae hleg)
  filter_upwards [d.coord_ae c n f, hf', hj'] with z hz hfz hjz
  rw [hz]
  by_cases hmem : (z.1.2,z.2) ∈ d.domain
  · have hmem' : z ∈ FieldChart.chartDomain d n := hmem
    rw [indicator_of_mem hmem, indicator_of_mem hmem]
    change (jac c (d.point (z.1.2,z.2)) : ℂ) * f (FieldChart.cartPoint d c n z) = _
    rw [hfz hmem']
    simp only [FieldChart.cartPoint, cartesian, smul_inv_smul₀ c.quantum.ne']
    have he : ∀ i, d.point (z.1.2,z.2) i ≠ 0 := by
      intro i hi
      apply hjz hmem' i
      change (c.hbar⁻¹ • d.point (z.1.2,z.2)) i = 0
      rw [Pi.smul_apply, hi, smul_zero]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c he).ne')
  · simp only [indicator_of_notMem hmem]

private theorem fieldShiftIn_cartesian_ae (ϑ : Cutoff) (n : ℕ) (b : Spins n) (u : x.H.E)
    (S : Shell n → Sector 2)
    (hS : ∀ j, Measurable (fun z : Shell n × Shell 2 => S z.1 z.2 j))
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k b =ᵐ[volume] S k)
    (j : Spins 2) :
    (lowerClock_rawColumn ϑ 0 n b j u : LowerClockCartesian 0 n → ℂ)
      =ᵐ[lowerClock_cartesianMeasure 0 n] fun z => cartesian c (S z.1) z.2 j := by
  let F := lowerClock_rawColumn ϑ 0 n b j u
  have hM : Measurable (fun z : LowerClockCartesian 0 n => cartesian c (S z.1) z.2 j) :=
    measurable_cartesian_joint j (hS j)
  have hm : MeasurableSet {z : LowerClockCartesian 0 n | F z = cartesian c (S z.1) z.2 j} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable hM
  change ∀ᵐ z ∂(volume : Measure (Shell n)).prod (volume : Measure (Shell 2)),
    F z = cartesian c (S z.1) z.2 j
  apply (ae_prod_iff_ae_ae hm).mpr
  have hRaw : ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 2 ∂volume,
      F (k,p) = cartesian c (spectator x u k b) p j :=
    ae_ae_of_ae_prod (lowerClock_rawColumn_ae ϑ 0 n b j u)
  filter_upwards [hRaw, hE] with k hk he
  change ∀ᵐ p : Shell 2 ∂volume, F (k,p) = cartesian c (S k) p j
  filter_upwards [hk, hardShift_cartesian_congr c he] with p hp hrep
  exact hp.trans (congrFun hrep j)

/-- The full physical pairing is the raw Cartesian test against the time-zero marked column. -/
private theorem fieldShift_full_pair_inner (hB : 0 < B) (hb : B ≤ c.mass/2)
    (ϑ : Cutoff) (n : ℕ) (b : Spins n) (u v : x.H.E) (S : Shell n → Sector 2)
    (hS : ∀ j, Measurable (fun z : Shell n × Shell 2 => S z.1 z.2 j))
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k b =ᵐ[volume] S k)
    (W : Spins 3 → LowerClockCartesianL2 1 n)
    (hW : ∀ j, (W j : LowerClockCartesian 1 n → ℂ) =ᵐ[lowerClock_cartesianMeasure 1 n]
      fun z => cartesian c (hardShiftFreeMarked c B c.mass 0 (S z.1)) z.2 j) :
    (∫ k, LowerClock.shiftPair (hardShiftData c hB hb) (spectator x u k b) (spectator x v k b)) =
      (Real.sqrt 3 : ℂ) * ∑ j, ⟪lowerClock_rawColumn ϑ 1 n b j v, W j⟫_ℂ := by
  let ν := lowerClock_cartesianMeasure 1 n
  let M (z : LowerClockCartesian 1 n) (j : Spins 3) :=
    cartesian c (hardShiftFreeMarked c B c.mass 0 (S z.1)) z.2 j
  let F (z : LowerClockCartesian 1 n) (j : Spins 3) := cartesian c (spectator x v z.1 b) z.2 j
  let J (z : LowerClockCartesian 1 n) := ∑ j, conj (F z j) * M z j
  have hML (j : Spins 3) : MemLp (fun z => M z j) 2 ν := (Lp.memLp (W j)).ae_eq (hW j)
  have hI (j : Spins 3) : Integrable (fun z => conj (F z j) * M z j) ν :=
    ((Lp.memLp (lowerClock_rawColumn ϑ 1 n b j v)).ae_eq
      (lowerClock_rawColumn_ae ϑ 1 n b j v)).star.integrable_mul (hML j)
  have hFiber (j : Spins 3) : ∀ᵐ k : Shell n ∂volume, MemLp
      (fun p : Shell 3 => M (k,p) j) 2 volume := by
    have hm : Measurable (fun z => M z j) :=
      measurable_cartesian_joint (c := c) (U := fun k => hardShiftFreeMarked c B c.mass 0 (S k))
        j (measurable_hardShiftFreeMarked_joint c B c.mass 0 hS j)
    filter_upwards [((hML j).integrable_norm_pow (by decide)).prod_right_ae] with k hk
    exact (memLp_two_iff_integrable_sq_norm
      ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr hk
  have hPair : ∀ᵐ k : Shell n ∂volume,
      LowerClock.shiftPair (hardShiftData c hB hb) (spectator x u k b) (spectator x v k b) =
        (Real.sqrt 3 : ℂ) * ∫ p : Shell 3, J (k,p) := by
    filter_upwards [hE, spectator_cartesian_symmetric 3 n v b, ae_all_iff.mpr hFiber]
      with k hk hv hm
    let d := hardShiftData c hB hb
    have he := hardShift_cartesian_congr c
      (marked_congr d ((withDensity_absolutelyContinuous _ _).ae_le hk))
    have hm' (j : Spins 3) : MemLp (fun p => cartesian c (marked d (S k)) p j) 2 volume := by
      simpa only [M, d, hardShiftFreeMarked_zero_eq hB hb] using hm j
    change sectorInner (cartesian c (spectator x v k b))
      (cartesian c (raise d (spectator x u k b))) = _
    rw [hardShift_cartesian_raise, sectorInner_const_smul_right,
      Boson.sectorInner_congr EventuallyEq.rfl (symmetrize_ae_congr he),
      sectorInner_symmetrize_right hv hm']
    simp only [sectorInner, J, M, F, d, hardShiftFreeMarked_zero_eq hB hb]
  rw [integral_congr_ae hPair, integral_const_mul,
    ← integral_prod J (integrable_finsetSum _ fun j _ => hI j)]
  congr 1
  change (∫ z, ∑ j, conj (F z j) * M z j ∂ν) = _
  rw [integral_finsetSum _ (fun j _ => hI j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lowerClock_rawColumn_ae ϑ 1 n b j v, hW j] with z hz hw
  simp only [RCLike.inner_apply, hz, hw, F, M, mul_comm]

/-- The fixed spectator entry computed using the outgoing slab kernel. -/
def fieldShiftSlab (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (ϑ : Cutoff) (n : ℕ) (b : Spins n) (u v : x.H.E) : ℂ :=
  (Real.sqrt 3 : ℂ) * (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ) *
    ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
      ⟪fieldShiftOut.coord c n (lowerClock_rawColumn ϑ 1 n b a v),
        (fieldShiftKernel_bound hB hb hε hεm n i a s).operator
          (fieldShiftIn.coord c n (lowerClock_rawColumn ϑ 0 n b s u))⟫_ℂ

set_option maxHeartbeats 1500000 in
theorem fieldShiftError (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (ϑ : Cutoff) (n : ℕ) (b : Spins n) (u v : x.H.E) :
    ‖fieldShiftSlab hB hb hε hεm ϑ n b u v -
        ∫ k, LowerClock.shiftPair (hardShiftData c hB hb) (spectator x u k b) (spectator x v k b)‖ ≤
      Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
        Real.sqrt (hardShiftSectionPrice c ε).toReal * ‖u‖ * ‖v‖ := by
  obtain ⟨S,hS,hScreen,hE⟩ := exists_hardShiftSpectator_representative n u b
  let ν := lowerClock_cartesianMeasure 1 n
  let V (a : Spins 3) := lowerClock_rawColumn ϑ 1 n b a v
  let f (s : Spins 2) := fieldShiftIn.coord c n (lowerClock_rawColumn ϑ 0 n b s u)
  let G (D : ℝ) (a : Spins 3) (z : LowerClockCartesian 1 n) :=
    cartesian c (hardShiftFreeMarked c B D 0 (S z.1)) z.2 a
  have hm (a : Spins 3) := hardShiftFreeMarked_spectator_sq_le hB hb (planck_pos c) le_rfl
    n u b S hS hScreen hE a 0
  have hl (a : Spins 3) := hardShiftFreeMarked_spectator_sq_le hB hb hε hεm
    n u b S hS hScreen hE a 0
  let W (a : Spins 3) : LowerClockCartesianL2 1 n := (hm a).1.toLp (G c.mass a)
  let L (a : Spins 3) : LowerClockCartesianL2 1 n := (hl a).1.toLp (G ε a)
  have hW (a : Spins 3) : (W a : LowerClockCartesian 1 n → ℂ) =ᵐ[ν] G c.mass a :=
    (hm a).1.coeFn_toLp
  have hL (a : Spins 3) : (L a : LowerClockCartesian 1 n → ℂ) =ᵐ[ν] G ε a :=
    (hl a).1.coeFn_toLp
  have hD (a : Spins 3) : (W a - L a : LowerClockCartesianL2 1 n) =ᵐ[ν]
      fun z => cartesian c
        (hardShiftFreeMarked c B c.mass 0 (S z.1) - hardShiftFreeMarked c B ε 0 (S z.1)) z.2 a := by
    filter_upwards [Lp.coeFn_sub (W a) (L a), hW a, hL a] with z hz hw hl
    rw [hz, Pi.sub_apply, hw, hl]
    simp only [G, cartesian, Pi.sub_apply, sub_div]
  have hf (s : Spins 2) : ⇑(f s) =ᵐ[(fieldChartBase n).prod sampleMeasure] fun z =>
      fieldShiftIn.domain.indicator (fun y => S z.1.1 (fieldShiftIn.point y) s) (z.1.2,z.2) :=
    fieldShiftChart_cartesian_ae fieldShiftIn s S _ (fieldShiftIn_cartesian_ae ϑ n b u S hS hE s)
  have hop (a : Spins 3) :
      (∑ i, ∑ s, (fieldShiftKernel_bound hB hb hε hεm n i a s).operator (f s)) =
        fieldShiftOut.coord c n (W a - L a) := by
    apply Lp.ext
    exact (fieldShiftKernel_apply hB hb hε hεm n a S hS f hf).trans
      (fieldShiftChart_cartesian_ae fieldShiftOut a
        (fun k => hardShiftFreeMarked c B c.mass 0 (S k) - hardShiftFreeMarked c B ε 0 (S k))
        (W a - L a) (hD a)).symm
  have hslab : fieldShiftSlab hB hb hε hεm ϑ n b u v =
      (Real.sqrt 3 : ℂ) * ∑ a, ⟪V a, W a - L a⟫_ℂ := by
    have hr (a : Spins 3) : (∑ i, ∑ s, ⟪fieldShiftOut.coord c n (V a),
        (fieldShiftKernel_bound hB hb hε hεm n i a s).operator (f s)⟫_ℂ) =
        (((2 * Real.pi)^4 : ℝ) : ℂ) * ⟪V a, W a - L a⟫_ℂ := by
      simp only [← inner_sum]
      rw [hop a, fieldShiftOut.coord_inner]
    have hz : (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ) * ↑((2 * Real.pi)^4 : ℝ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    change (Real.sqrt 3 : ℂ) * (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ) *
      (∑ a, ∑ i, ∑ s, ⟪fieldShiftOut.coord c n (V a),
        (fieldShiftKernel_bound hB hb hε hεm n i a s).operator (f s)⟫_ℂ) = _
    simp_rw [hr]
    rw [← Finset.mul_sum, mul_assoc, ← mul_assoc (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ), hz, one_mul]
  have hfull := fieldShift_full_pair_inner hB hb ϑ n b u v S hS hE W hW
  have hsub : fieldShiftSlab hB hb hε hεm ϑ n b u v -
      (∫ k, LowerClock.shiftPair (hardShiftData c hB hb) (spectator x u k b) (spectator x v k b)) =
      -((Real.sqrt 3 : ℂ) * ∑ a, ⟪V a, L a⟫_ℂ) := by
    rw [hslab, hfull, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [inner_sub_right, V, sub_sub_cancel_left, Finset.sum_neg_distrib, mul_neg]
  have hvnorm (a : Spins 3) : ‖V a‖ ≤ ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (V a)), lp_norm_sq]
    have heq := (lowerClock_rawColumn_ae ϑ 1 n b a v).mono
      fun _ hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz
    change Real.sqrt (∫ z, ‖lowerClock_rawColumn ϑ 1 n b a v z‖ ^ 2 ∂ν) ≤ _
    rw [integral_congr_ae heq]
    exact lowerClock_rawSpectator_sqrtIntegral_le v b a
  have hLnorm (a : Spins 3) : ‖L a‖ ≤ Real.sqrt (hardShiftSectionPrice c ε).toReal * ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (L a)), lp_norm_sq]
    have heq := (hL a).mono fun _ hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz
    rw [integral_congr_ae heq]
    refine (Real.sqrt_le_sqrt (hl a).2).trans_eq ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)]
  rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt 3 * ∑ a, ‖⟪V a, L a⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * ∑ _a : Spins 3, ‖v‖ * (Real.sqrt (hardShiftSectionPrice c ε).toReal * ‖u‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        (norm_inner_le_norm _ _).trans (mul_le_mul (hvnorm a) (hLnorm a)
          (norm_nonneg _) (norm_nonneg _))) (Real.sqrt_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QG.Scalar.Scattering
