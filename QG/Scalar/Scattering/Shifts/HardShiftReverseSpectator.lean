import QG.Scalar.Scattering.Shifts.HardShiftReverseSlabDual
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm

/-! Joint measurability of the reverse dual price with ordered spectators
as parameters. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance reverseSpecPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseSpecFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

local instance reverseSpecSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

variable {X : Type*} [MeasurableSpace X]

theorem measurable_hardShiftReverseRow_param (c : Constants) (B D t : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : X → Sector 3}
    (hw : Measurable (fun y : X × Shell 3 => w y.1 y.2 a)) :
    Measurable (fun y : X × (Space3 × Sample) => hardShiftReverseRow c B D t y.2.1 i a s (w y.1) y.2.2) := by
  let A := (X × (Space3 × Sample)) × HardShiftOutgoingFibre
  let g (y : A) : HardShiftReverseCoordinates := (y.1.2.1,y.2,y.1.2.2)
  let k (y : A) := hardShiftOutputMap (hardShiftToOutput y.1.2.1 y.2)
  have hg : Measurable g := measurable_fst.snd.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd.snd)
  have hk : Measurable k := measurable_hardShiftOutputMap.comp
    (measurable_hardShiftToOutput_joint.comp (measurable_fst.snd.fst.prodMk measurable_snd))
  have hW := hw.comp (measurable_fst.fst.prodMk hk)
  have hK := Complex.continuous_ofReal.measurable.comp
    ((measurable_hardShiftReverseCoeff c B D i a s).comp hg)
  have hp : Measurable (fun p : A => conj (cis (t*(p.2.1-p.1.2.2.1)/c.hbar))) := by
    apply Complex.continuous_conj.measurable.comp
    unfold cis A
    fun_prop
  have hm := (hp.mul hK).mul hW
  simpa only [hardShiftReverseRow,Function.comp_def,Pi.mul_apply,g,k] using
    hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_hardShiftReverseSlabDualPrice_param (c : Constants) (B D t : ℝ)
    {w : X → Sector 3} (hw : ∀ a, Measurable (fun y : X × Shell 3 => w y.1 y.2 a)) :
    Measurable (fun x => hardShiftReverseSlabDualPrice c B D t (w x)) := by
  have hR (a : Spins 3) (i : Fin 2) (s : Spins 2) :=
    measurable_hardShiftReverseRow_param c B D t i a s (hw a)
  have hN (a : Spins 3) (i : Fin 2) (s : Spins 2) :
      Measurable (fun x => hardShiftReverseChartNorm
        (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s (w x) y.2)) := by
    unfold hardShiftReverseChartNorm
    exact Real.continuous_sqrt.measurable.comp (((hR a i s).norm.pow_const 2).ennreal_ofReal
      |>.lintegral_prod_right' (ν := (volume : Measure Space3).prod sampleMeasure)).ennreal_toReal
  unfold hardShiftReverseSlabDualPrice
  exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun s _ =>
      measurable_const.mul (hN a i s))

theorem hardShiftReverseSlabDualPrice_spectator_sq_tendsto {μ : Measure X}
    (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D)
    {w : X → Sector 3} (hw : ∀ a, Measurable (fun y : X × Shell 3 => w y.1 y.2 a))
    (hwlo : ∀ x k, energy k < ε → w x k = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ x k a, ‖w x k a‖ ≤ M)
    {G : X → ℝ} (hG : Integrable G μ)
    (hdom : ∀ t, ∀ᵐ x ∂μ, (hardShiftReverseSlabDualPrice c B D t (w x))^2 ≤ G x) :
    Tendsto (fun t => ∫ x, (hardShiftReverseSlabDualPrice c B D t (w x))^2 ∂μ)
      (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  conv_rhs => rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
  · exact Eventually.of_forall fun t =>
      ((measurable_hardShiftReverseSlabDualPrice_param c B D t hw).pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall fun t => (hdom t).mono fun x hx => by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hx
  · refine ae_of_all _ fun x => ?_
    have ht := hardShiftReverseSlabDualPrice_tendsto c hB hsmall hε hD (w := w x)
      (fun a => (hw a).comp (measurable_const.prodMk measurable_id)) (hwlo x) hM (hwbd x)
    simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2

open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private sectorDiag_ofReal' from QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

private theorem integral_spin_sq_le_sector {n : ℕ} {f : Sector n}
    (hf : ∀ i, MemLp (fun k => f k i) 2 (volume : Measure (Shell n))) (i : Spins n) :
    (∫ k, ‖f k i‖^2) ≤ (sectorInner f f).re := by
  have hI (j) := ((memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).mp (hf j))
  rw [sectorInner_diag_re,integral_finsetSum _ (fun j _ => hI j)]
  exact Finset.single_le_sum (f := fun j : Spins n => ∫ k : Shell n, ‖f k j‖^2)
    (fun j _ => integral_nonneg fun _ => sq_nonneg ‖f _ j‖) (Finset.mem_univ i)

private theorem sectorInner_raw_norm_le {n : ℕ} {f g : Sector n}
    (hf : ∀ i, MemLp (fun k => f k i) 2 (volume : Measure (Shell n)))
    (hg : ∀ i, MemLp (fun k => g k i) 2 (volume : Measure (Shell n))) :
    ‖sectorInner f g‖ ≤ (Fintype.card (Spins n) : ℝ) * normSector f * normSector g := by
  let E (i : Spins n) (k : Shell n) := conj (f k i) * g k i
  have hI (i) : Integrable (E i) volume := by
    have hs : AEStronglyMeasurable (fun k => conj (f k i)) (volume : Measure (Shell n)) :=
      (Complex.continuous_conj.measurable.comp_aemeasurable (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hb : MemLp (fun k => conj (f k i)) 2 (volume : Measure (Shell n)) :=
      (hf i).of_le_mul hs (c := 1) (ae_of_all _ fun _ => by simp)
    exact hb.integrable_mul (hg i)
  unfold sectorInner
  change ‖∫ k, ∑ i : Spins n, E i k‖ ≤ _
  rw [integral_finsetSum _ (fun i _ => hI i)]
  calc
    _ ≤ ∑ i : Spins n, ∫ k, ‖E i k‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => norm_integral_le_integral_norm (E i))
    _ ≤ ∑ _i : Spins n, normSector f * normSector g := by
      apply Finset.sum_le_sum
      intro i _
      simp only [E,norm_mul,Complex.norm_conj,normSector]
      refine (integral_mul_le_sqrt_integral_sq_mul (hf i).norm (hg i).norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
      exact mul_le_mul (Real.sqrt_le_sqrt (integral_spin_sq_le_sector hf i))
        (Real.sqrt_le_sqrt (integral_spin_sq_le_sector hg i)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem hardShiftCartesian_pairing_uniform_le (c : Constants) {B D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hD : 0 < D) (hDc : D ≤ c.mass) (t : ℝ)
    {u : Sector 2} {w : Sector 3}
    (hu : ∀ s, Measurable (fun k => u k s))
    (hU : ∀ s, MemLp (fun k => cartesian c u k s) 2 (volume : Measure (Shell 2)))
    (hW : ∀ a, MemLp (fun k => cartesian c w k a) 2 (volume : Measure (Shell 3)))
    (hs : ∀ k, SpinScreened k (u k)) :
    ‖sectorInner (cartesian c w) (cartesian c (hardShiftFreeMarked c B D t u))‖ ≤
      ((Fintype.card (Spins 3) : ℝ) * Real.sqrt (hardShiftCartesianPrice c D)) *
        normSector (cartesian c w) * normSector (cartesian c u) := by
  have hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤ := by
    rw [lintegral_hardShiftCartesian_spinSq c hu,← sectorDiag_ofReal' hU]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF := (hardShiftFreeMarked_cartesian_ordered c hB hsmall hD hDc hu hs hfin t).1
  have h := Real.sqrt_le_sqrt (hardShiftFreeMarked_cartesian_diag_le c hB hsmall hD hDc hu hs hfin hU t)
  simp only [Real.sqrt_mul (hardShiftCartesianPrice_nonneg c D)] at h
  refine (sectorInner_raw_norm_le hW hF).trans ?_
  calc
    _ ≤ (Fintype.card (Spins 3) : ℝ) * normSector (cartesian c w) *
      (Real.sqrt (hardShiftCartesianPrice c D) * normSector (cartesian c u)) :=
      mul_le_mul_of_nonneg_left h (by unfold normSector; positivity)
    _ = _ := by ring

theorem hardShiftReverseSlab_spectator_pairing_tendsto {μ : Measure X}
    (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D) (hDc : D ≤ c.mass)
    {u : ℝ → X → Sector 2} {w : X → Sector 3}
    (hu : ∀ t s, Measurable (fun y : X × Shell 2 => u t y.1 y.2 s))
    (hw : ∀ a, Measurable (fun y : X × Shell 3 => w y.1 y.2 a))
    (hU : ∀ t x s, MemLp (fun k => cartesian c (u t x) k s) 2 (volume : Measure (Shell 2)))
    (hW : ∀ x a, MemLp (fun k => cartesian c (w x) k a) 2 (volume : Measure (Shell 3)))
    (hs : ∀ t x k, SpinScreened k (u t x k))
    (hwlo : ∀ x k, energy k < ε → w x k = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ x k a, ‖w x k a‖ ≤ M)
    {J : X → ℝ} (hJ : ∀ t x, normSector (cartesian c (u t x)) ≤ J x)
    (hdom : Integrable (fun x => normSector (cartesian c (w x)) * J x) μ) :
    Tendsto (fun t => ∫ x, sectorInner (cartesian c (w x))
      (cartesian c (hardShiftFreeMarked c B D t (u t x))) ∂μ) (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  let K := (Fintype.card (Spins 3) : ℝ) * Real.sqrt (hardShiftCartesianPrice c D)
  let F (t : ℝ) (x : X) := sectorInner (cartesian c (w x))
    (cartesian c (hardShiftFreeMarked c B D t (u t x)))
  have hfm (t : ℝ) : Measurable (F t) := by
    have hfactor (a : Spins 3) : Measurable (fun y : X × Shell 3 =>
        conj (cartesian c (w y.1) y.2 a) *
          cartesian c (hardShiftFreeMarked c B D t (u t y.1)) y.2 a) := by
      exact (Complex.continuous_conj.measurable.comp (measurable_cartesian_joint a (hw a))).mul
        (measurable_cartesian_joint (c := c) (U := fun x => hardShiftFreeMarked c B D t (u t x)) a
          (measurable_hardShiftFreeMarked_joint c B D t (u := u t) (hu t) a))
    exact (Finset.measurable_sum _ fun a _ => hfactor a).stronglyMeasurable.integral_prod_right'.measurable
  have huse (t : ℝ) (x : X) (s : Spins 2) : Measurable (fun k => u t x k s) :=
    (hu t s).comp (measurable_const.prodMk measurable_id)
  have hwse (x : X) (a : Spins 3) : Measurable (fun k => w x k a) :=
    (hw a).comp (measurable_const.prodMk measurable_id)
  change Tendsto (fun t => ∫ x, F t x ∂μ) _ _
  conv_rhs => rw [← integral_zero X ℂ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => K * (normSector (cartesian c (w x)) * J x))
    (Eventually.of_forall fun t => (hfm t).aestronglyMeasurable) ?_ (hdom.const_mul K) ?_
  · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
    rw [← mul_assoc]
    exact (hardShiftCartesian_pairing_uniform_le c hB hsmall (hε.trans_le hD) hDc t
      (huse t x) (hU t x) (hW x) (hs t x)).trans
      (mul_le_mul_of_nonneg_left (hJ t x)
        (by unfold normSector; positivity))
  · refine ae_of_all _ fun x => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hp := hardShiftReverseSlabDualPrice_tendsto c hB hsmall hε hD (w := w x) (hwse x) (hwlo x) hM (hwbd x)
    have ht : Tendsto (fun t => hardShiftReverseSlabDualPrice c B D t (w x) * J x)
        (cocompact ℝ) (𝓝 0) := by simpa only [zero_mul] using hp.mul tendsto_const_nhds
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro t
    exact (hardShiftReverseSlab_cartesian_dual_le c hB hsmall hε hD hDc t
      (huse t x) (hwse x) (hU t x) (hW x) (hs t x) (hwlo x) hM (hwbd x)).trans
      (mul_le_mul_of_nonneg_left (hJ t x)
        (by unfold hardShiftReverseSlabDualPrice hardShiftReverseChartNorm; positivity))

end QG.Scalar.Scattering
