import QG.Scalar.Scattering.Shifts.HardShiftReverseJointIntegrable
import QG.Scalar.Scattering.Shifts.HardShiftReverseDualNorm

/-! A dual price tending to zero, simultaneously for every screened
Cartesian two-shell test. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private sectorDiag_ofReal' from QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

private theorem invariant_memLp_of_cartesian {c : Constants} (n : ℕ)
    {w : Sector (2+n)} (a : Spins (2+n)) (hw : Measurable (fun k => w k a))
    (hW : MemLp (fun k => cartesian c w k a) 2 (volume : Measure (Shell (2+n)))) :
    MemLp (fun k => w k a) 2 (occupationSpectralMeasure n) := by
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
  refine ⟨(hw.norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [lintegral_hardShiftCartesian_sq c n hw]
  have hfin := ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)] at hfin
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private theorem marked_pair_integrable (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass/2) (hD : 0 < D) (hDc : D ≤ c.mass) (t : ℝ)
    {u : Sector 2} {w : Sector 3}
    (hu : ∀ s, Measurable (fun k => u k s)) (hw : ∀ a, Measurable (fun k => w k a))
    (hU : ∀ s, MemLp (fun k => cartesian c u k s) 2 (volume : Measure (Shell 2)))
    (hW : ∀ a, MemLp (fun k => cartesian c w k a) 2 (volume : Measure (Shell 3)))
    (hs : ∀ k, SpinScreened k (u k)) :
    Integrable (fun k => ∑ a : Spins 3, conj (w k a) * hardShiftFreeMarked c B D t u k a)
      (occupationSpectralMeasure 1) := by
  have hfin : (∫⁻ k, hardShiftSpinSquare u k ∂occupationSpectralMeasure 0) < ⊤ := by
    rw [lintegral_hardShiftCartesian_spinSq c hu,← sectorDiag_ofReal' hU]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  apply integrable_finsetSum
  intro a _
  have hWa := invariant_memLp_of_cartesian (c := c) 1 a (hw a) (hW a)
  have hWc : MemLp (fun k => conj (w k a)) 2 (occupationSpectralMeasure 1) := by
    apply hWa.of_le_mul (Complex.continuous_conj.measurable.comp (hw a)).aestronglyMeasurable (c := 1)
    exact ae_of_all _ fun k => by simp
  exact hWc.integrable_mul (hardShiftFreeMarked_memLp c hB hsmall hD hDc hu hs hfin a t)

def hardShiftReverseSlabDualPrice (c : Constants) (B D t : ℝ) (w : Sector 3) : ℝ :=
  (((2*Real.pi)^4)⁻¹) * ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
    (2*Real.pi)^2 * hardShiftReverseChartNorm
      (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2)

theorem hardShiftReverseSlabDualPrice_tendsto (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D)
    {w : Sector 3} (hw : ∀ a, Measurable (fun k => w k a))
    (hwlo : ∀ k, energy k < ε → w k = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ k a, ‖w k a‖ ≤ M) :
    Tendsto (fun t => hardShiftReverseSlabDualPrice c B D t w) (cocompact ℝ) (𝓝 0) := by
  have hR (a : Spins 3) (i : Fin 2) (s : Spins 2) :=
    hardShiftReverseChartNorm_tendsto
      (hardShiftReverseRow_sq_tendsto_on_slab c hB hsmall hε hD i a s (hw a)
        (fun k hk => congrFun (hwlo k hk) a) hM (fun k => hwbd k a))
  have h := tendsto_finsetSum (s := Finset.univ) fun a _ =>
    tendsto_finsetSum (s := Finset.univ) fun i _ =>
      tendsto_finsetSum (s := Finset.univ) fun s _ => tendsto_const_nhds.mul (hR a i s)
      (a := (2*Real.pi)^2)
  simpa only [hardShiftReverseSlabDualPrice,mul_zero,Finset.sum_const_zero] using
    tendsto_const_nhds.mul h (a := ((2*Real.pi)^4)⁻¹)

local instance reverseSlabDualPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseSlabDualSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

set_option maxHeartbeats 1400000 in
theorem hardShiftReverseSlab_cartesian_dual_le (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D) (hDc : D ≤ c.mass) (t : ℝ)
    {u : Sector 2} {w : Sector 3}
    (hu : ∀ s, Measurable (fun k => u k s)) (hw : ∀ a, Measurable (fun k => w k a))
    (hU : ∀ s, MemLp (fun k => cartesian c u k s) 2 (volume : Measure (Shell 2)))
    (hW : ∀ a, MemLp (fun k => cartesian c w k a) 2 (volume : Measure (Shell 3)))
    (hs : ∀ k, SpinScreened k (u k))
    (hwlo : ∀ k, energy k < ε → w k = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ k a, ‖w k a‖ ≤ M) :
    ‖sectorInner (cartesian c w) (cartesian c (hardShiftFreeMarked c B D t u))‖ ≤
      hardShiftReverseSlabDualPrice c B D t w * normSector (cartesian c u) := by
  have hI : ∀ᵐ v : Space3 ∂volume, ∀ (a : Spins 3) (i : Fin 2) (s : Spins 2),
      Integrable (fun y : HardShiftOutgoingFibre × Sample =>
        conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
          (cis (t*(y.1.1-y.2.1)/c.hbar) *
            ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) * u (hardShiftIncomingPair v y.2) s)))
        (hardShiftOutgoingFibreMeasure.prod sampleMeasure) := by
    simp only [ae_all_iff]
    exact fun a i s => hardShiftReverseRow_jointIntegrable_on_slab c hB hsmall hε hD t i a s
      (hw a) (hu s) (hU s) (fun k hk => congrFun (hwlo k hk) a) hM (fun k => hwbd k a)
  obtain ⟨C,hC,hCbd⟩ := hardShiftReverseSlab_coeff_bounded c hB hsmall hε hD
  have hR (a : Spins 3) (i : Fin 2) (s : Spins 2) :
      MemLp (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2) 2
        ((volume : Measure Space3).prod sampleMeasure) := by
    have hbd (v : Space3) (o : HardShiftOutgoingFibre) (z : Sample) (he : ε ≤ o.1) :
        ‖hardShiftReverseAmplitude c B D v i a s w o z‖ ≤ C*M := by
      rw [hardShiftReverseAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hCbd _ _ _ _ _ _ he) (hwbd _ _) (norm_nonneg _) hC
    obtain ⟨G,hG,hdom⟩ := hardShiftReverseRow_slab_domination c hB hsmall hε i a s (hw a)
      (fun k hk => congrFun (hwlo k hk) a) (mul_nonneg hC hM) hbd
    exact hardShiftReverseRow_memLp_of_dominated c B D t i a s (hw a) hG (hdom.mono fun _ h => h.2)
  let F (a : Spins 3) (i : Fin 2) (s : Spins 2) (v : Space3) :=
    ∫ z : Sample, conj (hardShiftReverseRow c B D t v i a s w z) *
      u (hardShiftIncomingPair v z) s ∂sampleMeasure
  have hF (a : Spins 3) (i : Fin 2) (s : Spins 2) :=
    hardShiftReverseRow_component_dual_le c B D t i a s w (hu s) hU (hR a i s)
  rw [hardShiftReverseRow_sector_pairing c B D t hw hu
    (marked_pair_integrable c hB hsmall (hε.trans_le hD) hDc t hu hw hU hW hs) hI]
  change ‖((((2*Real.pi)^4)⁻¹ : ℝ) : ℂ) *
    (∫ v, ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2, F a i s v)‖ ≤ _
  have hsum : (∫ v, ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2, F a i s v) =
      ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2, ∫ v, F a i s v := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun s _ => (hF a i s).1)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun s _ => (hF a i s).1)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun s _ => (hF a i s).1
  rw [hsum,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  unfold hardShiftReverseSlabDualPrice
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ((2*Real.pi)^4)⁻¹ by positivity)
  simp_rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  exact (hF a i s).2

end QG.Scalar.Scattering
