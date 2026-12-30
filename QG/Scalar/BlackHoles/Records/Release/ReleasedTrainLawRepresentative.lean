import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainLawLp
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A separable Borel L² family has a fibrewise representative that is
jointly Borel, even when no measure is fixed on the parameter space. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace QG.Scalar.Records

set_option maxHeartbeats 1500000 in
theorem releaseKernel_exists_jointRepresentative {Z X E : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure X} [SecondCountableTopology (Lp E 2 ν)]
    {u : Z → Lp E 2 ν} (hu : @Measurable Z (Lp E 2 ν) _ (borel _) u) :
    ∃ g : Z → X → E, Measurable (Function.uncurry g) ∧ ∀ z, g z =ᵐ[ν] u z := by
  classical
  let : MeasurableSpace ↥(Lp E 2 ν) := borel _
  let : BorelSpace ↥(Lp E 2 ν) := ⟨rfl⟩
  obtain ⟨a, ha⟩ := exists_dense_seq ↥(Lp E 2 ν)
  let η (n : ℕ) : ℝ := (1 / 2) ^ n
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hηmono : Antitone η := pow_right_anti₀ (by norm_num) (by norm_num)
  have hSum : ∑' n, ENNReal.ofReal (2 * η n) ≠ (∞ : ℝ≥0∞) := by
    apply Summable.tsum_ofReal_ne_top
    exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left 2
  have hSelect (n : ℕ) (z : Z) : ∃ j, dist (a j) (u z) < η n := by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (ha (u z)) (η n) (hη n)
    exact ⟨j, by simpa only [dist_comm] using hj⟩
  let J (n : ℕ) (z : Z) := Nat.find (hSelect n z)
  have hJ (n : ℕ) : Measurable (J n) := by
    apply measurable_to_countable'
    intro j
    have hDist (k : ℕ) : MeasurableSet {z | dist (a k) (u z) < η n} :=
      measurableSet_lt (measurable_const.dist hu) measurable_const
    have he : (J n ⁻¹' {j}) = {z | dist (a j) (u z) < η n} ∩
        ⋂ k : Fin j, {z | dist (a k) (u z) < η n}ᶜ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, J, Nat.find_eq_iff, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, Fin.forall_iff, mem_compl_iff]
    rw [he]
    exact (hDist j).inter (MeasurableSet.iInter fun k => (hDist k).compl)
  let f (n : ℕ) (z : Z) (k : X) : E := a (J n z) k
  have hf (n : ℕ) : Measurable (Function.uncurry (f n)) := by
    have hEval : Measurable (fun p : ℕ × X => a p.1 p.2) :=
      measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (a j)).measurable
    exact hEval.comp (((hJ n).comp measurable_fst).prodMk measurable_snd)
  let g (z : Z) (k : X) : E := limUnder atTop (fun n => f n z k)
  have hg : Measurable (Function.uncurry g) :=
    (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable) (l := atTop)).measurable
  refine ⟨g, hg, fun z => ?_⟩
  have hf₂ (n : ℕ) : MemLp (f n z) 2 ν := Lp.memLp (a (J n z))
  have hC (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm (f n z - f m z) 2 ν < ENNReal.ofReal (2 * η N) := by
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub (a (J n z)) (a (J m z))), ← Lp.enorm_def, ← ofReal_norm]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (hη N))).mpr
    rw [← dist_eq_norm, two_mul]
    have hn' : dist (a (J n z)) (u z) < η n := Nat.find_spec (hSelect n z)
    have hm' : dist (a (J m z)) (u z) < η m := Nat.find_spec (hSelect m z)
    rw [dist_comm] at hm'
    exact (dist_triangle (a (J n z)) (u z) (a (J m z))).trans_lt
      (add_lt_add (hn'.trans_le (hηmono hn)) (hm'.trans_le (hηmono hm)))
  have hLim : ∀ᵐ k ∂ν, Tendsto (fun n => f n z k) atTop (𝓝 (g z k)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hf₂ n).aestronglyMeasurable)
      (by norm_num : 1 ≤ (2 : ℝ≥0∞)) hSum hC] with k hk
    obtain ⟨v, hv⟩ := hk
    simpa only [g, hv.limUnder_eq] using hv
  have hConv := Lp.cauchy_tendsto_of_tendsto (fun n => (hf₂ n).aestronglyMeasurable) (g z) hSum hC hLim
  have hg₂ := Lp.memLp_of_cauchy_tendsto (by norm_num : 1 ≤ (2 : ℝ≥0∞)) hf₂ (g z) hConv
  have hConvLp : Tendsto (fun n => a (J n z)) atTop (𝓝 (hg₂.toLp (g z))) := by
    have hToLp (n : ℕ) : (hf₂ n).toLp (f n z) = a (J n z) := Lp.toLp_coeFn _ _
    simpa only [hToLp] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf₂ _ hg₂).mpr hConv
  have hConvU : Tendsto (fun n => a (J n z)) atTop (𝓝 (u z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hη₀ : Tendsto η atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Nat.find_spec (hSelect n z)).le) hη₀
  rw [← tendsto_nhds_unique hConvLp hConvU]
  exact (hg₂.coeFn_toLp).symm

end QG.Scalar.Records
