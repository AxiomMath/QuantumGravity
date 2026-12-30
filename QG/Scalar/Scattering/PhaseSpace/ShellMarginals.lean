import QG.Scalar.Scattering.PhaseSpace.Marginal
import QG.Scalar.Scattering.PhaseSpace.ProjectionsAE
import QG.Scalar.Scattering.Collision.Angular.IntegrableTree
import QG.Scalar.Scattering.PhaseSpace.Integrated
import QG.Scalar.Scattering.Collision.Occupation.Relabel

/-! Local domination of each conserving marginal by Euclidean volume.
This transfers almost-everywhere support and gives hard integrability for
all ordered L² labels, including arbitrary representatives. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ} {μ : Measure (Shell r × Shell s)}

private theorem right_integral_bound (G : Shell r × Shell s → ℝ)
    (hc : Continuous G) (hk : HasCompactSupport G) (hn : ∀ z, 0 ≤ G z)
    (ht : ∀ z ∈ tsupport G, massShell z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ p : Shell r,
      (∫ q : Shell s, G (p, q) * deltaApprox ε (mismatch (p, q))) ≤ C := by
  have hK : IsCompact (Prod.snd '' tsupport G) := hk.image continuous_snd
  have hsub : Prod.snd '' tsupport G ⊆ {q | massShell q} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ht z hz
  obtain ⟨ψ, hψ, hkψ, htψ, hnψ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_massShell hsub
  have htot : Continuous (total (n := s)) := by unfold total nullVec; fun_prop
  obtain ⟨D, hD, hd⟩ := delta_uniform_bound volume total htot ψ ψ.continuous hkψ
    (fun q hq => total_submersion q (htψ hq))
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hc
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * D, mul_nonneg hm hD, fun ε hε p => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd (total p) ε hε) hm)
  rw [← integral_const_mul]
  have hi := delta_integrable volume (htot.sub (continuous_const (y := total p)))
    ψ.continuous hkψ ε
  apply integral_mono_of_nonneg (Eventually.of_forall fun q => mul_nonneg (hn _) (deltaApprox_nonneg _ _))
    (hi.const_mul M)
  apply Eventually.of_forall
  intro q
  have hg : G (p,q) ≤ M * ψ q := by
    by_cases hz : (p,q) ∈ tsupport G
    · rw [show ψ q = 1 from hψ ⟨(p,q), hz, rfl⟩, mul_one]
      exact (le_abs_self _).trans (hM _)
    rw [image_eq_zero_of_notMem_tsupport hz]
    exact mul_nonneg hm (hnψ q).1
  have hδ : deltaApprox ε (mismatch (p,q)) = deltaApprox ε (total q - total p) := by
    simp only [mismatch, deltaApprox, norm_sub_rev (total p) (total q)]
  dsimp only
  rw [hδ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (deltaApprox_nonneg _ _)

theorem first_marginal (hμ : Conservation μ) (K : Set (Shell r × Shell s))
    (hk : IsCompact K) (ht : ∀ z ∈ K, massShell z.1 ∧ massShell z.2) :
    ∃ C : ℝ, (μ.restrict K).map Prod.fst ≤ ENNReal.ofReal C • volume := by
  let U := {z : Shell r × Shell s | massShell z.1 ∧ massShell z.2}
  have hu : IsOpen U := (isOpen_massShell.preimage continuous_fst).inter
    (isOpen_massShell.preimage continuous_snd)
  obtain ⟨χ, hχ, hK, hU, hn⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hk hu (fun z hz => ht z hz)
  have hi := (hμ.2 χ χ.continuous hK (fun z hz => hU hz)).1
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (hi.measure_le_integral (Eventually.of_forall fun z => (hn z).1)
      (fun z hz => (show χ z = 1 from hχ hz).ge)) ENNReal.ofReal_lt_top).ne
  let G := fun z => χ z * shellDensity z
  have hG : Continuous G := continuous_weighted χ.continuous (fun z hz => hU hz)
  have hs : HasCompactSupport (χ : Shell r × Shell s → ℝ) := hK
  have hGK : HasCompactSupport G := hs.mul_right
  have hGn : ∀ z, 0 ≤ G z := fun z => mul_nonneg (hn z).1 (shellDensity_nonneg z)
  obtain ⟨C, hC, hb⟩ := right_integral_bound G hG hGK hGn
    (fun _ hz => (hU (tsupport_mul_subset_left hz)).2)
  refine ⟨C, measure_le_of_compact_tests _ _ C hC ?_⟩
  intro f hf hfK hfn
  let F := fun z : Shell r × Shell s => f z.1 * χ z
  have hF : Continuous F := (hf.comp continuous_fst).mul χ.continuous
  have hFK : HasCompactSupport F := hs.mul_left
  obtain ⟨hiF, hlim⟩ := hμ.2 F hF hFK (fun _ hz => hU (tsupport_mul_subset_right hz))
  have hFn : 0 ≤ᵐ[μ] F := Eventually.of_forall fun z => mul_nonneg (hfn _) (hn z).1
  have hEq : (∫ p, f p ∂(μ.restrict K).map Prod.fst) = ∫ z in K, F z ∂μ := by
    rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
    apply setIntegral_congr_fun hk.isClosed.measurableSet
    intro z hz
    exact (congrArg (f z.1 * ·) (show χ z = 1 from hχ hz) |>.trans (mul_one _)).symm
  rw [hEq]
  refine (setIntegral_le_integral hiF hFn).trans (le_of_tendsto hlim ?_)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hl : IsLocallyFiniteMeasure (volume : Measure (Shell r × Shell s)) :=
    Measure.prod.instIsLocallyFiniteMeasure (μ := (volume : Measure (Shell r)))
      (ν := (volume : Measure (Shell s)))
  have hI := delta_integrable (volume : Measure (Shell r × Shell s)) continuous_mismatch
    ((hf.comp continuous_fst).mul hG) hGK.mul_left ε
  have he (z : Shell r × Shell s) :
      F z * (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 * deltaApprox ε (total z.1 - total z.2) =
        f z.1 * G z * deltaApprox ε (mismatch z) := by
    simp only [F, G, shellDensity, mismatch, mul_assoc]
  simp_rw [he]
  change Integrable (fun z : Shell r × Shell s => f z.1 * G z * deltaApprox ε (mismatch z))
    ((volume : Measure (Shell r)).prod (volume : Measure (Shell s))) at hI
  rw [show (volume : Measure (Shell r × Shell s)) =
    (volume : Measure (Shell r)).prod (volume : Measure (Shell s)) from rfl,
    integral_prod _ hI, ← integral_const_mul]
  refine integral_mono hI.integral_prod_left ((hf.integrable_of_hasCompactSupport hfK).const_mul C)
    fun p => ?_
  simp only [mul_assoc, integral_const_mul]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb ε hε p) (hfn p)

theorem local_marginals (hμ : Conservation μ) : LocalMarginals μ := by
  intro P Q hP hQ hp hq
  obtain ⟨C, hC⟩ := first_marginal hμ _ (hP.prod hQ)
    (fun z hz => ⟨hp z.1 hz.1, hq z.2 hz.2⟩)
  have hν := conservingMeasure_spec s r
  obtain ⟨D, hD⟩ := first_marginal hν _ (hQ.prod hP)
    (fun z hz => ⟨hq z.1 hz.1, hp z.2 hz.2⟩)
  refine ⟨C, D, hC, ?_⟩
  have hm := (conservation_swap_preserving hν hμ).map_eq
  rw [← hm, Measure.restrict_map measurable_swap (hQ.prod hP).isClosed.measurableSet,
    Measure.map_map measurable_fst measurable_swap] at hD
  have he : Prod.swap ⁻¹' (Q ×ˢ P) = P ×ˢ Q := by ext; exact and_comm
  rw [he] at hD
  exact hD

theorem hard_integrable (hμ : Conservation μ) (c : Constants)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v) :
    Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) μ ∧
      (∫ z, contraction (treeEntry c) (symmetrize u) (symmetrize v) z ∂μ) =
        ∫ z, contraction (treeEntry c) u v z ∂μ := by
  have hm := local_marginals hμ
  obtain ⟨hπ, hρ⟩ := ae_shell_projections hμ hm
  obtain ⟨δ, hδ, hP, hQ, _⟩ := h.2.2
  obtain ⟨_, _, hL, hR⟩ := hm P Q h.1 h.2.1
    (fun p hp => ⟨fun i => norm_pos_iff.mp (hδ.trans_le ((hP p hp).1 i)), hδ.trans_le (hP p hp).2⟩)
    (fun q hq => ⟨fun i => norm_pos_iff.mp (hδ.trans_le ((hQ q hq).1 i)), hδ.trans_le (hQ q hq).2⟩)
  exact symmetrize_integrable hμ (treeEntry_permutation c r s) u v
    (hard_contraction_integrable hμ c h hu hv (hπ.ae hu.2) (hρ.ae hv.2) hL hR)

end QG.Scalar.Scattering
