import QG.Scalar.Laboratory.Paths.PathEnergy
import QG.Scalar.Laboratory.Paths.PathLoads
import QG.Scalar.Laboratory.Resets.PathReset
import QG.Scalar.Laboratory.Paths.PathTrials

/-! The physical gate limit and the local conclusion of Theorem 7. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Paths
open private PathTrials.err_mono PathTrials.err_channel from QG.Scalar.Laboratory.Paths.PathTrials

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

/-- A physical comparison and the actual reading price give the complete
signed trial, including its terminal field marginal and unconditional score. -/
theorem gateAt_of_comparison_and_readingCost {s : Canonical.Paths.Stored w R L}
    {Y : Hilbert} (ports : Split Out s.H Y) (actual ideal : Pull Input Y)
    {h : Path → Test} {b τ B ε : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 < ε) (hphase : delta x l r ≠ 0)
    (physical : PathTrials.FlightLaw ports actual h (τ / L + b))
    (compare : PathTrials.TargetLaw ports ideal τ)
    (complete : ErrorLE actual ideal
      (ε / (1 + ‖witness x l r (Real.pi * c.hbar / |delta x l r|)‖)))
    (reading : Canonical.Paths.readingCost s h (τ / L + b) B) :
    Canonical.Paths.GateAt s h b τ B ε := by
  let W := ‖witness x l r (Real.pi * c.hbar / |delta x l r|)‖
  have hW : 0 ≤ W := norm_nonneg _
  have hdenom : 0 < 1 + W := by positivity
  have hδ : 0 ≤ ε / (1 + W) := div_nonneg hε.le hdenom.le
  have hδε : ε / (1 + W) ≤ ε :=
    (div_le_iff₀ hdenom).2 (by nlinarith)
  have hscore : W * (ε / (1 + W)) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hdenom).2 (by linarith)
  refine ⟨Y, ports, actual, ideal, physical, compare, PathTrials.err_mono complete hδε, reading,
    ?_, PathTrials.reached_field (PathTrials.err_channel complete) physical reading (mul_nonneg hB hL)⟩
  intro hτ
  subst τ
  exact (PathTrials.score_of_comparison hphase hδ compare complete).trans hscore

/-- One stored family and one budget for the original prefixes and signed
reading costs suffice with arbitrary-accuracy physical comparisons. -/
theorem gateLimit_of_comparison_and_prices
    (S : ∀ d > (8 : ℝ), Canonical.Paths.Stored w R d)
    (hphase : delta x l r ≠ 0)
    (prices : ∀ sizes h b, ErrorClass sizes h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
        let s := S (sizes n) p
        Canonical.Gate.PrefixCost s (h n) B ∧ ∀ τ : ℝ, |τ| ≤ T →
          Canonical.Paths.readingCost s (h n) (τ / sizes n + b n) B)
    (comparisons : ∀ sizes h b, ErrorClass sizes h b → ∀ T > (0 : ℝ),
      ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (τ : ℝ), |τ| ≤ T →
        let s := S (sizes n) p
        ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
          PathTrials.FlightLaw ports actual.pull (h n) (τ / sizes n + b n) ∧
          PathTrials.TargetLaw ports ideal.pull τ ∧ ErrorLE actual.pull ideal.pull η) :
    Canonical.Gate.GateLimit w R := by
  refine ⟨S, ?_⟩
  intro sizes h b hErr T hT
  obtain ⟨B, hB, hprice⟩ := prices sizes h b hErr T hT
  refine ⟨B, hB, ?_⟩
  intro ε hε
  let η := ε / (1 + ‖witness x l r (Real.pi * c.hbar / |delta x l r|)‖)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hprice, comparisons sizes h b hErr T hT η hη] with n hcost hcompare
  intro p
  refine ⟨(hcost p).1, ?_⟩
  intro τ hτ
  obtain ⟨Y, ports, actual, ideal, physical, compare, complete⟩ := hcompare p τ hτ
  exact gateAt_of_comparison_and_readingCost ports actual.pull ideal.pull
    (le_of_lt ((by norm_num : (0 : ℝ) < 8).trans p)) hB.le hε hphase
    physical compare complete ((hcost p).2 τ hτ)

/-- The exact local conclusion uses the calibration at the physical Newton
constant and the physical gate limit for every reset of every small layout. -/
theorem entanglement_of_gateLimits
    (cal : MeasuredG w c.G ∧ Canonical.signedTensor w)
    (gates : ∀ l : Layout, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ R : Reset l r c, Canonical.Gate.GateLimit w R) :
    Canonical.Entanglement w c.G := by
  refine ⟨cal.1, cal.2, 1, one_pos, fun l => ?_⟩
  have hcross := path_cross_pos l
  have hexp := path_delta_quartic_expansion x l
  refine ⟨path_cross_eq_distanceCombination l, hcross, hexp, ?_⟩
  filter_upwards [eventually_smallLoads x l one_pos, self_mem_nhdsWithin, gates l,
    path_delta_eventually_neg x l c.gravity hcross hexp] with r hload hr hgate hneg
  exact ⟨hload, hneg, pathReset_nonempty c l (ne_of_gt hr), hgate,
    path_witness_noSeparableGain x l r _⟩

end QG.Scalar.Laboratory
