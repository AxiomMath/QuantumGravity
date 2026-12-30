import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxGraphInterchange
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeReality
import Mathlib.Topology.MetricSpace.Contracting

/-! The real periodic potentials form a closed subset of the complete multiplier graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def RealModeGraph (s : ℕ) (Q : ℝ) : Set (ModeGraph Q) :=
  {a | ModeConjugateSymmetric (graphDensity s a)}

theorem realModeGraph_isClosed (s : ℕ) (Q : ℝ) : IsClosed (RealModeGraph s Q) := by
  apply IsSeqClosed.isClosed
  intro a b ha hb l
  have hcoord (m : ℤ) : Continuous (fun u : ModeGraph Q => u.val.1 m) :=
    (lp.evalCLM ℂ _ 1 m).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have h₁ := (hcoord l).tendsto b |>.comp hb
  have h₂ := (hcoord (-l)).tendsto b |>.comp hb
  obtain ⟨ns, hns, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hright⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hreflect := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hright
  have hsym : ∀ᵐ k ∂volume, ∀ n, graphDensity s (a n) (-l) (-k) = star (graphDensity s (a n) l k) :=
    ae_all_iff.mpr fun n => (ha n) l
  filter_upwards [hleft, hreflect, hsym] with k hk hk' hs
  have ht₁ : Tendsto (fun n => graphDensity s (a (ns (ms n))) l k) atTop (𝓝 (graphDensity s b l k)) :=
    tendsto_const_nhds.mul (hk.comp hms.tendsto_atTop)
  have ht₂ : Tendsto (fun n => graphDensity s (a (ns (ms n))) (-l) (-k)) atTop
      (𝓝 (graphDensity s b (-l) (-k))) := tendsto_const_nhds.mul hk'
  have ht₃ := (continuous_star.tendsto (graphDensity s b l k)).comp ht₁
  exact tendsto_nhds_unique ht₂ (ht₃.congr fun n => (hs (ns (ms n))).symm)

abbrev AuxiliaryModeGraph (Q : ℝ) := AuxiliarySlot → ModeGraph Q

def RealAuxiliaryModeGraph (s : ℕ) (Q : ℝ) : Set (AuxiliaryModeGraph Q) :=
  {a | ∀ j, a j ∈ RealModeGraph s Q}

theorem realAuxiliaryModeGraph_isClosed (s : ℕ) (Q : ℝ) : IsClosed (RealAuxiliaryModeGraph s Q) := by
  change IsClosed {a : AuxiliaryModeGraph Q | ∀ j, a j ∈ RealModeGraph s Q}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => (realModeGraph_isClosed s Q).preimage (continuous_apply j)

set_option maxHeartbeats 1000000 in
theorem auxPrice_realAuxiliaryModeGraph {s : ℕ} {Q δ : ℝ} {a : AuxiliaryModeGraph Q}
    (ha : a ∈ RealAuxiliaryModeGraph s Q) (h : ‖a‖ ≤ δ / 7) :
    auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (a j))) δ := by
  apply auxPrice_reconstructedAux (fun j => graphDensity_aestronglyMeasurable s (a j)) ha
  intro j
  refine (auxModeCost_graphDensity_le s (a j)).trans ?_
  have hj : ‖a j‖ ≤ δ / 7 := (norm_le_pi_norm a j).trans h
  have h7 : ENNReal.ofReal (7 : ℝ) = 7 := by norm_num
  rw [← ofReal_norm, ← h7, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem zero_mem_realAuxiliaryModeGraph (s : ℕ) (Q : ℝ) :
    (0 : AuxiliaryModeGraph Q) ∈ RealAuxiliaryModeGraph s Q := by
  intro j l
  have hzero (m : ℤ) : graphDensity s (0 : ModeGraph Q) m =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure Space3)] with k hk
    change ((auxModeWeight s m k : ℂ)⁻¹) * (0 : Lp ℂ 1 (volume : Measure Space3)) k = 0
    rw [hk, Pi.zero_apply, mul_zero]
  have hreflect := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae (hzero (-l))
  change ∀ᵐ k ∂volume, graphDensity s (0 : ModeGraph Q) (-l) (-k) =
    star (graphDensity s (0 : ModeGraph Q) l k)
  filter_upwards [hzero l, hreflect] with k hk hk'
  change graphDensity s (0 : ModeGraph Q) (-l) (-k) = 0 at hk'
  rw [hk, hk', Pi.zero_apply, star_zero]

set_option maxHeartbeats 1000000 in
/-- A map with the real invariance and uniform contraction estimates has
a unique fixed point on the closed ball, and its trace has canonical price. -/
theorem exists_pricedFixedPoint {s : ℕ} {Q ρ : ℝ} (T : AuxiliaryModeGraph Q → AuxiliaryModeGraph Q)
    (hρ : 0 ≤ ρ) {q : NNReal} (hq : q < 1)
    (hreal : ∀ a ∈ RealAuxiliaryModeGraph s Q, ‖a‖ ≤ ρ → T a ∈ RealAuxiliaryModeGraph s Q)
    (h0 : ‖T 0‖ ≤ (1 - (q : ℝ)) * ρ)
    (hLip : ∀ a ∈ RealAuxiliaryModeGraph s Q, ∀ b ∈ RealAuxiliaryModeGraph s Q,
      ‖a‖ ≤ ρ → ‖b‖ ≤ ρ → ‖T a - T b‖ ≤ (q : ℝ) * ‖a - b‖) :
    ∃ a ∈ RealAuxiliaryModeGraph s Q, ‖a‖ ≤ ρ ∧ T a = a ∧
      auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (a j))) (7 * ρ) ∧
      ∀ b ∈ RealAuxiliaryModeGraph s Q, ‖b‖ ≤ ρ → T b = b → b = a := by
  let U := RealAuxiliaryModeGraph s Q ∩ Metric.closedBall (0 : AuxiliaryModeGraph Q) ρ
  have hU : IsComplete U := ((realAuxiliaryModeGraph_isClosed s Q).inter Metric.isClosed_closedBall).isComplete
  have hz : (0 : AuxiliaryModeGraph Q) ∈ U :=
    ⟨zero_mem_realAuxiliaryModeGraph s Q, by simp [hρ]⟩
  have hmem {a : AuxiliaryModeGraph Q} (ha : a ∈ U) : ‖a‖ ≤ ρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha.2
  have hmap : MapsTo T U U := by
    intro a ha
    refine ⟨hreal a ha.1 (hmem ha), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := hLip a ha.1 0 hz.1 (hmem ha) (hmem hz)
    rw [sub_zero] at h
    calc
      ‖T a‖ ≤ ‖T 0‖ + ‖T a - T 0‖ := norm_le_insert' _ _
      _ ≤ (1 - (q : ℝ)) * ρ + (q : ℝ) * ‖a‖ := add_le_add h0 h
      _ ≤ (1 - (q : ℝ)) * ρ + (q : ℝ) * ρ := by gcongr; exact hmem ha
      _ = ρ := by ring
  have hcontract : ContractingWith q (hmap.restrict T U U) := by
    refine ⟨hq, (lipschitzWith_iff_dist_le_mul).mpr fun a b => ?_⟩
    change dist (T a.val) (T b.val) ≤ (q : ℝ) * dist a.val b.val
    simp only [dist_eq_norm]
    exact hLip a.val a.property.1 b.val b.property.1 (hmem a.property) (hmem b.property)
  obtain ⟨a, ha, hfix, _, _⟩ := hcontract.exists_fixedPoint' hU hmap hz (edist_ne_top _ _)
  refine ⟨a, ha.1, hmem ha, hfix.eq, auxPrice_realAuxiliaryModeGraph ha.1 (by linarith [hmem ha]), ?_⟩
  intro b hb hbNorm hbfix
  have h := hLip b hb a ha.1 hbNorm (hmem ha)
  rw [hbfix, hfix.eq] at h
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  by_contra hne
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_le_of_gt (mul_lt_of_lt_one_left hpos hq')) h

end QG.Scalar.Geometry.AuxiliaryPrice
