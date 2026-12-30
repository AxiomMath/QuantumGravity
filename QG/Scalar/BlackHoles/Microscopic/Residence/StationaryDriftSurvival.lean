import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMainEuler
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySparseContinuation

/-! The main-list Euler comparison and the sparse continuation on the
same normalized strict survivor probability. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw MeasureTheory
open scoped Classical ENNReal BigOperators

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open MainMassTruncation StrictHaarTree
open private sourceEdgeMatrix installed ρuniform ρuniform_pos ρuniform_trace from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private survivalSubstochastic from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
open private numerical_nonneg from QG.Scalar.BlackHoles.Microscopic.Residence.StrictFirstHitPotential
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "gate" => installed A (F := F) (identityData (initial := initial) G) E
local notation "edge" => sourceEdgeMatrix A (F := F) G E
local notation "fit" => survivalSubstochastic A root (F := F) G E

/-- The normalized Haar trace of the physical survivor equals the
numerical mass on the same retained paths at the stated visit. -/
theorem survivalEffect_trace_mean_eq_probability (N : ℕ) :
    (∫ U, (survivalEffect A root (F := F) G E N U).trace.re / (dimension d root.val : ℝ)
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) =
      stationarySurvivalProbability A root (F := F) G E N := by
  simp_rw [survivalEffect_trace_eq_prefix, stationarySurvivalProbability]
  rw [integral_finsetSum]
  · simp_rw [(T).mass_mean edge (ρuniform (dimension d root.val)) fit (ρuniform_pos _)
      (ρuniform_trace _ (dimension_pos d _))]
  · intro v _
    exact Continuous.integrable_of_hasCompactSupport
      ((T).continuous_mass edge (ρuniform (dimension d root.val)) N v) (.of_compactSpace _)

/-- Once the reference passes the physical main threshold by its full
Euler error, all main survivors come from a clipping exception or a
centered excursion on one of the two signs. -/
theorem mainSurvivalProbability_le_of_euler
    (N : ℕ) (reference : ℕ → ℝ) (drift : ℝ → ℝ)
    (hs : 0 ≤ spacing s) (hM : 0 < s.2.1) {C slope ε bmean bref θ η : ℝ}
    (hC : 0 ≤ C) (hslope : 0 ≤ slope) (hε : 0 < ε) (hbmean : 0 ≤ bmean) (hbref : 0 ≤ bref)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hprob : ∀ m, main d m → upperDebitProbability gate m s.2.1 C ≤ ENNReal.ofReal η)
    (hmeans : ∀ m, main d m →
      |-clippedMean gate m s.2.1 C / s.2.1^2 -
        length₂ s / s.2.1^2 * drift (IdleLaw.mass s m / s.2.1)| ≤ bmean)
    (href : ∀ i < N, |reference (i+1) - reference i - length₂ s / s.2.1^2 * drift (reference i)| ≤ bref)
    (hlip : ∀ i < N, ∀ m, main d m →
      |drift (IdleLaw.mass s m / s.2.1) - drift (reference i)| ≤
        slope * |IdleLaw.mass s m / s.2.1 - reference i|)
    (hcross : let step := length₂ s / s.2.1^2
      let noise := ε / s.2.1^2
      reference N + ((|IdleLaw.mass s root.val / s.2.1 - reference 0| +
        N * (step * slope * noise + (bmean + bref))) * Real.exp (N * (step * slope)) + noise) < d.x₀) :
    mainSurvivalProbability A root (F := F) G E N ≤
      (N : ℝ) * η + 2 * Real.exp ((N : ℝ) * ((C/2)^2 * θ^2/2) - θ * ε) := by
  let inc := mainInnovation A root (F := F) G E C
  let reject := mainClipEvent A root C
  let κ := (C/2)^2 * θ^2/2
  let p (v : (T).Node N) := (T).numerical edge fit N v
  let a (v : (T).Node N) := if hasRejectedEdge T reject N v then p v else 0
  let b (v : (T).Node N) := if ε ≤ innovationMax T inc N v then p v else 0
  let c (v : (T).Node N) := if ε ≤ innovationMax T (fun i u => -inc i u) N v then p v else 0
  have ha := numerical_hasRejectedEdge_le T edge fit N reject hη
    (fun i _ u => mainClipEvent_row_le A root (F := F) G E hη i u hprob)
  have hb := numerical_innovationMax_le T edge fit N inc hθ (show 0 ≤ κ by positivity) hε
    (fun i _ u => mainInnovation_row_exponential A root (F := F) G E hs hM.le hC i u θ)
  have hc := numerical_innovationMax_le T edge fit N (fun i u => -inc i u) hθ
    (show 0 ≤ κ by positivity) hε (fun i _ u => by
      simpa only [inc, κ, survivalWordProbability, mul_neg, neg_mul, neg_sq] using
        mainInnovation_row_exponential A root (F := F) G E hs hM.le hC i u (-θ))
  have hcover (v : (T).Node N) (hv : main d ((T).level N v).val) :
      hasRejectedEdge T reject N v ∨ ε ≤ innovationMax T inc N v ∨
        ε ≤ innovationMax T (fun i u => -inc i u) N v := by
    by_contra! h
    have he := mainEuler_path_le A root (F := F) G E N v reference drift hs hM hslope hε.le hbmean hbref
      hv h.1 h.2.1.le h.2.2.le hmeans href hlip
    have hlo : d.x₀ ≤ IdleLaw.mass s ((T).level N v).val / s.2.1 := (le_div_iff₀ hM).mpr hv.1
    linarith only [hlo, le_abs_self (IdleLaw.mass s ((T).level N v).val / s.2.1 - reference N), he, hcross]
  have hp0 (v : (T).Node N) : 0 ≤ p v := numerical_nonneg T edge fit N v
  have ha0 (v : (T).Node N) : 0 ≤ a v := by
    simp only [a]
    split_ifs
    · exact hp0 v
    · exact le_rfl
  have hb0 (v : (T).Node N) : 0 ≤ b v := by
    simp only [b]
    split_ifs
    · exact hp0 v
    · exact le_rfl
  have hc0 (v : (T).Node N) : 0 ≤ c v := by
    simp only [c]
    split_ifs
    · exact hp0 v
    · exact le_rfl
  calc
    _ ≤ ∑ v : (T).Node N, (a v + b v + c v) := by
      apply Finset.sum_le_sum
      intro v _
      change (if main d ((T).level N v).val then p v else 0) ≤ _
      by_cases hv : main d ((T).level N v).val
      · rw [ite_eq_left hv]
        rcases hcover v hv with h | h | h
        · simp only [a, ite_eq_left h]
          linarith only [hb0 v, hc0 v]
        · simp only [b, ite_eq_left h]
          linarith only [ha0 v, hc0 v]
        · simp only [c, ite_eq_left h]
          linarith only [ha0 v, hb0 v]
      · rw [ite_eq_right hv]
        exact add_nonneg (add_nonneg (ha0 v) (hb0 v)) (hc0 v)
    _ = (∑ v : (T).Node N, a v) + (∑ v : (T).Node N, b v) + ∑ v : (T).Node N, c v := by
      simp only [Finset.sum_add_distrib]
    _ ≤ (N : ℝ) * η + Real.exp (N * κ - θ * ε) + Real.exp (N * κ - θ * ε) :=
      add_le_add (add_le_add ha hb) hc
    _ = _ := by ring

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
