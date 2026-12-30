import QG.Cutoffs.TrialError
import QG.Cutoffs.TwoCutoffs
import QG.Cutoffs.RadialData

/-! Relative phase at the original count threshold. An admissible
reference cutoff per site can be compared to every level using
either the full minimizing projections or the stored vacua. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {r : Regulator c} {S : Schedule r.series}
    {m : Site → ℕ × Wall} {bg bs : ℕ}

/-- The reference may depend on the actual site but is fixed before
choosing the degree and strength to be compared. -/
def Admissible (r : Regulator c) (m : Site → ℕ × Wall) : Prop :=
  ∀ a, Even (m a).1 ∧ r.series.threshold a.g a.s ≤ (m a).1

theorem anchored {E : Site → Type} [∀ a, PseudoMetricSpace (E a)]
    (Y : ∀ a, Level → E a) (hm : Admissible r m)
    (hy : ∀ a, Tendsto (fun i => Y a (some i)) (degreeTail a r.series) (𝓝 (Y a none))) :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (Y (ScalarModel.site i) (actualLevel i)) (Y (ScalarModel.site i) (some (m (ScalarModel.site i)))))
      (Setting.removal bg bs r.series.threshold) (𝓝 0) ↔
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (Y (ScalarModel.site i) (actualLevel i)) (Y (ScalarModel.site i) none))
      (Setting.removal bg bs r.series.threshold) (𝓝 0) := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,
    Setting.eventually_removal]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    refine ⟨N,fun i hg hs => ?_⟩
    let a := site i
    let _ := degreeNonempty a r.series
    have hlim : dist (Y a none) (Y a (some (m a))) ≤ ε/3 := by
      refine le_of_tendsto ((hy a).dist tendsto_const_nhds) ?_
      exact degreeEventually.mpr ⟨0,fun d _ hd hi t =>
        (hN {i with degree := d, even := hd, later := hi, wall := t} hg hs).le⟩
    refine (dist_triangle _ (Y a (some (m a))) _).trans_lt ?_
    rw [dist_comm (Y a (some (m a))) (Y a none)]
    exact (add_le_add (hN i hg hs).le hlim).trans_lt (by linarith)
  · intro h ε hε
    obtain ⟨N,hN⟩ := h (ε/2) (half_pos hε)
    refine ⟨N,fun i hg hs => ?_⟩
    let a := site i
    let k : Setting bg bs r.series.threshold :=
      {i with degree := (m a).1, wall := (m a).2, even := (hm a).1, later := (hm a).2}
    apply (dist_triangle _ (Y a none) _).trans_lt
    rw [dist_comm (Y a none)]
    exact (add_lt_add (hN i hg hs) (hN k hg hs)).trans_eq (add_halves _)

namespace TrialFamily

variable (F : TrialFamily r S) (hm : Admissible r m)
include F hm

theorem paired :
    ∀ᶠ i in Setting.removal bg bs r.series.threshold,
      let a := site i
      let A := r.law a (actualLevel i)
      let B := r.law a (some (m a))
      (Trial A (F.ref a) (F.kappa a) (F.delta a) ∧ Oriented A.dyn (F.ref a)) ∧
      (Trial B (F.ref a) (F.kappa a) (F.delta a) ∧ Oriented B.dyn (F.ref a)) := by
  let j := max 1 (max bg bs)
  refine Setting.eventually_removal.mpr ⟨j,fun i hg hs => ?_⟩
  have hi := (le_min hg hs).trans (S.covers i.g i.s i.g_pos i.s_pos)
  have hcut : S.cut (max (S.index i.g i.s) j) = r.series.threshold i.g i.s := by
    rw [max_eq_left hi,S.threshold _ _ i.g_pos i.s_pos]
  have h := F.finite (ScalarModel.site i) j (le_max_left _ _) (settingBox i)
  exact ⟨h _ i.even (hcut.le.trans i.later) _,
    h _ (hm (ScalarModel.site i)).1 (hcut.le.trans (hm (ScalarModel.site i)).2) _⟩

theorem phaseIff :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (r.law (ScalarModel.site i) (actualLevel i)).dyn.S.vacuum
        (r.law (ScalarModel.site i) (some (m (ScalarModel.site i)))).dyn.S.vacuum)
      (Setting.removal bg bs r.series.threshold) (𝓝 0) ↔
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (groundProjection (r.law (ScalarModel.site i) (actualLevel i)).dyn)
        (groundProjection (r.law (ScalarModel.site i) (some (m (ScalarModel.site i)))).dyn))
      (Setting.removal bg bs r.series.threshold) (𝓝 0) := by
  constructor
  · intro hv
    have h := hv.const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
    filter_upwards [F.paired hm] with i hi
    exact projectionDistance hi.1.1.simple hi.2.1.simple
  · intro hp
    have h := hp.const_mul 4
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
    filter_upwards [F.paired hm] with i hi
    obtain ⟨⟨hA,oA⟩,hB,oB⟩ := hi
    rw [oA hA.projectionNe,oB hB.projectionNe]
    apply (normalizedDistance hA.projectionBound hB.projectionNe).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [dist_eq_norm,dist_eq_norm,← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ (F.ref (ScalarModel.site i))).trans_eq (by rw [hA.unit,mul_one])

/-- A single old-ground residual, divided by the actual site gap
parameter, suffices even if there is no common gap as counts grow. -/
theorem phaseOfAction {δ : Setting bg bs r.series.threshold → ℝ}
    (hδ : Tendsto δ (Setting.removal bg bs r.series.threshold) (𝓝 0))
    (check : ∀ᶠ i in Setting.removal bg bs r.series.threshold,
      let a := site i
      let A := r.law a (actualLevel i)
      let B := r.law a (some (m a))
      ∃ y, Graph A.raw B.dyn.S.vacuum y ∧ ‖y - B.bottom • B.dyn.S.vacuum‖ ≤ F.delta a * δ i) :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (r.law (ScalarModel.site i) (actualLevel i)).dyn.S.vacuum
        (r.law (ScalarModel.site i) (some (m (ScalarModel.site i)))).dyn.S.vacuum)
      (Setting.removal bg bs r.series.threshold) (𝓝 0) := by
  have h := hδ.const_mul 7
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [F.paired hm,check] with i hi hc
  obtain ⟨⟨hA,oA⟩,hB,oB⟩ := hi
  obtain ⟨y,hg,hy⟩ := hc
  apply le_of_mul_le_mul_left _ hA.gap
  exact (hA.changeOfLaw oA hB oB hg).2.1.trans
    ((mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 7)).trans_eq (mul_left_comm _ _ _))

end TrialFamily

variable {p : Plan c}

theorem RadialData.phaseCriterion (I : RadialData p) (hm : Admissible I.regulator m) :
    Tendsto (fun i : Setting bg bs p.series.threshold =>
      dist (I.regulator.law (ScalarModel.site i) (actualLevel i)).dyn.S.vacuum
        (I.regulator.law (ScalarModel.site i) (some (m (ScalarModel.site i)))).dyn.S.vacuum)
      (Setting.removal bg bs p.series.threshold) (𝓝 0) ↔
    Tendsto (fun i : Setting bg bs p.series.threshold =>
      dist (groundProjection (I.regulator.law (ScalarModel.site i) (actualLevel i)).dyn)
        (groundProjection (I.regulator.law (ScalarModel.site i) none).dyn))
      (Setting.removal bg bs p.series.threshold) (𝓝 0) :=
  (I.trials.phaseIff hm).trans (anchored
    (E := fun a => Op (p.H a)) (fun a l => groundProjection (I.regulator.law a l).dyn)
    hm I.normProjection)

end QG.Cutoffs
