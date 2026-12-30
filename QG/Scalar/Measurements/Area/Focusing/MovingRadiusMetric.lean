import QG.Canonical.Stations
import QG.Canonical.RecoverMetric
import QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.Dirichlet.SolvedCurve

/-! The reconstructed regular wait supplies global bounds on the signed radial speed. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.Canonical.RegularSlices
open QG.Canonical.BH.RegularFlow QG.Canonical.SmallBranch
open QG.Scalar.Geometry.Dirichlet QG.Geometry
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Laboratory

private abbrev SpatialBCF := Space3 →ᵇ ℝ

private def fieldBCF : ScalarCompletion 2 →L[ℝ] SpatialBCF := scalarDerivativeBCF [] (by simp)

private theorem fieldBCF_tendsto (u : ScalarCompletion 2) :
    Tendsto (fieldBCF u : Space3 → ℝ) (Bornology.cobounded Space3) (𝓝 0) := by
  rw [Metric.cobounded_eq_cocompact]
  suffices fieldBCF u ∈ range (ZeroAtInftyContinuousMap.toBCF (α := Space3) (β := ℝ)) by
    obtain ⟨f,hf⟩ := this
    rw [← hf]
    exact zero_at_infty f
  refine (dense_scalar 2).induction_on u
    (ZeroAtInftyContinuousMap.isClosed_range_toBCF.preimage fieldBCF.continuous) ?_
  intro f
  refine ⟨f.toZeroAtInfty, ?_⟩
  ext x
  change f x = scalarDerivativeBCF [] (by simp) (includeScalar 2 f) x
  rw [scalarDerivativeBCF_test]
  exact congrFun (testDerivatives_apply [] f) x

private theorem compact_BCF_tails {L : Set SpatialBCF} (hL : IsCompact L)
    (htail : ∀ f ∈ L, Tendsto (f : Space3 → ℝ) (Bornology.cobounded Space3) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x : Space3, M ≤ ‖x‖ → ∀ f ∈ L, ‖f x‖ ≤ ε := by
  let U (f : L) := Metric.ball (f : SpatialBCF) (ε/2)
  have hcov : L ⊆ ⋃ f : L, U f := fun f hf =>
    mem_iUnion.mpr ⟨⟨f,hf⟩, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨F,hF⟩ := hL.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  have hv : ∀ᶠ x : Space3 in Bornology.cobounded Space3, ∀ f ∈ F, ‖(f : SpatialBCF) x‖ < ε/2 := by
    rw [eventually_all_finset]
    intro f _
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp (htail f f.property) (ε/2) (half_pos hε)
  have h : ∀ᶠ x : Space3 in Bornology.cobounded Space3, ∀ f ∈ L, ‖f x‖ ≤ ε := by
    filter_upwards [hv] with x hx f hf
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hF hf)
    obtain ⟨hvF,hv⟩ := mem_iUnion.mp hv
    have hdist : ‖f-v.val‖ < ε/2 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hv
    have he := (f-v.val).norm_coe_le_norm x
    change ‖f x - v.val x‖ ≤ ‖f-v.val‖ at he
    have hn : ‖f x‖ ≤ ‖f x-v.val x‖ + ‖v.val x‖ := by simpa only [sub_add_cancel] using norm_add_le (f x-v.val x) (v.val x)
    linarith only [hn,he,hdist,hx v hvF]
  obtain ⟨M,_,hM⟩ := Filter.atTop_basis.cobounded_of_norm.eventually_iff.mp h
  exact ⟨M,hM⟩

private theorem strongAux_path {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {I : Set ℝ} {f : ℝ → Amp}
    (hY : ContinuousOn (fun s => coordinates 2 (f s)) I)
    (hf : ∀ s ∈ I, inBall e.radius (f s) ∧ SmoothEnergy (f s)) :
    ∃ P : I → Auxiliary 2, Continuous P ∧ ∀ s : I, realizeAux (P s) = e.lift (f s) := by
  have hp (s : I) : ∃ p : Auxiliary 2, realizeAux p = e.lift (f s) ∧
      strongCoordinates p = auxCoordinates (e.lift (f s)) := by
    have h := (e.constrained _ (hf s s.property).1 (hf s s.property).2).1
    have ha := e.stationaryBranch.chosen _ (hf s s.property).1 (hf s s.property).2
    obtain ⟨p,hp,hp',_⟩ :=
      exists_auxiliary_of_smooth _ (fun f hf => (h.regular f hf).1) h.dirichlet ha.1
    exact ⟨p,hp,hp'⟩
  choose P hP hcoords using hp
  refine ⟨P, ?_, hP⟩
  obtain ⟨A,hA,haux⟩ := e.stationaryBranch.continuous
  have hleft : Continuous (fun s : I => strongCoordinates (P s)) := by
    have hmaps : MapsTo (fun s => coordinates 2 (f s)) I
        (coordinates 2 '' {y | inBall e.radius y ∧ SmoothEnergy y}) :=
      fun s hs => ⟨f s,hf s hs,rfl⟩
    have hc := continuousOn_iff_continuous_domRestrict.mp (hA.comp hY hmaps)
    exact hc.congr (fun s => (haux _ (hf s s.property).1 (hf s s.property).2).trans (hcoords s).symm)
  obtain ⟨C,hC,hCbound⟩ := norm_le_sum_strongCoordinates
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun v : I => C * ∑ q, ‖strongCoordinates (P v) q -
      strongCoordinates (P s) q‖) (𝓝 s) (𝓝 0) := by
    have hcont : Continuous (fun v : I => C * ∑ q, ‖strongCoordinates (P v) q -
        strongCoordinates (P s) q‖) := continuous_const.mul (continuous_finsetSum _ fun q _ =>
      ((continuous_apply q |>.comp hleft).sub continuous_const).norm)
    simpa using hcont.continuousAt (x := s).tendsto
  exact squeeze_zero (fun _ => norm_nonneg _) (fun v => by
    simpa only [map_sub, Pi.sub_apply] using hCbound (P v - P s)) ht

private abbrev spatial (c : Constants) (lift : Amp → Aux) (f : ℝ → Amp) (q : ScalarModel.Four) :=
  spatialMetric c (f q.1) (lift (f q.1)) q.2
private abbrev lapse (lift : Amp → Aux) (f : ℝ → Amp) (q : ScalarModel.Four) :=
  1 + (lift (f q.1)).2.1 q.2
private abbrev shift (lift : Amp → Aux) (f : ℝ → Amp) (q : ScalarModel.Four) :=
  (lift (f q.1)).2.2 2 q.2

/-- Decay and compactness of the canonically reconstructed fields give
a common lower bound on the radial spatial diagonal, plus lapse and shift
upper bounds. No small-data comparison with an independently selected flow is used. -/
theorem compactWait_radial_ADM_bounds {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {I : Set ℝ} {f : ℝ → Amp} (hI : IsCompact I)
    (hY : ContinuousOn (fun s => coordinates 2 (f s)) I)
    (hf : ∀ s ∈ I, inBall e.radius (f s) ∧ SmoothEnergy (f s))
    (hsmooth : SmoothFields e.lift f I) :
    ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ I, ∀ r : Space3,
      κ ≤ spatial c e.lift f (s,r) 2 2 ∧
      |lapse e.lift f (s,r)| ≤ C ∧ |shift e.lift f (s,r)| ≤ C := by
  obtain ⟨P,hP,hPreal⟩ := strongAux_path e hY hf
  let PC (s : I) := positionInput (tt 2 2) (coordinates 2 (f s))
  have hPC : Continuous PC := (positionInput (tt 2 2)).continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp hY)
  let H (s : I) : SpatialBCF := fieldBCF (P s).1.1 + c.kappa • fieldBCF (PC s)
  let N (s : I) : SpatialBCF := fieldBCF (P s).2.1
  let V (s : I) : SpatialBCF := fieldBCF (slot (true,some 2) (P s))
  have hH : Continuous H := (fieldBCF.continuous.comp hP.fst.fst).add
    ((fieldBCF.continuous.comp hPC).const_smul c.kappa)
  have hN : Continuous N := fieldBCF.continuous.comp hP.snd.fst
  have hV : Continuous V := fieldBCF.continuous.comp ((vectorComponent 2).continuous.comp hP.snd.snd)
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  have hH' (s : I) (r : Space3) : spatial c e.lift f (s,r) 2 2 = 1 + H s r := by
    rw [show spatial c e.lift f (s,r) 2 2 =
      (1 + (e.lift (f s)).1.1 r) * kr 2 2 + c.kappa * position (f s) (tt 2 2) r from rfl]
    have hh : fieldBCF (PC s) r = position (f s) (tt 2 2) r :=
      positionInput_apply (hf s s.property).2 _ _
    have ha : fieldBCF (P s).1.1 r = (e.lift (f s)).1.1 r :=
      congrArg (fun a : Aux => a.1.1 r) (hPreal s)
    have hkr : kr 2 2 = 1 := by simp [kr]
    simp only [H, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, hh, ha, hkr, mul_one]
    ring
  have hN' (s : I) (r : Space3) : lapse e.lift f (s,r) = 1 + N s r := by
    exact congrArg (fun a : Aux => 1 + a.2.1 r) (hPreal s).symm
  have hV' (s : I) (r : Space3) : shift e.lift f (s,r) = V s r := by
    exact congrArg (fun a : Aux => a.2.2 2 r) (hPreal s).symm
  obtain ⟨M,hM⟩ := compact_BCF_tails (isCompact_range hH) (fun k hk => by
    obtain ⟨s,rfl⟩ := hk
    change Tendsto (fun x => H s x) (Bornology.cobounded Space3) (𝓝 0)
    have h := (fieldBCF_tendsto ((P s).1.1)).add ((fieldBCF_tendsto (PC s)).const_mul c.kappa)
    simpa only [H, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, mul_zero, add_zero] using h) (by norm_num : (0 : ℝ) < 1/2)
  have hMd (s : I) (r : Space3) (hr : M ≤ ‖r‖) :
      (1/2 : ℝ) ≤ spatial c e.lift f (s,r) 2 2 := by
    rw [hH']
    have h := hM r hr (H s) (mem_range_self s)
    rw [Real.norm_eq_abs, abs_le] at h
    linarith only [h.1]
  have hsc : ContinuousOn (fun q : ScalarModel.Four => spatial c e.lift f q 2 2) (I ×ˢ univ) := by
    change ContinuousOn (fun q : ScalarModel.Four => (1+(e.lift (f q.1)).1.1 q.2) * kr 2 2 +
      c.kappa * position (f q.1) (tt 2 2) q.2) _
    exact (((continuousOn_const.add hsmooth.conformal.continuousOn).mul continuousOn_const).add
      (continuousOn_const.mul (hsmooth.position (tt 2 2)).continuousOn))
  have hpos (q : ScalarModel.Four) (hq : q ∈ I ×ˢ (univ : Set Space3)) :
      0 < spatial c e.lift f q 2 2 :=
    ((e.constrained _ (hf q.1 hq.1).1 (hf q.1 hq.1).2).1.margins q.2).1.diag_pos
  have hc : IsCompact (I ×ˢ Metric.closedBall (0 : Space3) (max M 0)) :=
    hI.prod (isCompact_closedBall _ _)
  let Q := insert (1/2 : ℝ)
    ((fun q : ScalarModel.Four => spatial c e.lift f q 2 2) '' (I ×ˢ Metric.closedBall (0 : Space3) (max M 0)))
  obtain ⟨κ,hκmem,hκle⟩ := ((hc.image_of_continuousOn (hsc.mono (prod_mono_right (subset_univ _)))).insert
    (1/2 : ℝ)).exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  have hκ : 0 < κ := by
    rcases mem_insert_iff.mp hκmem with h | ⟨q,hq,rfl⟩
    · rw [h]; norm_num
    · exact hpos q ⟨hq.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_range hN.norm).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_range hV.norm).bddAbove
  let C : ℝ := 1 + max B 0 + max D 0
  refine ⟨κ,hκ,C,by dsimp [C]; positivity, fun s hs r => ?_⟩
  let u : I := ⟨s,hs⟩
  have hk : κ ≤ spatial c e.lift f (s,r) 2 2 := by
    by_cases h : r ∈ Metric.closedBall (0 : Space3) (max M 0)
    · exact hκle (mem_insert_of_mem _ (mem_image_of_mem _ ⟨hs,h⟩))
    · refine (hκle (mem_insert _ _)).trans (hMd u r ?_)
      have h' : max M 0 < ‖r‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
      exact (le_max_left _ _).trans h'.le
  have hnb := ((N u).norm_coe_le_norm r).trans (hB (mem_range_self u))
  have hvb := ((V u).norm_coe_le_norm r).trans (hD (mem_range_self u))
  refine ⟨hk, ?_, ?_⟩
  · change |lapse e.lift f (u,r)| ≤ _
    rw [hN', ← Real.norm_eq_abs]
    have hn := norm_add_le (1 : ℝ) (N u r)
    rw [norm_one] at hn
    dsimp only [C]
    linarith [le_max_left B 0, le_max_right D 0]
  · change |shift e.lift f (u,r)| ≤ _
    rw [hV', ← Real.norm_eq_abs]
    dsimp only [C]
    linarith [le_max_left D 0, le_max_right B 0]

end QG.Scalar.Laboratory
