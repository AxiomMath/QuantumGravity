import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestChart
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

/-! The zoomed laboratory coordinates for the unit-rest last-leg chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private continuousAt_rest_joint
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private futureCone_add_null from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

private def softRestLabShape (a : ℝ) (z : SoftRestBase) : Shell 3 :=
  Fin.snoc (boostedRestPair ((1, 0) - nullVec (a^5 • z.2.1)) z.2.2) z.2.1

/-- Boost the recoiling pair and the unscaled last rest leg at the prescribed total and log mass. -/
def softRestLab (ϑ : Cutoff) (a : ℝ) (z : SoftRestBase × ℝ) : Shell 3 :=
  shellAt (softRestLabShape a z.1) (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)

/-- At fixed coordinates the last-leg chart is in the timelike cut near zero. -/
theorem softRestDomain_eventually (z : SoftRestBase) :
    ∀ᶠ a in 𝓝 (0 : ℝ), z ∈ softRestDomain a := by
  have h : Continuous (fun a : ℝ => a^5 • z.2.1) := by fun_prop
  have h₀ : (0 : ℝ)^5 • z.2.1 ∈ AnnularFrame.tripleLastLegDomain := by
    simp [AnnularFrame.tripleLastLegDomain]
  exact h.continuousAt.eventually (AnnularFrame.isOpen_tripleLastLegDomain.mem_nhds h₀)

/-- The laboratory chart extends continuously to zero at every fixed base point. -/
theorem softRestLab_limit (ϑ : Cutoff) (z : SoftRestBase × ℝ) :
    Tendsto (fun a => softRestLab ϑ a z) (𝓝 (0 : ℝ)) (𝓝 (softRestLab ϑ 0 z)) := by
  let r (a : ℝ) : Four × Angle := ((1, 0) - nullVec (a^5 • z.1.2.1), z.1.2.2)
  have hr : Continuous r := by unfold r nullVec; fun_prop
  have h₀ : (r 0).1 ∈ futureCone := by simp [r, nullVec, futureCone]
  have hpair := (continuousAt_boostedRestPair h₀).comp hr.continuousAt
  have hshape : ContinuousAt (fun a => softRestLabShape a z.1) 0 := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [softRestLabShape, Fin.snoc_last] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => z.1.2.1) 0)
    · simpa only [softRestLabShape, Fin.snoc_castSucc, Function.comp_def, r] using
        (continuous_apply j).continuousAt.comp hpair
  let P := momentumAt ϑ z.1.1 z.2
  have hboost : Continuous (fun v : Space3 => (boostTo P (massAt ϑ z.2 • nullVec v)).2) := by
    unfold boostTo nullVec
    fun_prop
  change ContinuousAt (fun a => softRestLab ϑ a z) 0
  apply continuousAt_pi.mpr
  intro i
  exact hboost.continuousAt.comp ((continuous_apply i).continuousAt.comp hshape)

private theorem softRestChart_last (a : ℝ) (z : SoftRestBase) :
    (softRestChart a z).2 2 = a^5 • z.2.1 := rfl

/-- Scaling the last lab leg reconstructs the shell transported from the scaled rest chart. -/
theorem softRestLab_shell (ϑ : Cutoff) {a : ℝ} (ha : 0 < a) (z : SoftRestBase × ℝ) :
    Fin.snoc (firstTwo (softRestLab ϑ a z)) (a^5 • softRestLab ϑ a z 2) =
      shellAt (softRestChart a z.1).2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2) := by
  let P := momentumAt ϑ z.1.1 z.2
  let m := massAt ϑ z.2
  have hboost (v : Four) : boostTo P (a^5 • v) = a^5 • boostTo P v :=
    (pairBoost P (momentumAt_future ϑ z.1.1 z.2)).L.map_smul _ _
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    change a^5 • (boostTo P (m • nullVec (softRestLabShape a z.1 2))).2 =
      (boostTo P (m • nullVec ((softRestChart a z.1).2 2))).2
    rw [show softRestLabShape a z.1 2 = z.1.2.1 from Fin.snoc_last _ _,
      softRestChart_last,
      nullVec_smul_nonneg (pow_nonneg ha.le 5), smul_comm m (a^5), hboost, Prod.smul_snd]
  · fin_cases j <;> rfl

set_option maxHeartbeats 1000000 in
/-- A compact observation set with timelike first-pair totals bounds the spatial, last-leg
and log-mass coordinates uniformly for all zooms in `(0, 1]`. -/
theorem softRestLab_compact (ϑ : Cutoff) {Q : Set (Shell 3)} (hQ : IsCompact Q)
    (hfuture : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone) :
    ∃ B > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1, ∀ z : SoftRestBase × ℝ,
      z.1 ∈ softRestDomain a → softRestLab ϑ a z ∈ Q →
      ‖z.1.1‖ ≤ B ∧ ‖z.1.2.1‖ ≤ B ∧ |z.2| ≤ B := by
  let S : Set (ℝ × Shell 3) := Icc 0 1 ×ˢ Q
  let T (x : ℝ × Shell 3) := total (Fin.snoc (firstTwo x.2) (x.1^5 • x.2 2))
  let L (x : ℝ × Shell 3) := (invariantMass (T x))⁻¹ • (rest (T x) (nullVec (x.2 2))).2
  let F (x : ℝ × Shell 3) := ‖(T x).2‖ + ‖L x‖ + |logCoordinate ϑ (T x)|
  have hT : Continuous T := by
    have ht : Continuous (fun x : ℝ × Shell 3 => total (firstTwo x.2)) := by
      unfold total nullVec firstTwo
      fun_prop
    have hl : Continuous (fun x : ℝ × Shell 3 => nullVec (x.1^5 • x.2 2)) := by
      unfold nullVec
      fun_prop
    rw [show T = (fun x => total (firstTwo x.2)) +
        (fun x => nullVec (x.1^5 • x.2 2)) from funext (fun x => total_shell_snoc _ _)]
    exact ht.add hl
  have hTf {x : ℝ × Shell 3} (hx : x ∈ S) : T x ∈ futureCone := by
    change total (Fin.snoc (firstTwo x.2) (x.1^5 • x.2 2)) ∈ futureCone
    rw [total_shell_snoc]
    exact futureCone_add_null (hfuture _ hx.2) _
  have hM : Continuous (fun x => invariantMass (T x)) := by
    have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    exact hm.comp hT
  have hF : ContinuousOn F S := by
    intro x hx
    have hm := invariantMass_pos_of_future _ (hTf hx)
    have hn : Continuous (fun y : ℝ × Shell 3 => nullVec (y.2 2)) := by unfold nullVec; fun_prop
    have hr : ContinuousAt (fun y => rest (T y) (nullVec (y.2 2))) x :=
      (continuousAt_rest_joint (hTf hx) _).comp_of_eq
        (hT.continuousAt.prodMk hn.continuousAt) rfl
    have hl : ContinuousAt L x := (hM.continuousAt.inv₀ hm.ne').smul hr.snd
    have hy : ContinuousAt (fun y => logCoordinate ϑ (T y)) x :=
      (hM.div_const _).continuousAt.log (div_ne_zero hm.ne' ϑ.massUnit_pos.ne')
    exact ((hT.snd.norm.continuousAt.add hl.norm).add hy.abs).continuousWithinAt
  obtain ⟨M, hbound⟩ := (isCompact_Icc.prod hQ).bddAbove_image hF
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro a ha z hz hk
  let k := softRestLab ϑ a z
  let x : ℝ × Shell 3 := (a, k)
  have hx : x ∈ S := ⟨⟨ha.1.le, ha.2⟩, hk⟩
  have hq : total (softRestChart a z.1).2 = (1, 0) :=
    AnnularFrame.triplePairCoordinates_total (a^5 • z.1.2.1, z.1.2.2) hz
  have hshell := softRestLab_shell ϑ ha.1 z
  have ht : T x = momentumAt ϑ z.1.1 z.2 := by
    change total (Fin.snoc (firstTwo k) (a^5 • k 2)) = _
    rw [hshell]
    exact total_shellAt_momentumAt ϑ _ hq _ _
  have hrest : restShape (Fin.snoc (firstTwo k) (a^5 • k 2)) = (softRestChart a z.1).2 := by
    rw [hshell, ← invariantMass_momentumAt ϑ z.1.1 z.2]
    exact restShape_shellAt _ hq _ (momentumAt_future ϑ z.1.1 z.2)
  have hl : L x = z.1.2.1 := by
    have h := congrFun hrest (Fin.last 2)
    simp only [restShape, Fin.snoc_last] at h
    have htotal : total (Fin.snoc (firstTwo k) (a^5 • k 2)) = T x := rfl
    have hscale (v : Four) :
        rest (T x) (a^5 • v) = a^5 • rest (T x) v :=
      (pairBoost (T x) (hTf hx)).L.symm.map_smul _ _
    rw [htotal, nullVec_smul_nonneg (pow_nonneg ha.1.le 5), hscale, Prod.smul_snd,
      smul_comm ((invariantMass (T x))⁻¹) (a^5)] at h
    exact smul_right_injective Space3 (pow_ne_zero 5 ha.1.ne') h
  have hsum : F x ≤ max M 1 := (hbound (mem_image_of_mem F hx)).trans (le_max_left _ _)
  change ‖(T x).2‖ + ‖L x‖ + |logCoordinate ϑ (T x)| ≤ max M 1 at hsum
  rw [hl, ht, logCoordinate_momentumAt] at hsum
  change ‖z.1.1‖ + ‖z.1.2.1‖ + |z.2| ≤ max M 1 at hsum
  exact ⟨by linarith [norm_nonneg z.1.2.1, abs_nonneg z.2],
    by linarith [norm_nonneg z.1.1, abs_nonneg z.2],
    by linarith [norm_nonneg z.1.1, norm_nonneg z.1.2.1]⟩

end QG.Scalar.Scattering
