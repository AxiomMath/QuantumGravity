import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureStagesTurn
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureRadius
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureRates
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureMaskDyadic
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperStages

/-! The physical aperture at every measured mass. The radial cutoff first
advances far enough for the old and new angular lists. The new channels
then enter continuously while all earlier ones remain fully open. -/

noncomputable section
open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.Aperture (Stages finiteRate enlargedPlateau supportWindow massRange)
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

variable (F : Barrier)

def apertureReady (n : ℕ) : ℝ := Classical.choose (stage_radius_exists F apertureLists n)

private def maskMass (c : ℝ) : ℝ := if 0 < c then c else 1

private theorem maskMass_pos (c : ℝ) : 0 < maskMass c := by
  unfold maskMass
  split <;> positivity

def apertureDesign (c : ℝ) : Taper where
  __ := frozenTaper (apertureList c) (apertureList_valid c) (apertureRadius_gt (apertureReady F) c)
  σ := apertureSin (maskMass c)
  cosPort := apertureCos (maskMass c)
  angle := apertureTurn c
  opening := by
    obtain ⟨hs, hK, he, hunit, hz⟩ := aperture_opening (maskMass_pos c)
    refine ⟨hs, hK, he, ?_, hunit, hz, apertureTurn_spec c⟩
    intro k
    simp only [apertureCos, apertureAngle, abs_neg]

theorem apertureDesign_frequency {c : ℝ} (hc : 0 < c) :
    (apertureDesign F c).σ = apertureSin c ∧
      (apertureDesign F c).cosPort = apertureCos c := by
  change apertureSin (maskMass c) = _ ∧ apertureCos (maskMass c) = _
  rw [maskMass, ite_eq_left hc]
  exact ⟨rfl, rfl⟩

def apertureStages : Stages F (apertureDesign F) where
  lists := apertureLists
  nested := apertureLists_nested
  start := apertureStart
  join := apertureJoin
  ordered := apertureDates_ordered
  ends := apertureStart_ends
  ready := apertureReady F
  tolerance := fun n => 1 / ((n:ℝ)+1)
  accuracy := by
    simpa only [one_div, Pi.inv_def] using
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  fixedList n := fixedList_untapering F _ (apertureLists_valid n)
  adequate n := (Classical.choose_spec (stage_radius_exists F apertureLists n)).2
  radius n := ⟨apertureRadius_ready (apertureReady F) n, fun m hm =>
    ((Classical.choose_spec (stage_radius_exists F apertureLists n)).1 m hm).trans
      (apertureRadius_ready (apertureReady F) n)⟩
  before := apertureList_before
  after := apertureStages_after
  introduce := apertureStages_introduce

theorem apertureDesign_smooth (n : ℕ) :
    ContDiff ℝ n (fun x => (apertureDesign F (Real.exp x)).D) ∧
    ContDiff ℝ n (fun p : Plane => (apertureDesign F (Real.exp p.1)).ζ p.2) ∧
    ContDiff ℝ n (fun p : Plane => (apertureDesign F (Real.exp p.1)).σ p.2) ∧
    ContDiff ℝ n (fun p : Plane => (apertureDesign F (Real.exp p.1)).cosPort p.2) ∧
    ∀ i, ContDiff ℝ n (fun x => (apertureDesign F (Real.exp x)).angle i) := by
  have hD := (apertureRadius_log_smooth (apertureReady F)).of_le (m := n) (by simp)
  refine ⟨hD, apertureFade_comp_smooth hD, ?_, ?_, apertureTurn_smooth n⟩
  · simp only [(apertureDesign_frequency F (Real.exp_pos _)).1]
    exact apertureSin_log_smooth.of_le (by simp)
  · simp only [(apertureDesign_frequency F (Real.exp_pos _)).2]
    exact apertureCos_log_smooth.of_le (by simp)

theorem apertureDesign_recedes :
    Tendsto (fun c => (apertureDesign F c).D) atTop atTop :=
  apertureRadius_tendsto _

theorem apertureDesign_remove :
    Tendsto (fun c => statRate (apertureDesign F c) -
      finiteRate F (apertureDesign F c).list) atTop (𝓝 0) :=
  stages_remove_taper (apertureStages F) (apertureRadius_mono _)

theorem apertureDesign_accuracy :
    Tendsto (fun c => statRate (apertureDesign F c)) atTop (𝓝 (alpha F)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ c in atTop, discrepancy (apertureDesign F c) ε := by
  refine aperture_accuracy_on_enlarged_plateau F _ (apertureDesign_recedes F)
    (apertureDesign_remove F) apertureTurn_exhaustion ?_
  intro c hc k hk
  rw [(apertureDesign_frequency F hc).1]
  exact aperture_plateau hc hk

theorem apertureDesign_margins :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j,
      let d := apertureDesign F c
      (∀ k, 0 ≤ d.σ k ∧ 0 ≤ d.cosPort k) ∧
      (∀ k ∈ plateau (r j) 6, d.σ k = 1) ∧
      (∀ k ∈ enlargedPlateau c, d.σ k = 1) ∧
      tsupport d.σ ∩ Ioi (0:ℝ) ⊆ supportWindow c ∧
      spin monopole ∈ d.list ∧ ∀ i ∈ d.list, (i.2 : ℝ) < Real.sqrt (Real.log (r j)) := by
  filter_upwards [aperture_frequency_margins, aperture_angular_margins] with j hf ha
  intro c hc
  have hr : 0 < r j := by unfold r; positivity
  have hc₀ : 0 < c := (by positivity : 0 < 0.45*r j).trans_le hc.1
  obtain ⟨hs, hp⟩ := apertureDesign_frequency F hc₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf c hc
  dsimp only
  rw [hs, hp]
  exact ⟨h₁, h₂, h₃, h₄, ha c hc⟩

theorem apertureDesign_dyadic :
    Tendsto (fun j => (apertureDesign F (r j)).D) atTop atTop ∧
    ∀ i : Multiplet, validMode i.1 i.2 → ∀ᶠ j in atTop,
      i ∈ (apertureDesign F (r j)).list ∧
      ∀ k ∈ plateau (r j) 6, amplitudeOpen (apertureDesign F (r j)) i k = 1 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨(apertureDesign_recedes F).comp hr, fun i hi => ?_⟩
  filter_upwards [hr.eventually (apertureTurn_exhaustion i hi), apertureDesign_margins F]
    with j hj hm
  have hpos : 0 < r j := by unfold r; positivity
  have hmem : r j ∈ massRange j := by constructor <;> linarith
  refine ⟨hj.1, fun k hk => ?_⟩
  rw [amplitudeOpen, (hm _ hmem).2.1 k hk, one_mul]
  exact (congrArg Real.sin hj.2).trans Real.sin_pi_div_two

end QG.Scalar.Barriers
