import QG.Approximation.Regulators.Ceilings
import QG.Approximation.Regulators.ChosenSeries
import QG.Cutoffs.InfiniteFloor
import QG.Cutoffs.JointLimit
import QG.Cutoffs.Settings

/-! Fixed-site limit for the single-switch construction. The same operator family is used
whether or not additional finite tests are imposed in the arity induction. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Construction QG.Approximation QG.Geometry

variable {c : Constants} {F : WeightedAxes} {L : Bands} {t : QG.Approximation.BlockTests}
    {m : ℕ → ℕ} (b : ChosenSeries c F L t m)

theorem paddedOfSeries : PaddedData b.plan b.degrees (L.permanent c).ref :=
  ⟨b.built.padded,b.walls,b.built.prices⟩

def chosenData : RadialData b.plan := (paddedOfSeries b).direct

theorem chosenSites :
    let R := (chosenData b).regulator
    R.chart = einsteinChart c ∧ R.series = b.series ∧ ProjectionControl R ∧
    DegreeEstimates R ∧ ∀ a, FixedDegreeLimit R a ∧ GroundAt R a ∧
      (R.law a none).dyn.simple ∧
      Tendsto (fun p => resolvent (R.law a (some p))) (degreeTail a R.series)
        (𝓝 (resolvent (R.law a none))) ∧
      Tendsto (fun p => groundProjection (R.law a (some p)).dyn) (degreeTail a R.series)
        (𝓝 (groundProjection (R.law a none).dyn)) := by
  let I := chosenData b
  exact ⟨rfl,rfl,I.operators.controls,I.degree,fun a =>
    ⟨(I.site a).2,(I.limits a).2.2,(I.site a).1,I.normResolvent a,I.normProjection a⟩⟩

/-- The two box sizes can be unrelated. Simplicity and the phase
bound hold together before any selection of the levels. -/
theorem chosenGround (bg bs : ℕ) :
    ∀ᶠ i in (levelGrid bg bs b.series.threshold).tail,
      let a := site i.setting
      let A := (chosenData b).regulator.law a i.level
      let v := refVector (p := b.plan) (L.permanent c).ref a
      A.dyn.simple ∧ 7/8 ≤ ‖groundProjection A.dyn v‖ ^ 2 ∧
      A.dyn.S.vacuum = NormedSpace.normalize (groundProjection A.dyn v) := by
  let j := max 1 (max bg bs)
  refine (levelGrid bg bs b.series.threshold).rectangle.mpr ⟨j,fun i hg _ => ?_⟩
  have hi : j ≤ (counts (site i.setting)).index :=
    le_trans hg (le_countIndex i.setting.g i.setting.s i.setting.g_pos).1
  have hel : i.level = none ∨ ∃ d w, Even d ∧
      b.degrees.J (max (counts (site i.setting)).index j) ≤ d ∧ i.level = some (d,w) := by
    rw [max_eq_left hi]
    rcases i.eligible with h0 | ⟨d,w,hd,hl,he⟩
    · exact Or.inl h0
    have ht := congrFun (congrFun b.built.threshold i.setting.g) i.setting.s
    exact Or.inr ⟨d,w,hd,ht.ge.trans hl,he⟩
  obtain ⟨_,hs,hp,hv,_⟩ :=
    (paddedOfSeries b).groundAtLevel _ (le_max_left _ _) (settingBox i.setting) _ hel
  exact ⟨hs,hp,hv⟩

theorem chosenBottom (bg bs : ℕ)
    (hd : Tendsto (fun i : Setting bg bs b.series.threshold => L.δ (counts (site i)))
      (Setting.removal bg bs b.series.threshold) (𝓝 0)) :
    Tendsto (fun i : LevelSetting bg bs b.series.threshold =>
      ((chosenData b).regulator.law (site i.setting) i.level).bottom)
      (levelGrid bg bs b.series.threshold).tail (𝓝 0) := by
  apply (paddedOfSeries b).bottomCounts
  refine squeeze_zero (fun i => ?_) (fun i => (L.cap c (site i)).2) hd
  exact add_nonneg (L.cap c _).1 (div_nonneg ((L.permanent c).ref _).gap.le (by norm_num))

/-- The axes are fixed before the band inputs and the derivative
floors. The conclusion includes the full unbounded word tests. -/
theorem geometricLimits (c : Constants) :
    ∃ F, Interpolates F c ∧ ∀ L m, ∃ b : ChosenSeries c F L vacant m,
      let R := (chosenData b).regulator
      ProjectionControl R ∧ DegreeEstimates R ∧
      (∀ a, FixedDegreeLimit R a ∧ (R.law a none).dyn.simple) ∧
      ∀ bg bs, ∀ᶠ i in (levelGrid bg bs b.series.threshold).tail,
        (R.law (site i.setting) i.level).dyn.simple := by
  obtain ⟨F,hF,h⟩ := geometric_series c
  refine ⟨F,hF,fun L m => ?_⟩
  obtain ⟨b⟩ := h L m
  let I := chosenData b
  exact ⟨b,I.operators.controls,I.degree,fun a => (I.site a).symm,
    fun bg bs => (chosenGround b bg bs).mono fun _ h' => h'.1⟩

/-- No supplied series or estimates. This existence statement only
concerns the limits intrinsic to the regulators. -/
theorem degreeExists (c : Constants) :
    ∃ R : Regulator c, R.chart = einsteinChart c ∧ ProjectionControl R ∧
      DegreeEstimates R ∧ (∀ a, FixedDegreeLimit R a) ∧ ∀ bg bs,
        let A := levelArray R bg bs
        (∀ᶠ i in A.grid.tail, (A.osc i).dyn.simple) ∧
          Tendsto (fun i => (A.osc i).bottom) A.grid.tail (𝓝 0) := by
  let L : Bands := ⟨BandList.idle,fun A => (A.index : ℝ)⁻¹,fun A =>
    inv_pos.mpr (Nat.cast_pos.mpr A.pos)⟩
  obtain ⟨F,_,h⟩ := geometricLimits c
  obtain ⟨b,hp,hd,hf,hs⟩ := h L (fun _ => 0)
  refine ⟨(chosenData b).regulator,rfl,hp,hd,fun a => (hf a).1,fun bg bs => ⟨hs bg bs,?_⟩⟩
  apply chosenBottom b bg bs
  have hi : Tendsto (fun i : Setting bg bs b.series.threshold => (counts (site i)).index)
      (Setting.removal bg bs b.series.threshold) atTop :=
    tendsto_atTop.2 fun n => Setting.eventually_removal.mpr ⟨n,fun i hg _ =>
      hg.trans (le_countIndex _ _ i.g_pos).1⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hi)

end QG.Cutoffs
