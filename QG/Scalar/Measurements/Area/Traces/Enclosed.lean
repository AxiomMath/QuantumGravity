import QG.Scalar.Measurements.Area.Traces.Offsets
import QG.Scalar.Measurements.Area.ParameterTail
import QG.Scalar.Measurements.Area.Menus

/-! Ordinary compact-offset enclosure and finite physical menus for the marked inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Classical ENNReal

namespace QG.Scalar.Measurements.Area.Cone

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement

open private synth from QG.Scalar.Measurements.Area.Traces.Modes
open private dialScreen_rep dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private MarkedModeInverse.amplitudeMode MarkedModeInverse.amplitudeSummable
  from QG.Scalar.Measurements.Area.Focusing.FlatConeSynthesis
open private screenWeyl_mem_generated from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

/-- The radial supports double at the physical momentum. The translation
by three puts the compact offsets in a positive auxiliary band. -/
def enclosureBand (I : Band) : Band where
  center := I.B + 3
  width := I.B + 2
  inside := by
    have := I.inside
    unfold Band.B
    constructor <;> linarith [this.1, this.2]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H H' : Harmonics} {I : Band}

private theorem single_enclosed (B' : FlatInverse e H' (enclosureBand I))
    (j : ModeIndex) (v : AreaRadialLp) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ioo (-2) (2*I.B+2))
    (hv : v =ᵐ[areaRadialMeasure] fun p => (Real.sqrt (2*p.val/c.hbar) : ℂ) *
      areaEnclosureCompactFourier (-2) (2*I.B+2) (fun r => (q r : ℂ)) p.val) :
    synth (2*I.center) j v ∈ screenInterval B' (2*I.center+3) := by
  let Q (i : ModeIndex) := if i = j then q else (0 : ℝ → ℝ)
  have ha : (enclosureBand I).A = -2+3 := by unfold Band.A enclosureBand; ring
  have hb : (enclosureBand I).B = 2*I.B+2+3 := by simp only [enclosureBand, Band.B]; ring
  apply areaEnclosureOffsets_in_realLogit B' (2*I.center) 3 ha hb _ Q
  · intro i
    unfold Q
    split
    · exact hq
    · exact contDiff_const
  · intro i
    unfold Q
    split
    · exact hk
    · exact HasCompactSupport.zero
  · intro i
    unfold Q
    split
    · exact hs
    · simp
  · intro i
    simp only [synth, LinearIsometryEquiv.apply_symm_apply]
    by_cases hi : i = j
    · subst i
      simpa only [lp.single_apply_self, Q, ite_true] using hv
    · have hz : (lp.single (E := fun _ : ModeIndex => AreaRadialLp) 2 j v) i = 0 :=
        lp.single_apply_ne _ _ _ hi
      rw [hz]
      filter_upwards [Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp
      simp [Q, hi, areaEnclosureCompactFourier]
      exact hp

/-- Every mode, including the two tensor families after cancellation of
the reciprocal tail, lies in this one closed interval. -/
theorem modeScreen_enclosed (B' : FlatInverse e H' (enclosureBand I))
    {Y : Profile} (hY : smoothList Y I.range) (j : ModeIndex) :
    modeScreen c I j (transformShape Y j) ∈ screenInterval B' (2*I.center+3) := by
  let f := modeScreen c I j (transformShape Y j)
  let u := lowerAll j.degree (transformShape Y j)
  let v := areaEnclosureScreenCoordinates (2*I.center) f j
  obtain ⟨h, hneg, htop⟩ := transformed_lowerAll_data hY j
  have hs : Function.support u ⊆ Icc 0 I.B := by
    intro r hr
    exact ⟨le_of_not_gt (fun h => hr (hneg r h.le)), le_of_not_gt (fun h => hr (htop r h))⟩
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  obtain ⟨w, hw, hw'⟩ := exists_offset_approximation c hb h.integrable hs
    (v := v) (modeScreen_coordinate hY c j)
  have hcont : Continuous (synth (2*I.center) j) :=
    (areaEnclosureScreenCoordinates _).symm.continuous.comp (lp.isometry_single _).continuous
  have he : synth (2*I.center) j v = f := by
    simp [v, f, modeScreen, synth]
  rw [← show synth (2*I.center) j v = modeScreen c I j (transformShape Y j) from he]
  apply (screenInterval_closed B' _).mem_of_tendsto ((hcont.tendsto v).comp hw)
  exact Eventually.of_forall fun n => by
    obtain ⟨q, hq, hk, hs', hw'⟩ := hw' n
    exact single_enclosed B' j (w n) hq hk hs' hw'

/-- The sum uses the original Hilbert completion, hence the same a.e.
representative as the marked Cartesian inverse. -/
theorem inverseScreen_sum (c : Constants) {Y : Profile} (hY : smoothList Y I.range) :
    ∃ v : dialScreen, frameRep (v : RealFrameAmbient) =
      (markedModeInverse c I).inverse (transformShape Y) ∧
      HasSum (fun j => modeScreen c I j (transformShape Y j)) v := by
  let A := markedModeInverse c I
  let u := ∑' j, MarkedModeInverse.amplitudeMode A (transformShape Y) j
  have hvalid : Amplitude (frameRep u) := (A.finite hY).1
  let v := dialScreenPoint _ hvalid
  have he : (v : RealFrameAmbient) = u := frameRep_ext (frameRep_ampLp hvalid)
  refine ⟨v, congrArg frameRep he, ?_⟩
  have hsum : HasSum (fun j => (modeScreen c I j (transformShape Y j) : RealFrameAmbient)) u := by
    have hz : MarkedModeInverse.amplitudeMode A (transformShape Y) =
        fun j => (modeScreen c I j (transformShape Y j) : RealFrameAmbient) :=
      funext fun j => dialScreen_rep _
    rw [← hz]
    exact (MarkedModeInverse.amplitudeSummable A hY).hasSum
  apply tendsto_subtype_rng.mpr
  simpa only [Function.comp_apply, Submodule.coe_sum, he, HasSum] using hsum

theorem inverse_enclosed (B' : FlatInverse e H' (enclosureBand I))
    {Y : Profile} (hY : smoothList Y I.range) (R : ℝ) :
    unitaryOp (x.F.D ((markedModeInverse c I).inverse (transformShape Y))) ∈
      generated (screenWeylGenerators x.F (screenInterval B' (2*I.center+3) ⊔ screenWhiteBand R)) := by
  obtain ⟨v, hv, hsum⟩ := inverseScreen_sum c hY
  have hm : v ∈ screenInterval B' (2*I.center+3) :=
    (screenInterval_closed B' _).mem_of_tendsto hsum
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun j _ => modeScreen_enclosed B' hY j)
  rw [← hv]
  exact screenWeyl_mem_generated x.F _ ⟨v, Submodule.mem_sup.mpr ⟨v, hm, 0,
    Submodule.zero_mem _, add_zero _⟩⟩

/-- Smooth single-letter finiteness has no admission or nonzero-weight
restriction. The auxiliary inverse supplies only its interval chart. -/
theorem intervalCost_finite (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' (enclosureBand I))
    (hB : B.inverse = (markedModeInverse c I).inverse)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (S : Set Species) (Y : Profile) (hS : chosen S Y) (hY : smoothList Y I.range)
    (L : ℝ) (hL : 0 < L) (σ ρ₀ : State x.H) (hσ : displaced w B L Y σ)
    (hρ₀ : ∀ A, ρ₀.read A = ev x.o A) :
    intervalCost (intervalAlgebra w B S L) σ ρ₀ < ⊤ := by
  refine intervalCost_finite_of_enclosure w B B' (2*I.center+3) a T b hBoundary
    hAssigned S ?_ hS hY hL hσ hρ₀
  intro R _ Z _ hZ
  rw [Canonical.Null.FlatInverse.test, hB]
  exact inverse_enclosed B' hZ R

theorem fixedMenus (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' (enclosureBand I))
    (hB : B.inverse = (markedModeInverse c I).inverse)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b) :
    FixedMenus w B :=
  fixedMenus_of_intervalCost w B hAssigned a T b hBoundary
    (intervalCost_finite w B B' hB hAssigned a T b hBoundary)

end QG.Scalar.Measurements.Area.Cone
