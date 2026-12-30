import QG.Scalar.Laboratory.Controls.RigidPatterns
import QG.Scalar.Laboratory.Controls.PresetTags

/-! A finite unit-cell library for the scalar and tensor working rails and the
ten-slot pilot. The three auxiliary pilot heads use distinct support balls. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Geometry QG.Canonical.CellPatterns

private theorem support_mono {u : Slice} {A B : Set Space3} (hu : SliceSupport u A)
    (h : A ⊆ B) : SliceSupport u B :=
  ⟨hu.1.trans h, fun i j => (hu.2 i j).trans h⟩

theorem exists_scalarRail (p : Space3) {r : ℝ} (hr : 0 < r) :
    ∃ u : Slice, flat u u = 1 ∧ RailShape u false p (r / 0.4) := by
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F : Function3 := fun x => x 0 - p 0
  let g : Test := (β.hasCompactSupport.mul_right (f' := F)).toSchwartzMap
    (β.contDiff.mul (by unfold F; fun_prop))
  let u : Slice := (0, testD 0 g)
  have hG : (g : Function3) =ᶠ[𝓝 p] F := by
    filter_upwards [β.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self β.rIn_pos)] with x hx
    change β x * F x = F x
    rw [hx]
    exact one_mul _
  have hd : u.2 p = 1 := by
    change partialD g 0 p = 1
    rw [partialD, (hG.fderiv (𝕜 := ℝ)).eq_of_nhds]
    have hF := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Axis)).hasFDerivAt (x := p)).sub_const (p 0)
    rw [show fderiv ℝ F p = EuclideanSpace.proj 0 from hF.fderiv]
    simp [axis, EuclideanSpace.single]
  have hu : u ≠ 0 := by
    intro hz
    have he := congrArg (fun z : Slice => z.2 p) hz
    rw [hd] at he
    simp at he
  have hpos := QG.Approximation.flat_pos u hu
  let t : ℝ := (Real.sqrt (flat u u))⁻¹
  have ht : 0 < Real.sqrt (flat u u) := Real.sqrt_pos_of_pos hpos
  have hscale : flat (t • u) (t • u) = t ^ 2 * flat u u := by
    simp only [QG.Approximation.flat_eq_inner, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hnorm : flat (t • u) (t • u) = 1 := by
    rw [hscale]
    change (Real.sqrt (flat u u))⁻¹ ^ 2 * flat u u = 1
    calc
      _ = (Real.sqrt (flat u u))⁻¹ ^ 2 * (Real.sqrt (flat u u)) ^ 2 :=
        congrArg ((Real.sqrt (flat u u))⁻¹ ^ 2 * ·) (Real.sq_sqrt hpos.le).symm
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  have hdim : (0.4 : ℝ) * (r / 0.4) = r := by ring
  refine ⟨t • u, hnorm, ?_⟩
  rw [RailShape, hdim]
  refine ⟨⟨?_, fun _ _ => by simp [u]⟩, ?_⟩
  · change tsupport (t • (testD 0 g : Function3)) ⊆ Metric.ball p r
    apply (tsupport_smul_subset_right (fun _ => t) _).trans
    apply (SchwartzMap.tsupport_lineDerivOp_subset (axis 0) g).trans
    change tsupport ((β : Function3) * F) ⊆ Metric.ball p r
    apply tsupport_mul_subset_left.trans
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [β]; linarith)
  · change (t • (0 : TT)) = 0 ∧ _
    have hg : HasCompactSupport (g : Function3) := β.hasCompactSupport.mul_right
    have htg : HasCompactSupport (↑(t • g) : Function3) :=
      hg.smul_left (f := fun _ => t)
    refine ⟨smul_zero _, t • g, 0, htg, ?_⟩
    intro x
    change (t • testD 0 g) x = testD 0 (t • g) x
    rw [map_smul]

private def slotRadius : ℝ := 1 / 500

private def slotCoordinate (k : Fin 7) : ℝ := 7 / 20 + (k.val : ℝ) / 200

private def slotCenter (k : Fin 7) : Space3 := slotCoordinate k • axis 0

private theorem norm_axis_zero : ‖axis 0‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

private theorem slotCoordinate_bounds (k : Fin 7) :
    7 / 20 ≤ slotCoordinate k ∧ slotCoordinate k ≤ 19 / 50 := by
  have h : (k.val : ℝ) ≤ 6 := by exact_mod_cast (show k.val ≤ 6 by omega)
  have h₀ : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  unfold slotCoordinate
  constructor <;> linarith

private theorem slot_ball_cell (k : Fin 7) :
    Metric.ball (slotCenter k) slotRadius ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hd := Metric.mem_ball.mp hx
  have hp : 0 ≤ slotCoordinate k := by linarith [(slotCoordinate_bounds k).1]
  have hn : dist (slotCenter k) 0 = slotCoordinate k := by
    rw [dist_zero_right, slotCenter, norm_smul, norm_axis_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg hp]
  apply Metric.mem_ball.mpr
  linarith [dist_triangle x (slotCenter k) 0, (slotCoordinate_bounds k).2,
    show slotRadius = 1 / 500 from rfl]

private theorem slot_ball_separated {a b : Fin 7} (h : a ≠ b) :
    Disjoint (Metric.ball (slotCenter a) slotRadius) (Metric.ball (slotCenter b) slotRadius) := by
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, slotCenter, slotCenter, ← sub_smul, norm_smul, norm_axis_zero, mul_one, Real.norm_eq_abs]
  have hab : a.val ≠ b.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hab with hab | hab
  · have h₁ : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    have hh : slotCoordinate a - slotCoordinate b ≤ 0 := by unfold slotCoordinate; linarith
    rw [abs_of_nonpos hh]
    unfold slotCoordinate slotRadius
    linarith
  · have h₁ : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    have hh : 0 ≤ slotCoordinate a - slotCoordinate b := by unfold slotCoordinate; linarith
    rw [abs_of_nonneg hh]
    unfold slotCoordinate slotRadius
    linarith

private theorem slot_ball_away (k : Fin 7) :
    Disjoint (Metric.closedBall (0 : Space3) (1 / 3)) (Metric.ball (slotCenter k) slotRadius) := by
  apply Metric.closedBall_disjoint_ball
  rw [dist_zero_left, slotCenter, norm_smul, norm_axis_zero, mul_one, Real.norm_eq_abs]
  exact (by unfold slotRadius; linarith [(slotCoordinate_bounds k).1] :
    (1 / 3 : ℝ) + slotRadius ≤ slotCoordinate k).trans (le_abs_self _)

private def scalarSlot (b : Bool) : Fin 7 := if b then 1 else 0

private def screenSlot (b : Bool) : Fin 7 := if b then 3 else 2

private def auxiliarySlot (i : Fin 3) : Fin 7 := i.natAdd 4

private theorem scalarExists (b : Bool) :
    ∃ u : Slice, flat u u = 1 ∧ RailShape u false (slotCenter (scalarSlot b)) (slotRadius / 0.4) :=
  exists_scalarRail _ (by norm_num [slotRadius])

/-- The normalized scalar working profile on either side. -/
def libraryScalar (b : Bool) : Slice := (scalarExists b).choose

private theorem libraryScalar_spec (b : Bool) :
    flat (libraryScalar b) (libraryScalar b) = 1 ∧
      RailShape (libraryScalar b) false (slotCenter (scalarSlot b)) (slotRadius / 0.4) :=
  (scalarExists b).choose_spec

private theorem libraryScalar_support (b : Bool) :
    SliceSupport (libraryScalar b) (Metric.ball (slotCenter (scalarSlot b)) slotRadius) := by
  have h := (libraryScalar_spec b).2.1
  rw [show (0.4 : ℝ) * (slotRadius / 0.4) = slotRadius by ring] at h
  exact h

private theorem screenExists (b : Bool) (k : Fin 7) :
    ∃ u : Slice, u.2 = 0 ∧ Screen (screenForm b) u.1 ∧
      SliceSupport u (Metric.ball (slotCenter k) slotRadius) ∧ flat u u = 1 :=
  exists_screenPattern b _ (by norm_num [slotRadius])

/-- One normalized compact working profile for each screened tensor axis. -/
def libraryScreen (b : Bool) : Slice := (screenExists b (screenSlot b)).choose

private theorem libraryScreen_spec (b : Bool) :
    (libraryScreen b).2 = 0 ∧ Screen (screenForm b) (libraryScreen b).1 ∧
      SliceSupport (libraryScreen b) (Metric.ball (slotCenter (screenSlot b)) slotRadius) ∧
      flat (libraryScreen b) (libraryScreen b) = 1 :=
  (screenExists b (screenSlot b)).choose_spec

/-- In order, the three normalized tensor profiles for clock, tag and enable. -/
def libraryAuxiliary (i : Fin 3) : Slice := (screenExists false (auxiliarySlot i)).choose

private theorem libraryAuxiliary_spec (i : Fin 3) :
    (libraryAuxiliary i).2 = 0 ∧ Screen (screenForm false) (libraryAuxiliary i).1 ∧
      SliceSupport (libraryAuxiliary i) (Metric.ball (slotCenter (auxiliarySlot i)) slotRadius) ∧
      flat (libraryAuxiliary i) (libraryAuxiliary i) = 1 :=
  (screenExists false (auxiliarySlot i)).choose_spec

private def boolSlot (b : Bool) : Fin 2 := if b then 1 else 0

private def slotBool (i : Fin 2) : Bool := decide (i = 1)

private theorem slotBool_boolSlot (b : Bool) : slotBool (boolSlot b) = b := by
  cases b <;> decide

private def rigidPilotCore : Fin 7 → Slice :=
  fun j => Fin.addCases (m := 1) (n := 6) (motive := fun _ => Slice)
    (fun _ => (rigidFiducial, 0)) (fun a => (rigidRows a, 0)) j

/-- The unit fiducial, its six printed rows, then clock, tag and enable. -/
def libraryPilotPattern : Fin 10 → Slice := fun j =>
  Fin.addCases (m := 7) (n := 3) (motive := fun _ => Slice) rigidPilotCore libraryAuxiliary j

private theorem pilotCore_properties (j : Fin 7) :
    (rigidPilotCore j).2 = 0 ∧ SliceSupport (rigidPilotCore j) (Metric.ball 0 0.4) ∧
      flat (rigidPilotCore j) (rigidPilotCore j) = 1 := by
  induction j using Fin.addCases (m := 1) (n := 6) with
  | left i =>
    simpa [rigidPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro rigidFiducial_support rigidFiducial_unit)
  | right i =>
    simpa [rigidPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro (rigidRows_support i) (by simpa using rigidRows_orthonormal i i))

private theorem libraryPilot_properties (j : Fin 10) :
    (libraryPilotPattern j).2 = 0 ∧ SliceSupport (libraryPilotPattern j) (Metric.ball 0 0.4) ∧
      flat (libraryPilotPattern j) (libraryPilotPattern j) = 1 := by
  induction j using Fin.addCases (m := 7) (n := 3) with
  | left i => simpa [libraryPilotPattern] using pilotCore_properties i
  | right i =>
    have h := libraryAuxiliary_spec i
    simpa [libraryPilotPattern] using
      And.intro h.1 (And.intro (support_mono h.2.2.1 (slot_ball_cell _)) h.2.2.2)

private def workingPattern : Fin 4 → Slice :=
  fun i =>
    Fin.addCases (m := 2) (n := 2) (motive := fun _ => Slice)
      (libraryScalar ∘ slotBool) (libraryScreen ∘ slotBool) i

private def libraryPattern : Fin 14 → Slice := fun j =>
  Fin.addCases (m := 10) (n := 4) (motive := fun _ => Slice) libraryPilotPattern workingPattern j

private theorem libraryPattern_properties (j : Fin 14) :
    SliceSupport (libraryPattern j) (Metric.ball 0 0.4) ∧ flat (libraryPattern j) (libraryPattern j) = 1 := by
  induction j using Fin.addCases (m := 10) (n := 4) with
  | left i => simpa [libraryPattern] using (libraryPilot_properties i).2
  | right i =>
    induction i using Fin.addCases (m := 2) (n := 2) with
    | left i =>
      simpa [libraryPattern, workingPattern, Function.comp_apply] using
        And.intro (support_mono (libraryScalar_support (slotBool i)) (slot_ball_cell _))
          (libraryScalar_spec (slotBool i)).1
    | right i =>
      have h := libraryScreen_spec (slotBool i)
      simpa only [libraryPattern, workingPattern, Fin.addCases_right, Function.comp_apply] using
        And.intro (support_mono h.2.2.1 (slot_ball_cell _)) h.2.2.2

/-- The ten consecutive pilot indices in the library. -/
def libraryPilotIndex (j : Fin 10) : Fin 14 := j.castAdd 4

/-- The two scalar working-rail indices in the library. -/
def libraryScalarIndex (b : Bool) : Fin 14 := ((boolSlot b).castAdd 2).natAdd 10

/-- The two screened working-rail indices in the library. -/
def libraryScreenIndex (b : Bool) : Fin 14 := ((boolSlot b).natAdd 2).natAdd 10

private theorem libraryPattern_pilot (j : Fin 10) :
    libraryPattern (libraryPilotIndex j) = libraryPilotPattern j := by
  simp [libraryPattern, libraryPilotIndex]

private theorem libraryPilot_fiducial : libraryPilotPattern 0 = (rigidFiducial, 0) := by
  rfl

private theorem libraryPilot_row (j : Rigid) :
    libraryPilotPattern ⟨j.val + 1, by omega⟩ = (rigidRows j, 0) := by
  have he : (⟨j.val + 1, by omega⟩ : Fin 10) = (j.natAdd 1).castAdd 3 := by
    apply Fin.ext
    simp [Nat.add_comm]
  simp [he, libraryPilotPattern, rigidPilotCore]

private theorem libraryPilot_aux (i : Fin 3) :
    libraryPilotPattern (i.natAdd 7) = libraryAuxiliary i := by
  simp [libraryPilotPattern]

private theorem library_patch :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ _ : Fin 1, printed libraryPattern libraryPilotIndex 0 1 C) ∧
      (∀ (_ : Fin 1) (v : Pose),
        ‖v‖ ≤ C * ‖fderiv ℝ (poseRows (libraryPattern ∘ libraryPilotIndex)) 0 v‖) ∧
      (∀ (_ : Fin 1) p, ‖p‖ < r →
        DifferentiableAt ℝ (poseRows (libraryPattern ∘ libraryPilotIndex)) p ∧
        ‖fderiv ℝ (poseRows (libraryPattern ∘ libraryPilotIndex)) p -
          fderiv ℝ (poseRows (libraryPattern ∘ libraryPilotIndex)) 0‖ ≤ (2 * C)⁻¹) ∧
      (∀ (_ : Fin 1) p, ‖p‖ < r →
        (1 / 2 : ℝ) ≤ poseOverlap (libraryPattern (libraryPilotIndex 7)) (libraryPattern (libraryPilotIndex 7)) p) :=
  rigidPilot_posePatch libraryPattern (fun _ : Fin 1 => libraryPilotIndex)
    (fun _ _ _ h => Fin.ext (congrArg (fun k : Fin 14 => k.val) h))
    (fun _ j => by
      rw [libraryPattern_pilot]
      exact ⟨(libraryPilot_properties j).1, (libraryPilot_properties j).2.1⟩)
    (fun _ => (libraryPattern_pilot 0).trans libraryPilot_fiducial)
    (fun _ j => (libraryPattern_pilot _).trans (libraryPilot_row j))
    (fun _ => by
      rw [libraryPattern_pilot]
      exact (libraryPilot_properties 7).2.2)

/-- The concrete one-preset canonical library, using the common finite tag table. -/
def patternLibrary : Library :=
  let C := library_patch.choose
  let hC := library_patch.choose_spec
  let r := hC.2.choose
  let hr := hC.2.choose_spec
  { extraTag := extraTag
    distinctTags := extraTag_injective
    count := 14
    pattern := libraryPattern
    unit := fun j => (libraryPattern_properties j).2
    compact := fun j => (libraryPattern_properties j).1
    form := screenForm
    symmetry := screenForm_symm
    independent := screenForm_independent
    presets := 1
    pilot := fun _ => libraryPilotIndex
    control := C
    positive := hC.1
    rigid := hr.2.1
    radius := r
    patch := hr.1
    inverseSlope := hr.2.2.1
    continuousRows := hr.2.2.2.1
    clockVisible := hr.2.2.2.2 }

theorem patternLibrary_extraTag (z : QG.Canonical.Timing.Check) (role : Option Bool) :
    patternLibrary.extraTag z role = extraTag z role := rfl

theorem patternLibrary_tagSeparate (s : QG.ScalarModel.Lab.Program)
    (z : QG.Canonical.Timing.Check) (role : Option Bool) :
    patternLibrary.extraTag z role ∉ Set.Icc (mainTag s) (mainTag s + 2) :=
  extraTag_separate s z role

theorem patternLibrary_scalar (b : Bool) :
    patternLibrary.pattern (libraryScalarIndex b) = libraryScalar b := by
  simp [patternLibrary, libraryPattern, workingPattern, libraryScalarIndex, slotBool_boolSlot]

theorem patternLibrary_screen (b : Bool) :
    patternLibrary.pattern (libraryScreenIndex b) = libraryScreen b := by
  change libraryPattern (libraryScreenIndex b) = libraryScreen b
  simp only [libraryPattern, libraryScreenIndex, Fin.addCases_right, workingPattern,
    Function.comp_apply, slotBool_boolSlot]

theorem patternLibrary_scalarSpec (b : Bool) :
    let u := patternLibrary.pattern (libraryScalarIndex b)
    u.1 = 0 ∧ (∃ (g : Test) (i : Axis), HasCompactSupport g ∧ ∀ y, u.2 y = partialD g i y) ∧
      SliceSupport u (Metric.ball 0 0.4) ∧ flat u u = 1 := by
  dsimp only
  rw [patternLibrary_scalar]
  have h := (libraryScalar_spec b).2
  exact ⟨h.2.1, h.2.2, support_mono (libraryScalar_support b) (slot_ball_cell _),
    (libraryScalar_spec b).1⟩

theorem patternLibrary_screenSpec (b : Bool) :
    let u := patternLibrary.pattern (libraryScreenIndex b)
    u.2 = 0 ∧ Screen (patternLibrary.form b) u.1 ∧ SliceSupport u (Metric.ball 0 0.4) ∧ flat u u = 1 := by
  dsimp only
  rw [patternLibrary_screen]
  have h := libraryScreen_spec b
  exact ⟨h.1, h.2.1, support_mono h.2.2.1 (slot_ball_cell _), h.2.2.2⟩

theorem patternLibrary_pilot (i : Fin patternLibrary.presets) (j : Fin 10) :
    patternLibrary.pattern (patternLibrary.pilot i j) = libraryPilotPattern j :=
  libraryPattern_pilot j

theorem patternLibrary_pilotSpec (i : Fin patternLibrary.presets) (j : Fin 10) :
    let u := patternLibrary.pattern (patternLibrary.pilot i j)
    u.2 = 0 ∧ SliceSupport u (Metric.ball 0 0.4) ∧ flat u u = 1 := by
  dsimp only
  rw [patternLibrary_pilot]
  exact libraryPilot_properties j

theorem patternLibrary_pilotFiducial (i : Fin patternLibrary.presets) :
    patternLibrary.pattern (patternLibrary.pilot i 0) = (rigidFiducial, 0) :=
  (patternLibrary_pilot i 0).trans libraryPilot_fiducial

theorem patternLibrary_pilotRow (i : Fin patternLibrary.presets) (j : Rigid) :
    patternLibrary.pattern (patternLibrary.pilot i ⟨j.val + 1, by omega⟩) = (rigidRows j, 0) :=
  (patternLibrary_pilot i _).trans (libraryPilot_row j)

theorem patternLibrary_pilotAuxiliary (i : Fin patternLibrary.presets) (j : Fin 3) :
    patternLibrary.pattern (patternLibrary.pilot i (j.natAdd 7)) = libraryAuxiliary j :=
  (patternLibrary_pilot i _).trans (libraryPilot_aux j)

theorem patternLibrary_pilotAuxiliaryScreen (i : Fin patternLibrary.presets) (j : Fin 3) :
    Screen (screenForm false) (patternLibrary.pattern (patternLibrary.pilot i (j.natAdd 7))).1 := by
  rw [patternLibrary_pilotAuxiliary]
  exact (libraryAuxiliary_spec j).2.1

/-- The clock, tag and enable fit in pairwise disjoint balls away from the
closed central fiducial ball. Each auxiliary ball lies in the unit cell. -/
theorem patternLibrary_auxiliaryPlacement (i : Fin patternLibrary.presets) :
    ∃ a : Fin 3 → Space3, ∃ r : ℝ, 0 < r ∧ r < 0.4 ∧
      (∀ j, SliceSupport (patternLibrary.pattern (patternLibrary.pilot i (j.natAdd 7)))
        (Metric.ball (a j) r) ∧
        Metric.ball (a j) r ⊆ Metric.ball 0 0.4 ∧
        Disjoint (Metric.closedBall 0 (1 / 3)) (Metric.ball (a j) r)) ∧
      Pairwise (fun j k => Disjoint (Metric.ball (a j) r) (Metric.ball (a k) r)) := by
  refine ⟨slotCenter ∘ auxiliarySlot, slotRadius, by norm_num [slotRadius],
    by norm_num [slotRadius], ?_, ?_⟩
  · intro j
    rw [patternLibrary_pilotAuxiliary]
    exact ⟨(libraryAuxiliary_spec j).2.2.1, slot_ball_cell _, slot_ball_away _⟩
  · intro j k hjk
    apply slot_ball_separated
    intro h
    apply hjk
    apply Fin.ext
    have he := congrArg (fun l : Fin 7 => l.val) h
    dsimp [auxiliarySlot] at he
    omega

/-- In the one-preset library, two distinct coincident pilot heads have
the same nonzero fiducial. The disjoint-head clause therefore requires another
preset when the direct entrance and terminal have the same centre. -/
theorem patternLibrary_noCoincidentHeads {ι : Type} (F : ι → Slice) (P Q : Pilot ι)
    (p : Space3) (d : ℝ)
    (hP : patternLibrary.pilotAt F P p d) (hQ : patternLibrary.pilotAt F Q p d)
    (hsep : Disjoint (Set.range P) (Set.range Q)) :
    ¬ Library.disjointCells F (heads P ∪ heads Q) d := by
  rintro ⟨a, r, hsupp, hdisjoint⟩
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := hQ
  have hP₀ := hi 0
  have hQ₀ := hj 0
  rw [patternLibrary_pilotFiducial] at hP₀ hQ₀
  have hd : 0 < d := hP₀.1
  have hhP : P 0 ∈ heads P ∪ heads Q :=
    Or.inl ⟨0, Or.inl rfl, rfl⟩
  have hhQ : Q 0 ∈ heads P ∪ heads Q :=
    Or.inr ⟨0, Or.inl rfl, rfl⟩
  have hne : P 0 ≠ Q 0 := by
    intro h
    exact Set.disjoint_left.mp hsep (Set.mem_range_self 0) (h ▸ Set.mem_range_self 0)
  have hentry (b c : Axis) (x : Space3) :
      (F (P 0)).1.val b c x = (F (Q 0)).1.val b c x :=
    ((hP₀.2 x).2 b c).trans ((hQ₀.2 x).2 b c).symm
  have hz (b c : Axis) (x : Space3) : (F (P 0)).1.val b c x = 0 := by
    by_contra hx
    have h₁ := (hsupp (P 0) hhP).2.2.2 b c (subset_tsupport _ hx)
    have h₂ := (hsupp (Q 0) hhQ).2.2.2 b c
      (subset_tsupport _ (hentry b c x ▸ hx))
    exact Set.disjoint_left.mp (hdisjoint hhP hhQ hne) h₁ h₂
  have hzF (b c : Axis) (x : Space3) : rigidFiducial.val b c x = 0 := by
    have hx := (hP₀.2 (p + d • x)).2 b c
    have he : d⁻¹ • (p + d • x - p) = x := by
      rw [add_comm p, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    simp only [he, hz] at hx
    have hpow : d ^ (-3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
    exact (mul_eq_zero.mp hx.symm).resolve_left hpow
  have hzero : rigidFiducial = 0 := by
    apply Subtype.ext
    funext b c
    ext x
    exact hzF b c x
  have hu := rigidFiducial_unit
  rw [hzero] at hu
  simp [flat] at hu

private def secondAuxiliary (i : Fin 3) : Slice :=
  (exists_screenPattern false (-slotCenter (i.castAdd 4)) (r := slotRadius)
    (by norm_num [slotRadius])).choose

private theorem secondAuxiliary_spec (i : Fin 3) :
    (secondAuxiliary i).2 = 0 ∧ Screen (screenForm false) (secondAuxiliary i).1 ∧
      SliceSupport (secondAuxiliary i) (Metric.ball (-slotCenter (i.castAdd 4)) slotRadius) ∧
      flat (secondAuxiliary i) (secondAuxiliary i) = 1 :=
  (exists_screenPattern false (-slotCenter (i.castAdd 4)) (r := slotRadius)
    (by norm_num [slotRadius])).choose_spec

private theorem second_closedBall_cell :
    Metric.closedBall ((-3/8 : ℝ) • axis 0) (1/250) ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hd := Metric.mem_closedBall.mp hx
  have hn : dist ((-3/8 : ℝ) • axis 0) 0 = (3/8 : ℝ) := by
    rw [dist_zero_right, norm_smul, norm_axis_zero, mul_one, Real.norm_eq_abs]
    norm_num
  exact Metric.mem_ball.mpr (by linarith [dist_triangle x ((-3/8 : ℝ) • axis 0) 0])

private theorem negative_slot_ball_cell (k : Fin 7) :
    Metric.ball (-slotCenter k) slotRadius ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hn : (-x) ∈ Metric.ball (slotCenter k) slotRadius := by
    apply Metric.mem_ball.mpr
    rw [← neg_neg (slotCenter k), dist_neg_neg]
    exact Metric.mem_ball.mp hx
  have ht := Metric.mem_ball.mp (slot_ball_cell k hn)
  simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using ht

private def secondPilotCore : Fin 7 → Slice :=
  fun j => Fin.addCases (m := 1) (n := 6) (motive := fun _ => Slice)
    (fun _ => (secondRigidFiducial, 0)) (fun a => (secondRigidStencil.rows a, 0)) j

private def secondPilotPattern : Fin 10 → Slice := fun j =>
  Fin.addCases (m := 7) (n := 3) (motive := fun _ => Slice) secondPilotCore secondAuxiliary j

private theorem secondCore_properties (j : Fin 7) :
    (secondPilotCore j).2 = 0 ∧
      SliceSupport (secondPilotCore j) (Metric.closedBall ((-3/8 : ℝ) • axis 0) (1/250)) ∧
      flat (secondPilotCore j) (secondPilotCore j) = 1 := by
  induction j using Fin.addCases (m := 1) (n := 6) with
  | left i =>
    simpa [secondPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro secondRigidFiducial_closedSupport secondRigidFiducial_unit)
  | right i =>
    simpa [secondPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro (secondRigidStencil.rows_support secondRigidFiducial_closedSupport i)
        (by simpa using secondRigidStencil.rows_orthonormal i i))

private theorem secondPilot_properties (j : Fin 10) :
    (secondPilotPattern j).2 = 0 ∧ SliceSupport (secondPilotPattern j) (Metric.ball 0 0.4) ∧
      flat (secondPilotPattern j) (secondPilotPattern j) = 1 := by
  induction j using Fin.addCases (m := 7) (n := 3) with
  | left i =>
    have h := secondCore_properties i
    simpa [secondPilotPattern] using And.intro h.1
      (And.intro (support_mono h.2.1 second_closedBall_cell) h.2.2)
  | right i =>
    have h := secondAuxiliary_spec i
    simpa [secondPilotPattern] using And.intro h.1
      (And.intro (support_mono h.2.2.1 (negative_slot_ball_cell _)) h.2.2.2)

private def dualPilots (i : Fin 2) : Fin 10 → Slice :=
  if i = 0 then libraryPilotPattern else secondPilotPattern

def dualPilotStencil (i : Fin 2) : RigidStencil :=
  if i = 0 then centralRigidStencil else secondRigidStencil

private def dualPilotPatterns : Fin 20 → Slice := fun j =>
  Fin.addCases (m := 10) (n := 10) (motive := fun _ => Slice) libraryPilotPattern secondPilotPattern j

private def dualPatterns : Fin 24 → Slice := fun j =>
  Fin.addCases (m := 20) (n := 4) (motive := fun _ => Slice) dualPilotPatterns workingPattern j

def dualPilotIndex (i : Fin 2) (j : Fin 10) : Fin 24 :=
  (if i = 0 then j.castAdd 10 else j.natAdd 10).castAdd 4

def dualScalarIndex (b : Bool) : Fin 24 := ((boolSlot b).castAdd 2).natAdd 20

def dualScreenIndex (b : Bool) : Fin 24 := ((boolSlot b).natAdd 2).natAdd 20

private theorem dualPilots_spec (i : Fin 2) (j : Fin 10) :
    (dualPilots i j).2 = 0 ∧ SliceSupport (dualPilots i j) (Metric.ball 0 0.4) ∧
      flat (dualPilots i j) (dualPilots i j) = 1 := by
  by_cases h : i = 0
  · simpa [dualPilots, h] using libraryPilot_properties j
  · simpa [dualPilots, h] using secondPilot_properties j

private theorem dualPatterns_pilot (i : Fin 2) (j : Fin 10) :
    dualPatterns (dualPilotIndex i j) = dualPilots i j := by
  by_cases h : i = 0 <;>
    simp only [dualPatterns, dualPilotIndex, dualPilots, h, ite_true, ite_false,
      Fin.addCases_left, Fin.addCases_right, dualPilotPatterns]

private theorem dualPilots_fiducial (i : Fin 2) :
    dualPilots i 0 = ((dualPilotStencil i).fiducial, 0) := by
  by_cases h : i = 0 <;> simp only [dualPilots, dualPilotStencil, h, ite_true, ite_false] <;> rfl

private theorem dualPilots_row (i : Fin 2) (j : Rigid) :
    dualPilots i ⟨j.val + 1, by omega⟩ = ((dualPilotStencil i).rows j, 0) := by
  by_cases h : i = 0
  · simpa only [dualPilots, dualPilotStencil, h, ite_true, rigidRows] using libraryPilot_row j
  · simp only [dualPilots, dualPilotStencil, h, ite_false]
    have hj : (⟨j.val + 1, by omega⟩ : Fin 10) = (j.natAdd 1).castAdd 3 := by
      apply Fin.ext
      simp [Nat.add_comm]
    simp only [hj, secondPilotPattern, Fin.addCases_left, secondPilotCore, Fin.addCases_right]

private theorem dualPatterns_properties (j : Fin 24) :
    SliceSupport (dualPatterns j) (Metric.ball 0 0.4) ∧ flat (dualPatterns j) (dualPatterns j) = 1 := by
  induction j using Fin.addCases (m := 20) (n := 4) with
  | left i =>
    induction i using Fin.addCases (m := 10) (n := 10) with
    | left i => simpa only [dualPatterns, Fin.addCases_left, dualPilotPatterns] using
        (libraryPilot_properties i).2
    | right i => simpa only [dualPatterns, Fin.addCases_left, dualPilotPatterns, Fin.addCases_right] using
        (secondPilot_properties i).2
  | right i =>
    simpa only [dualPatterns, Fin.addCases_right, libraryPattern] using
      libraryPattern_properties (i.natAdd 10)

private theorem dual_patch :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ i : Fin 2, printed dualPatterns (dualPilotIndex i) 0 1 C) ∧
      (∀ (i : Fin 2) (v : Pose),
        ‖v‖ ≤ C * ‖fderiv ℝ (poseRows (dualPatterns ∘ dualPilotIndex i)) 0 v‖) ∧
      (∀ (i : Fin 2) p, ‖p‖ < r →
        DifferentiableAt ℝ (poseRows (dualPatterns ∘ dualPilotIndex i)) p ∧
        ‖fderiv ℝ (poseRows (dualPatterns ∘ dualPilotIndex i)) p -
          fderiv ℝ (poseRows (dualPatterns ∘ dualPilotIndex i)) 0‖ ≤ (2 * C)⁻¹) ∧
      (∀ (i : Fin 2) p, ‖p‖ < r → (1 / 2 : ℝ) ≤
        poseOverlap (dualPatterns (dualPilotIndex i 7)) (dualPatterns (dualPilotIndex i 7)) p) :=
  rigidStencils_posePatch dualPatterns dualPilotIndex dualPilotStencil
    (fun i a b h => by
      apply Fin.ext
      have hk := congrArg (fun k : Fin 24 => k.val) h
      by_cases hi : i = 0 <;> simp [dualPilotIndex, hi] at hk <;> omega)
    (fun i j => by
      rw [dualPatterns_pilot]
      exact ⟨(dualPilots_spec i j).1, (dualPilots_spec i j).2.1⟩)
    (fun i => (dualPatterns_pilot i 0).trans (dualPilots_fiducial i))
    (fun i j => (dualPatterns_pilot i _).trans (dualPilots_row i j))
    (fun i => by
      rw [dualPatterns_pilot]
      exact (dualPilots_spec i 7).2.2)

/-- The two-preset canonical library shares normalized working rails and a
single analytical patch. Each pilot has its own disjointly placed heads. -/
abbrev dualPatternLibrary : Library :=
  let C := dual_patch.choose
  let hC := dual_patch.choose_spec
  let r := hC.2.choose
  let hr := hC.2.choose_spec
  { extraTag := extraTag
    distinctTags := extraTag_injective
    count := 24
    pattern := dualPatterns
    unit := fun j => (dualPatterns_properties j).2
    compact := fun j => (dualPatterns_properties j).1
    form := screenForm
    symmetry := screenForm_symm
    independent := screenForm_independent
    presets := 2
    pilot := dualPilotIndex
    control := C
    positive := hC.1
    rigid := hr.2.1
    radius := r
    patch := hr.1
    inverseSlope := hr.2.2.1
    continuousRows := hr.2.2.2.1
    clockVisible := hr.2.2.2.2 }

theorem dualPatternLibrary_extraTag (z : QG.Canonical.Timing.Check) (role : Option Bool) :
    dualPatternLibrary.extraTag z role = extraTag z role := rfl

theorem dualPatternLibrary_pilotFiducial (i : Fin 2) :
    dualPatternLibrary.pattern (dualPatternLibrary.pilot i 0) = ((dualPilotStencil i).fiducial, 0) :=
  (dualPatterns_pilot i 0).trans (dualPilots_fiducial i)

theorem dualPatternLibrary_pilotRow (i : Fin 2) (j : Rigid) :
    dualPatternLibrary.pattern (dualPatternLibrary.pilot i ⟨j.val + 1, by omega⟩) =
      ((dualPilotStencil i).rows j, 0) :=
  (dualPatterns_pilot i _).trans (dualPilots_row i j)

theorem dualPatternLibrary_pilotAuxiliary (i : Fin 2) (j : Fin 3) :
    dualPatternLibrary.pattern (dualPatternLibrary.pilot i (j.natAdd 7)) =
      if i = 0 then libraryAuxiliary j else secondAuxiliary j := by
  change dualPatterns (dualPilotIndex i (j.natAdd 7)) = _
  rw [dualPatterns_pilot]
  by_cases h : i = 0
  · simpa only [dualPilots, h, ite_true] using libraryPilot_aux j
  · simp only [dualPilots, h, ite_false, secondPilotPattern, Fin.addCases_right]

theorem dualPatternLibrary_pilotAuxiliary_screen (i : Fin 2) (j : Fin 3) :
    let z := dualPatternLibrary.pattern (dualPatternLibrary.pilot i (j.natAdd 7))
    z.2 = 0 ∧ Screen (screenForm false) z.1 := by
  change (dualPatternLibrary.pattern (dualPatternLibrary.pilot i (j.natAdd 7))).2 = 0 ∧
    Screen (screenForm false) (dualPatternLibrary.pattern (dualPatternLibrary.pilot i (j.natAdd 7))).1
  rw [dualPatternLibrary_pilotAuxiliary i j]
  by_cases h : i = 0
  · rw [ite_eq_left h]
    exact ⟨(libraryAuxiliary_spec j).1, (libraryAuxiliary_spec j).2.1⟩
  · rw [ite_eq_right h]
    exact ⟨(secondAuxiliary_spec j).1, (secondAuxiliary_spec j).2.1⟩

theorem dualPatternLibrary_scalar (b : Bool) :
    dualPatternLibrary.pattern (dualScalarIndex b) = libraryScalar b := by
  change dualPatterns (dualScalarIndex b) = _
  simp only [dualPatterns, dualScalarIndex, Fin.addCases_right, workingPattern,
    Fin.addCases_left, Function.comp_apply, slotBool_boolSlot]

theorem dualPatternLibrary_screen (b : Bool) :
    dualPatternLibrary.pattern (dualScreenIndex b) = libraryScreen b := by
  change dualPatterns (dualScreenIndex b) = _
  simp only [dualPatterns, dualScreenIndex, Fin.addCases_right, workingPattern,
    Function.comp_apply, slotBool_boolSlot]

private def packingX : Fin 12 → ℤ :=
  ![0, -375, 350, 355, 360, 365, 370, 375, 380, -350, -355, -360]

private def packingR : Fin 12 → ℤ :=
  ![340, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private def packingCenter (j : Fin 12) : Space3 :=
  ((packingX j : ℝ) / 1000) • axis 0

private def packingRadius (j : Fin 12) : ℝ := (packingR j : ℝ) / 1000

private theorem packing_nonoverlap :
    Pairwise (fun a b => Disjoint (Metric.ball (packingCenter a) (packingRadius a))
      (Metric.ball (packingCenter b) (packingRadius b))) := by
  have hInteger :
      ∀ a b : Fin 12, a ≠ b → packingR a + packingR b ≤ |packingX a - packingX b| := by decide
  intro a b h
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, packingCenter, packingCenter, ← sub_smul, norm_smul, norm_axis_zero, mul_one,
    Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000),
    packingRadius, packingRadius, ← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast hInteger a b h

private def packedAddress : Fin 12 → Fin 24 :=
  ![0, 10, 20, 21, 22, 23, 7, 8, 9, 17, 18, 19]

private theorem packedAddress_injective : Function.Injective packedAddress := by
  show ∀ a b : Fin 12, packedAddress a = packedAddress b → a = b
  decide

private theorem packingRadius_valid (j : Fin 12) : 0 < packingRadius j ∧ packingRadius j < 0.4 := by
  fin_cases j <;> norm_num [packingRadius, packingR]

private theorem packed_support (k : Fin 12) :
    SliceSupport (dualPatternLibrary.pattern (packedAddress k)) (Metric.ball (packingCenter k) (packingRadius k)) := by
  fin_cases k
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 0))
      (Metric.ball (packingCenter 0) (packingRadius 0))
    rw [show packedAddress 0 = dualPatternLibrary.pilot 0 0 by decide, dualPatternLibrary_pilotFiducial]
    change SliceSupport (rigidFiducial, 0) _
    apply support_mono rigidFiducial_closedSupport
    simpa [packingCenter, packingRadius, packingX, packingR] using
      (Metric.closedBall_subset_ball (x := (0 : Space3)) (show (1/3 : ℝ) < (340 : ℝ)/1000 by norm_num))
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 1))
      (Metric.ball (packingCenter 1) (packingRadius 1))
    rw [show packedAddress 1 = dualPatternLibrary.pilot 1 0 by decide, dualPatternLibrary_pilotFiducial]
    change SliceSupport (secondRigidFiducial, 0) _
    apply support_mono secondRigidFiducial_closedSupport
    have hc : packingCenter 1 = (-3/8 : ℝ) • axis 0 := by norm_num [packingCenter, packingX]
    have hr : (1 / 250 : ℝ) < packingRadius 1 := by norm_num [packingRadius, packingR]
    simpa only [hc] using (Metric.closedBall_subset_ball (x := (-3/8 : ℝ) • axis 0) hr)
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 2))
      (Metric.ball (packingCenter 2) (packingRadius 2))
    rw [show packedAddress 2 = dualScalarIndex false by decide, dualPatternLibrary_scalar]
    have hc : packingCenter 2 = slotCenter (scalarSlot false) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, scalarSlot]
    have hr : packingRadius 2 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ libraryScalar_support false
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 3))
      (Metric.ball (packingCenter 3) (packingRadius 3))
    rw [show packedAddress 3 = dualScalarIndex true by decide, dualPatternLibrary_scalar]
    have hc : packingCenter 3 = slotCenter (scalarSlot true) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, scalarSlot]
    have hr : packingRadius 3 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ libraryScalar_support true
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 4))
      (Metric.ball (packingCenter 4) (packingRadius 4))
    rw [show packedAddress 4 = dualScreenIndex false by decide, dualPatternLibrary_screen]
    have hc : packingCenter 4 = slotCenter (screenSlot false) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, screenSlot]
    have hr : packingRadius 4 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (libraryScreen_spec false).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 5))
      (Metric.ball (packingCenter 5) (packingRadius 5))
    rw [show packedAddress 5 = dualScreenIndex true by decide, dualPatternLibrary_screen]
    have hc : packingCenter 5 = slotCenter (screenSlot true) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, screenSlot]
    have hr : packingRadius 5 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (libraryScreen_spec true).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 6))
      (Metric.ball (packingCenter 6) (packingRadius 6))
    rw [show packedAddress 6 = dualPatternLibrary.pilot 0 ((0 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_left rfl]
    have hc : packingCenter 6 = slotCenter (auxiliarySlot 0) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, auxiliarySlot]
    have hr : packingRadius 6 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (libraryAuxiliary_spec 0).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 7))
      (Metric.ball (packingCenter 7) (packingRadius 7))
    rw [show packedAddress 7 = dualPatternLibrary.pilot 0 ((1 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_left rfl]
    have hc : packingCenter 7 = slotCenter (auxiliarySlot 1) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, auxiliarySlot]
    have hr : packingRadius 7 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (libraryAuxiliary_spec 1).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 8))
      (Metric.ball (packingCenter 8) (packingRadius 8))
    rw [show packedAddress 8 = dualPatternLibrary.pilot 0 ((2 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_left rfl]
    have hc : packingCenter 8 = slotCenter (auxiliarySlot 2) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, auxiliarySlot]
    have hr : packingRadius 8 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (libraryAuxiliary_spec 2).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 9))
      (Metric.ball (packingCenter 9) (packingRadius 9))
    rw [show packedAddress 9 = dualPatternLibrary.pilot 1 ((0 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have hc : packingCenter 9 = -slotCenter ((0 : Fin 3).castAdd 4) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, ← neg_smul]
    have hr : packingRadius 9 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (secondAuxiliary_spec 0).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 10))
      (Metric.ball (packingCenter 10) (packingRadius 10))
    rw [show packedAddress 10 = dualPatternLibrary.pilot 1 ((1 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have hc : packingCenter 10 = -slotCenter ((1 : Fin 3).castAdd 4) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, ← neg_smul]
    have hr : packingRadius 10 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (secondAuxiliary_spec 1).2.2.1
  · change SliceSupport (dualPatternLibrary.pattern (packedAddress 11))
      (Metric.ball (packingCenter 11) (packingRadius 11))
    rw [show packedAddress 11 = dualPatternLibrary.pilot 1 ((2 : Fin 3).natAdd 7) by decide,
      dualPatternLibrary_pilotAuxiliary, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have hc : packingCenter 11 = -slotCenter ((2 : Fin 3).castAdd 4) := by norm_num
      [packingCenter, packingX, slotCenter, slotCoordinate, ← neg_smul]
    have hr : packingRadius 11 = slotRadius := by norm_num [packingRadius, packingR, slotRadius]
    exact hc.symm ▸ hr.symm ▸ (secondAuxiliary_spec 2).2.2.1

private theorem packing_addresses :
    Set.range packedAddress =
      Set.range dualScalarIndex ∪ Set.range dualScreenIndex ∪
        heads (dualPatternLibrary.pilot 0) ∪ heads (dualPatternLibrary.pilot 1) := by
  ext k
  change (∃ i : Fin 12, packedAddress i = k) ↔
    (((∃ b, dualScalarIndex b = k) ∨ (∃ b, dualScreenIndex b = k)) ∨
      (∃ j : Fin 10, (j = 0 ∨ 7 ≤ j.val) ∧ dualPilotIndex 0 j = k)) ∨
      (∃ j : Fin 10, (j = 0 ∨ 7 ≤ j.val) ∧ dualPilotIndex 1 j = k)
  fin_cases k <;> decide

/-- Both coincident presets' heads and all four working rails satisfy the
certified disjoint-cell clause on the unit profile coordinates. -/
theorem dualPatternLibrary_disjointCells :
    Library.disjointCells dualPatternLibrary.pattern
      (Set.range dualScalarIndex ∪ Set.range dualScreenIndex ∪
        heads (dualPatternLibrary.pilot 0) ∪ heads (dualPatternLibrary.pilot 1)) 1 := by
  rw [← packing_addresses]
  let index := Function.invFun packedAddress
  have hIndex : Function.LeftInverse index packedAddress :=
    Function.leftInverse_invFun packedAddress_injective
  refine ⟨packingCenter ∘ index, packingRadius ∘ index, ?_, ?_⟩
  · rintro k ⟨i, rfl⟩
    simp only [Function.comp_apply, mul_one]
    rw [hIndex i]
    exact ⟨(packingRadius_valid i).1, (packingRadius_valid i).2, packed_support i⟩
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ h
    simp only [Function.comp_apply, Function.onFun]
    rw [hIndex i, hIndex j]
    exact packing_nonoverlap (fun he => h (congrArg packedAddress he))

private def thirdAuxiliaryCenter (i : Fin 3) : Space3 :=
  slotCoordinate (i.castAdd 4) • axis 1

private def thirdAuxiliary (i : Fin 3) : Slice :=
  (exists_screenPattern false (thirdAuxiliaryCenter i) (r := slotRadius)
    (by norm_num [slotRadius])).choose

private theorem thirdAuxiliary_spec (i : Fin 3) :
    (thirdAuxiliary i).2 = 0 ∧ Screen (screenForm false) (thirdAuxiliary i).1 ∧
    SliceSupport (thirdAuxiliary i) (Metric.ball (thirdAuxiliaryCenter i) slotRadius) ∧
    flat (thirdAuxiliary i) (thirdAuxiliary i) = 1 :=
  (exists_screenPattern false (thirdAuxiliaryCenter i) (r := slotRadius)
    (by norm_num [slotRadius])).choose_spec

private theorem norm_axis_one : ‖axis 1‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

private theorem third_closedBall_cell :
    Metric.closedBall ((3/8 : ℝ) • axis 1) (1/250) ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hd := Metric.mem_closedBall.mp hx
  have hn : dist ((3/8 : ℝ) • axis 1) 0 = (3/8 : ℝ) := by
    rw [dist_zero_right, norm_smul, norm_axis_one, mul_one, Real.norm_eq_abs]
    norm_num
  exact Metric.mem_ball.mpr (by linarith [dist_triangle x ((3/8 : ℝ) • axis 1) 0])

private theorem third_auxiliary_ball_cell (k : Fin 3) :
    Metric.ball (thirdAuxiliaryCenter k) slotRadius ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hd := Metric.mem_ball.mp hx
  have hp := slotCoordinate_bounds (k.castAdd 4)
  have hn : dist (thirdAuxiliaryCenter k) 0 = slotCoordinate (k.castAdd 4) := by
    rw [dist_zero_right, thirdAuxiliaryCenter, norm_smul, norm_axis_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.1])]
  exact Metric.mem_ball.mpr (by linarith [dist_triangle x (thirdAuxiliaryCenter k) 0, hp.2,
    show slotRadius = 1 / 500 from rfl])

private def thirdPilotCore : Fin 7 → Slice :=
  fun j => Fin.addCases (m := 1) (n := 6) (motive := fun _ => Slice)
    (fun _ => (thirdRigidFiducial, 0)) (fun a => (thirdRigidStencil.rows a, 0)) j

private def thirdPilotPattern : Fin 10 → Slice := fun j =>
  Fin.addCases (m := 7) (n := 3) (motive := fun _ => Slice) thirdPilotCore thirdAuxiliary j

private theorem thirdCore_properties (j : Fin 7) :
    (thirdPilotCore j).2 = 0 ∧
      SliceSupport (thirdPilotCore j) (Metric.closedBall ((3/8 : ℝ) • axis 1) (1/250)) ∧
      flat (thirdPilotCore j) (thirdPilotCore j) = 1 := by
  induction j using Fin.addCases (m := 1) (n := 6) with
  | left i =>
    simpa [thirdPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro thirdRigidFiducial_closedSupport thirdRigidFiducial_unit)
  | right i =>
    simpa [thirdPilotCore] using And.intro (show (0 : Test) = 0 from rfl)
      (And.intro (thirdRigidStencil.rows_support thirdRigidFiducial_closedSupport i)
        (by simpa using thirdRigidStencil.rows_orthonormal i i))

private theorem thirdPilot_properties (j : Fin 10) :
    (thirdPilotPattern j).2 = 0 ∧ SliceSupport (thirdPilotPattern j) (Metric.ball 0 0.4) ∧
      flat (thirdPilotPattern j) (thirdPilotPattern j) = 1 := by
  induction j using Fin.addCases (m := 7) (n := 3) with
  | left i =>
    have h := thirdCore_properties i
    simpa [thirdPilotPattern] using And.intro h.1
      (And.intro (support_mono h.2.1 third_closedBall_cell) h.2.2)
  | right i =>
    have h := thirdAuxiliary_spec i
    simpa [thirdPilotPattern] using And.intro h.1
      (And.intro (support_mono h.2.2.1 (third_auxiliary_ball_cell _)) h.2.2.2)

private def triplePatterns : Fin 34 → Slice :=
  Fin.addCases (m := 24) (n := 10) (motive := fun _ => Slice)
    dualPatternLibrary.pattern thirdPilotPattern

/-- The normalized three-preset library keeps the original two pilots
and four working rails and appends the third ten-slot pilot. -/
def triplePilotIndex (i : Fin 3) (j : Fin 10) : Fin 34 :=
  Fin.addCases (m := 2) (n := 1) (motive := fun _ => Fin 34)
    (fun i => (dualPilotIndex i j).castAdd 10) (fun _ => j.natAdd 24) i

def tripleScalarIndex (b : Bool) : Fin 34 := (dualScalarIndex b).castAdd 10

def tripleScreenIndex (b : Bool) : Fin 34 := (dualScreenIndex b).castAdd 10

def triplePilotStencil : Fin 3 → RigidStencil :=
  Fin.addCases (m := 2) (n := 1) (motive := fun _ => RigidStencil)
    dualPilotStencil (fun _ => thirdRigidStencil)

private theorem triplePilot_old (i : Fin 2) (j : Fin 10) :
    triplePatterns (triplePilotIndex (i.castAdd 1) j) =
      dualPatternLibrary.pattern (dualPatternLibrary.pilot i j) := by
  simp only [triplePatterns, triplePilotIndex, Fin.addCases_left]

private theorem triplePilot_new (i : Fin 1) (j : Fin 10) :
    triplePatterns (triplePilotIndex (i.natAdd 2) j) = thirdPilotPattern j := by
  simp only [triplePatterns, triplePilotIndex, Fin.addCases_right]

private theorem triplePilot_spec (i : Fin 3) (j : Fin 10) :
    (triplePatterns (triplePilotIndex i j)).2 = 0 ∧
      SliceSupport (triplePatterns (triplePilotIndex i j)) (Metric.ball 0 0.4) := by
  induction i using Fin.addCases (m := 2) (n := 1) with
  | left i =>
    rw [triplePilot_old]
    refine ⟨?_, dualPatternLibrary.compact _⟩
    change (dualPatterns (dualPilotIndex i j)).2 = 0
    rw [dualPatterns_pilot]
    exact (dualPilots_spec i j).1
  | right i =>
    rw [triplePilot_new]
    exact ⟨(thirdPilot_properties j).1, (thirdPilot_properties j).2.1⟩

private theorem triplePatterns_properties (j : Fin 34) :
    SliceSupport (triplePatterns j) (Metric.ball 0 0.4) ∧
      flat (triplePatterns j) (triplePatterns j) = 1 := by
  induction j using Fin.addCases (m := 24) (n := 10) with
  | left i =>
    simpa only [triplePatterns, Fin.addCases_left] using
      And.intro (dualPatternLibrary.compact i) (dualPatternLibrary.unit i)
  | right i =>
    simpa only [triplePatterns, Fin.addCases_right] using (thirdPilot_properties i).2

private theorem triplePilot_fiducial (i : Fin 3) :
    triplePatterns (triplePilotIndex i 0) = ((triplePilotStencil i).fiducial, 0) := by
  induction i using Fin.addCases (m := 2) (n := 1) with
  | left i =>
    simpa only [triplePilot_old, triplePilotStencil, Fin.addCases_left] using
      dualPatternLibrary_pilotFiducial i
  | right i =>
    rw [triplePilot_new]
    simp only [triplePilotStencil, Fin.addCases_right]
    rfl

private theorem triplePilot_row (i : Fin 3) (j : Rigid) :
    triplePatterns (triplePilotIndex i ⟨j.val + 1, by omega⟩) =
      ((triplePilotStencil i).rows j, 0) := by
  induction i using Fin.addCases (m := 2) (n := 1) with
  | left i =>
    simpa only [triplePilot_old, triplePilotStencil, Fin.addCases_left] using
      dualPatternLibrary_pilotRow i j
  | right i =>
    rw [triplePilot_new]
    have hj : (⟨j.val + 1, by omega⟩ : Fin 10) = (j.natAdd 1).castAdd 3 := by
      apply Fin.ext
      simp [Nat.add_comm]
    simp only [hj, thirdPilotPattern, Fin.addCases_left, thirdPilotCore, Fin.addCases_right,
      triplePilotStencil]

private theorem triple_pilot_injective : ∀ i : Fin 3, Function.Injective (triplePilotIndex i) := by
  show ∀ i : Fin 3, ∀ a b : Fin 10, triplePilotIndex i a = triplePilotIndex i b → a = b
  decide

private theorem triple_patch :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ i : Fin 3, printed triplePatterns (triplePilotIndex i) 0 1 C) ∧
      (∀ (i : Fin 3) (v : Pose),
        ‖v‖ ≤ C * ‖fderiv ℝ (poseRows (triplePatterns ∘ triplePilotIndex i)) 0 v‖) ∧
      (∀ (i : Fin 3) p, ‖p‖ < r →
        DifferentiableAt ℝ (poseRows (triplePatterns ∘ triplePilotIndex i)) p ∧
        ‖fderiv ℝ (poseRows (triplePatterns ∘ triplePilotIndex i)) p -
          fderiv ℝ (poseRows (triplePatterns ∘ triplePilotIndex i)) 0‖ ≤ (2 * C)⁻¹) ∧
      (∀ (i : Fin 3) p, ‖p‖ < r → (1 / 2 : ℝ) ≤
        poseOverlap (triplePatterns (triplePilotIndex i 7)) (triplePatterns (triplePilotIndex i 7)) p) :=
  rigidStencils_posePatch triplePatterns triplePilotIndex triplePilotStencil triple_pilot_injective
    triplePilot_spec triplePilot_fiducial triplePilot_row
    (fun i => (triplePatterns_properties (triplePilotIndex i 7)).2)

/-- Three disjointly placed normalized pilots share the rigid control and
clock-visibility patch, the working rails, and the calibration tag table. -/
abbrev triplePatternLibrary : Library :=
  let C := triple_patch.choose
  let hC := triple_patch.choose_spec
  let r := hC.2.choose
  let hr := hC.2.choose_spec
  { extraTag := extraTag
    distinctTags := extraTag_injective
    count := 34
    pattern := triplePatterns
    unit := fun j => (triplePatterns_properties j).2
    compact := fun j => (triplePatterns_properties j).1
    form := screenForm
    symmetry := screenForm_symm
    independent := screenForm_independent
    presets := 3
    pilot := triplePilotIndex
    control := C
    positive := hC.1
    rigid := hr.2.1
    radius := r
    patch := hr.1
    inverseSlope := hr.2.2.1
    continuousRows := hr.2.2.2.1
    clockVisible := hr.2.2.2.2 }

theorem triplePatternLibrary_pilotOld (i : Fin 2) (j : Fin 10) :
    triplePatternLibrary.pattern (triplePatternLibrary.pilot (i.castAdd 1) j) =
      dualPatternLibrary.pattern (dualPatternLibrary.pilot i j) :=
  triplePilot_old i j

theorem triplePatternLibrary_pilotFiducial (i : Fin 3) :
    triplePatternLibrary.pattern (triplePatternLibrary.pilot i 0) =
      ((triplePilotStencil i).fiducial, 0) := triplePilot_fiducial i

theorem triplePatternLibrary_pilotRow (i : Fin 3) (j : Rigid) :
    triplePatternLibrary.pattern (triplePatternLibrary.pilot i ⟨j.val + 1, by omega⟩) =
      ((triplePilotStencil i).rows j, 0) := triplePilot_row i j

theorem triplePatternLibrary_pilotAuxiliary_screen (i : Fin 3) (j : Fin 3) :
    let z := triplePatternLibrary.pattern (triplePatternLibrary.pilot i (j.natAdd 7))
    z.2 = 0 ∧ Screen (screenForm false) z.1 := by
  change (triplePatterns (triplePilotIndex i (j.natAdd 7))).2 = 0 ∧
    Screen (screenForm false) (triplePatterns (triplePilotIndex i (j.natAdd 7))).1
  induction i using Fin.addCases (m := 2) (n := 1) with
  | left i => rw [triplePilot_old]; exact dualPatternLibrary_pilotAuxiliary_screen i j
  | right i =>
    rw [triplePilot_new]
    simp only [thirdPilotPattern, Fin.addCases_right]
    exact ⟨(thirdAuxiliary_spec j).1, (thirdAuxiliary_spec j).2.1⟩

private def thirdHeadSlot : Fin 4 → Fin 10 := ![0, 7, 8, 9]

private def thirdPackedY : Fin 4 → ℤ := ![375, 350, 355, 360]

private def thirdPackedR : Fin 4 → ℤ := ![5, 2, 2, 2]

private def thirdPackedCenter (k : Fin 4) : Space3 :=
  ((thirdPackedY k : ℝ) / 1000) • axis 1

private def thirdPackedRadius (k : Fin 4) : ℝ := (thirdPackedR k : ℝ) / 1000

private theorem thirdPacked_support (k : Fin 4) :
    SliceSupport (thirdPilotPattern (thirdHeadSlot k))
      (Metric.ball (thirdPackedCenter k) (thirdPackedRadius k)) := by
  induction k using Fin.addCases (m := 1) (n := 3) with
  | left k =>
    fin_cases k
    change SliceSupport (thirdRigidFiducial, 0) (Metric.ball (thirdPackedCenter 0) (thirdPackedRadius 0))
    have hc : thirdPackedCenter 0 = (3/8 : ℝ) • axis 1 := by norm_num [thirdPackedCenter, thirdPackedY]
    apply support_mono thirdRigidFiducial_closedSupport
    rw [hc]
    exact Metric.closedBall_subset_ball (by norm_num [thirdPackedRadius, thirdPackedR])
  | right k =>
    have hj : thirdHeadSlot (k.natAdd 1) = k.natAdd 7 := by fin_cases k <;> decide
    rw [hj]
    simp only [thirdPilotPattern, Fin.addCases_right]
    have hc : thirdPackedCenter (k.natAdd 1) = thirdAuxiliaryCenter k := by
      fin_cases k <;> norm_num [thirdPackedCenter, thirdPackedY, thirdAuxiliaryCenter, slotCoordinate]
    have hr : thirdPackedRadius (k.natAdd 1) = slotRadius := by
      fin_cases k <;> norm_num [thirdPackedRadius, thirdPackedR, slotRadius]
    rw [hc, hr]
    exact (thirdAuxiliary_spec k).2.2.1

private theorem thirdPacked_nonoverlap :
    Pairwise (fun a b => Disjoint (Metric.ball (thirdPackedCenter a) (thirdPackedRadius a))
      (Metric.ball (thirdPackedCenter b) (thirdPackedRadius b))) := by
  have hint : ∀ a b : Fin 4, a ≠ b → thirdPackedR a + thirdPackedR b ≤ |thirdPackedY a - thirdPackedY b| := by decide
  intro a b h
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, thirdPackedCenter, thirdPackedCenter, ← sub_smul, norm_smul,
    norm_axis_one, mul_one, Real.norm_eq_abs, ← sub_div, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000), thirdPackedRadius, thirdPackedRadius, ← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast hint a b h

private theorem packed_third_nonoverlap (a : Fin 12) (b : Fin 4) :
    Disjoint (Metric.ball (packingCenter a) (packingRadius a))
      (Metric.ball (thirdPackedCenter b) (thirdPackedRadius b)) := by
  have oldMax : ∀ a : Fin 12, packingR a ≤ 340 := by decide
  have newMax : ∀ b : Fin 4, thirdPackedR b ≤ 5 := by decide
  have newMin : ∀ b : Fin 4, (350 : ℤ) ≤ thirdPackedY b := by decide
  have hold : (packingR a : ℝ) ≤ 340 := by exact_mod_cast oldMax a
  have hnew : (thirdPackedR b : ℝ) ≤ 5 := by exact_mod_cast newMax b
  have hy : (350 : ℝ) ≤ thirdPackedY b := by exact_mod_cast newMin b
  have hzero : packingCenter a 1 = 0 := by
    simp [packingCenter, PiLp.smul_apply, axis, EuclideanSpace.single]
  have hcoord : thirdPackedCenter b 1 = (thirdPackedY b : ℝ) / 1000 := by
    simp [thirdPackedCenter, PiLp.smul_apply, axis, EuclideanSpace.single]
  have h := PiLp.norm_apply_le (packingCenter a - thirdPackedCenter b) (1 : Axis)
  rw [PiLp.sub_apply, hzero, hcoord, zero_sub, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (thirdPackedY b : ℝ) / 1000)] at h
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  unfold packingRadius thirdPackedRadius
  linarith

private def triplePackedAddress : Fin 16 → Fin 34 :=
  Fin.addCases (m := 12) (n := 4) (motive := fun _ => Fin 34)
    (fun a => (packedAddress a).castAdd 10) (fun a => (thirdHeadSlot a).natAdd 24)

private def triplePackedCenter : Fin 16 → Space3 :=
  Fin.addCases (m := 12) (n := 4) (motive := fun _ => Space3) packingCenter thirdPackedCenter

private def triplePackedRadius : Fin 16 → ℝ :=
  Fin.addCases (m := 12) (n := 4) (motive := fun _ => ℝ) packingRadius thirdPackedRadius

private theorem triplePackedAddress_injective : Function.Injective triplePackedAddress := by
  show ∀ a b : Fin 16, triplePackedAddress a = triplePackedAddress b → a = b
  decide

private theorem triplePacked_support (k : Fin 16) :
    SliceSupport (triplePatternLibrary.pattern (triplePackedAddress k))
      (Metric.ball (triplePackedCenter k) (triplePackedRadius k)) := by
  induction k using Fin.addCases (m := 12) (n := 4) with
  | left a =>
    simpa only [triplePatternLibrary, triplePatterns, triplePackedAddress, triplePackedCenter,
      triplePackedRadius, Fin.addCases_left] using packed_support a
  | right a =>
    simpa only [triplePatternLibrary, triplePatterns, triplePackedAddress, triplePackedCenter,
      triplePackedRadius, Fin.addCases_right] using thirdPacked_support a

private theorem triplePacked_radius (k : Fin 16) :
    0 < triplePackedRadius k ∧ triplePackedRadius k < 0.4 := by
  induction k using Fin.addCases (m := 12) (n := 4) with
  | left a => simpa only [triplePackedRadius, Fin.addCases_left] using packingRadius_valid a
  | right a =>
    simp only [triplePackedRadius, Fin.addCases_right]
    fin_cases a <;> norm_num [thirdPackedRadius, thirdPackedR]

private theorem triplePacked_nonoverlap :
    Pairwise (fun a b => Disjoint (Metric.ball (triplePackedCenter a) (triplePackedRadius a))
      (Metric.ball (triplePackedCenter b) (triplePackedRadius b))) := by
  intro a b hne
  induction a using Fin.addCases (m := 12) (n := 4) with
  | left a =>
    induction b using Fin.addCases (m := 12) (n := 4) with
    | left b =>
      simpa only [triplePackedCenter, triplePackedRadius, Fin.addCases_left] using
        packing_nonoverlap (fun h : a = b => hne (congrArg (fun j => j.castAdd 4) h))
    | right b =>
      simpa only [triplePackedCenter, triplePackedRadius, Fin.addCases_left, Fin.addCases_right] using
        packed_third_nonoverlap a b
  | right a =>
    induction b using Fin.addCases (m := 12) (n := 4) with
    | left b =>
      simpa only [triplePackedCenter, triplePackedRadius, Fin.addCases_left, Fin.addCases_right] using
        (packed_third_nonoverlap b a).symm
    | right b =>
      simpa only [triplePackedCenter, triplePackedRadius, Fin.addCases_right] using
        thirdPacked_nonoverlap (fun h : a = b => hne (congrArg (fun j => j.natAdd 12) h))

private theorem triplePacking_addresses :
    Set.range triplePackedAddress =
      Set.range tripleScalarIndex ∪ Set.range tripleScreenIndex ∪
        heads (triplePatternLibrary.pilot 0) ∪ heads (triplePatternLibrary.pilot 1) ∪
          heads (triplePatternLibrary.pilot 2) := by
  ext k
  change (∃ i : Fin 16, triplePackedAddress i = k) ↔
    ((((∃ b, tripleScalarIndex b = k) ∨ (∃ b, tripleScreenIndex b = k)) ∨
      (∃ j : Fin 10, (j = 0 ∨ 7 ≤ j.val) ∧ triplePilotIndex 0 j = k)) ∨
      (∃ j : Fin 10, (j = 0 ∨ 7 ≤ j.val) ∧ triplePilotIndex 1 j = k)) ∨
      (∃ j : Fin 10, (j = 0 ∨ 7 ≤ j.val) ∧ triplePilotIndex 2 j = k)
  fin_cases k <;> decide

/-- At coincident unit cells, the twelve pilot heads and four working rails
all have pairwise disjoint support balls. -/
theorem triplePatternLibrary_disjointCells :
    Library.disjointCells triplePatternLibrary.pattern
      (Set.range tripleScalarIndex ∪ Set.range tripleScreenIndex ∪
        heads (triplePatternLibrary.pilot 0) ∪ heads (triplePatternLibrary.pilot 1) ∪
          heads (triplePatternLibrary.pilot 2)) 1 := by
  rw [← triplePacking_addresses]
  let index := Function.invFun triplePackedAddress
  have hIndex : Function.LeftInverse index triplePackedAddress :=
    Function.leftInverse_invFun triplePackedAddress_injective
  refine ⟨triplePackedCenter ∘ index, triplePackedRadius ∘ index, ?_, ?_⟩
  · rintro k ⟨i, rfl⟩
    simp only [Function.comp_apply, mul_one]
    rw [hIndex i]
    exact ⟨(triplePacked_radius i).1, (triplePacked_radius i).2, triplePacked_support i⟩
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ h
    simp only [Function.comp_apply, Function.onFun]
    rw [hIndex i, hIndex j]
    exact triplePacked_nonoverlap (fun he => h (congrArg triplePackedAddress he))


private abbrev TripleHead := Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}

private def tripleHeadPackingIndex (h : TripleHead) : Fin 16 :=
  Function.invFun triplePackedAddress (triplePilotIndex h.1 h.2.val)

private theorem tripleHeadPackingIndex_address (h : TripleHead) :
    triplePackedAddress (tripleHeadPackingIndex h) = triplePilotIndex h.1 h.2.val := by
  apply Function.invFun_eq
  change triplePilotIndex h.1 h.2.val ∈ Set.range triplePackedAddress
  rw [triplePacking_addresses]
  rcases h with ⟨i, j⟩
  fin_cases i
  · exact Or.inl (Or.inl (Or.inr ⟨j.val, j.property, rfl⟩))
  · exact Or.inl (Or.inr ⟨j.val, j.property, rfl⟩)
  · exact Or.inr ⟨j.val, j.property, rfl⟩

private theorem tripleHeadPackingIndex_injective : Function.Injective tripleHeadPackingIndex := by
  have hi : ∀ a b : Fin 3 × Fin 10,
      triplePilotIndex a.1 a.2 = triplePilotIndex b.1 b.2 → a = b := by decide
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have ha := congrArg triplePackedAddress h
  rw [tripleHeadPackingIndex_address, tripleHeadPackingIndex_address] at ha
  have he := hi (i, j.val) (k, l.val) ha
  have hk : i = k := congrArg Prod.fst he
  have hj : j.val = l.val := congrArg Prod.snd he
  exact Prod.ext hk (Subtype.ext hj)

/-- The centers of the twelve marked head balls in the maintained packing. -/
def tripleHeadCenter (h : Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) : Space3 :=
  triplePackedCenter (tripleHeadPackingIndex h)

/-- The radii of the twelve marked head balls in the maintained packing. -/
def tripleHeadRadius (h : Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) : ℝ :=
  triplePackedRadius (tripleHeadPackingIndex h)

theorem tripleHeadBall (h : Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) :
    0 < tripleHeadRadius h ∧ tripleHeadRadius h < 0.4 ∧
      SliceSupport (triplePatternLibrary.pattern (triplePatternLibrary.pilot h.1 h.2.val))
        (Metric.ball (tripleHeadCenter h) (tripleHeadRadius h)) := by
  have hr := triplePacked_radius (tripleHeadPackingIndex h)
  refine ⟨hr.1, hr.2, ?_⟩
  have hs := triplePacked_support (tripleHeadPackingIndex h)
  rwa [tripleHeadPackingIndex_address] at hs

theorem tripleHeadBalls_pairwise :
    Pairwise (fun h k : Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val} =>
      Disjoint (Metric.ball (tripleHeadCenter h) (tripleHeadRadius h))
        (Metric.ball (tripleHeadCenter k) (tripleHeadRadius k))) :=
  fun _ _ hne => triplePacked_nonoverlap (fun h => hne (tripleHeadPackingIndex_injective h))

/-- The negative side of axis one is clear of all head centers, whose radii
are at most the first fiducial's radius. -/
theorem tripleHeadBounds (h : Fin 3 × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) :
    0 ≤ tripleHeadCenter h 1 ∧ tripleHeadRadius h ≤ 17 / 50 := by
  change (fun k : Fin 16 => 0 ≤ triplePackedCenter k 1 ∧ triplePackedRadius k ≤ 17 / 50)
    (tripleHeadPackingIndex h)
  generalize tripleHeadPackingIndex h = k
  induction k using Fin.addCases (m := 12) (n := 4) with
  | left k =>
    simp only [triplePackedCenter, triplePackedRadius, Fin.addCases_left]
    constructor
    · simp [packingCenter, PiLp.smul_apply, axis, EuclideanSpace.single]
    · fin_cases k <;> norm_num [packingRadius, packingR]
  | right k =>
    simp only [triplePackedCenter, triplePackedRadius, Fin.addCases_right]
    fin_cases k <;> norm_num [thirdPackedCenter, thirdPackedY, thirdPackedRadius, thirdPackedR,
      PiLp.smul_apply, axis, EuclideanSpace.single]

end QG.Scalar.Laboratory
