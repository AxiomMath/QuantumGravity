import QG.Canonical.Calibrations
import QG.Scalar.Laboratory.Controls.ScreenedPilot

/-! Geometric placement of the entrance and terminal dials for the calibration trials. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns QG.Canonical.Timing

/-- A marked row indexed by its preset and its position in the pilot. -/
abbrev PilotHead (D : Library) := Fin D.presets × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}

abbrev TrialHead := PilotHead dualPatternLibrary

/-- The unit-library index of a marked calibration head. -/
def trialHeadPattern (h : TrialHead) : Fin 24 :=
  dualPatternLibrary.pilot h.1 h.2.val

private theorem trialHeadPattern_injective : Function.Injective trialHeadPattern := by
  have hinj : ∀ a b : Fin 2 × Fin 10,
      dualPilotIndex a.1 a.2 = dualPilotIndex b.1 b.2 → a = b := by decide
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  have h := hinj (i, j.val) (k, l.val) he
  have hi : i = k := congrArg Prod.fst h
  have hj : j.val = l.val := congrArg Prod.snd h
  exact Prod.ext hi (Subtype.ext hj)

/-- The fixed normalized head balls of the two pilots. -/
structure PilotHeadPacking (D : Library) where
  center : PilotHead D → Space3
  radius : PilotHead D → ℝ
  positive : ∀ h, 0 < radius h
  small : ∀ h, radius h < 0.4
  support : ∀ h, SliceSupport (D.pattern (D.pilot h.1 h.2.val))
    (Metric.ball (center h) (radius h))
  separated : Pairwise (fun h k =>
    Disjoint (Metric.ball (center h) (radius h)) (Metric.ball (center k) (radius k)))

abbrev TrialHeadPacking := PilotHeadPacking dualPatternLibrary

/-- Restrict a unit-cell packing to the heads of its library. -/
def PilotHeadPacking.ofDisjointCells (D : Library) (J : Set (Fin D.count))
    (hMem : ∀ h : PilotHead D, D.pilot h.1 h.2.val ∈ J)
    (hAddress : Function.Injective (fun h : PilotHead D => D.pilot h.1 h.2.val))
    (hPack : Library.disjointCells D.pattern J 1) : PilotHeadPacking D := by
  let a := hPack.choose
  let r := hPack.choose_spec.choose
  have hr := hPack.choose_spec.choose_spec
  refine ⟨fun h => a (D.pilot h.1 h.2.val), fun h => r (D.pilot h.1 h.2.val),
    fun k => (hr.1 _ (hMem k)).1, fun k => ?_, fun k => (hr.1 _ (hMem k)).2.2, ?_⟩
  · simpa only [mul_one] using (hr.1 _ (hMem k)).2.1
  · intro k l hk
    exact hr.2 (hMem k) (hMem l) (fun he => hk (hAddress he))

private def packedSlots : Set (Fin 24) :=
  Set.range dualScalarIndex ∪ Set.range dualScreenIndex ∪
    heads (dualPatternLibrary.pilot 0) ∪ heads (dualPatternLibrary.pilot 1)

private theorem trialHeadPattern_mem_packed (h : TrialHead) : trialHeadPattern h ∈ packedSlots := by
  rcases h with ⟨i, j⟩
  fin_cases i
  · exact Or.inl (Or.inr ⟨j.val, j.property, rfl⟩)
  · exact Or.inr ⟨j.val, j.property, rfl⟩

/-- The maintained twelve-ball packing supplies the eight calibration head balls. -/
def dualTrialHeadPacking : TrialHeadPacking :=
  PilotHeadPacking.ofDisjointCells dualPatternLibrary packedSlots trialHeadPattern_mem_packed
    trialHeadPattern_injective dualPatternLibrary_disjointCells


theorem slice_zero_of_disjoint_support {u : Slice} {A B : Set Space3}
    (ha : SliceSupport u A) (hb : SliceSupport u B) (h : Disjoint A B) : u = 0 := by
  have zeroTest (f : Test) (hA : tsupport (f : Function3) ⊆ A)
      (hB : tsupport (f : Function3) ⊆ B) : f = 0 := by
    ext x
    change f x = 0
    by_contra hx
    exact Set.disjoint_left.mp h (hA (subset_tsupport _ hx)) (hB (subset_tsupport _ hx))
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    exact zeroTest _ (ha.2 i j) (hb.2 i j)
  · exact zeroTest _ ha.1 hb.1

namespace PilotHeadPacking

variable {D : Library}

private theorem center_norm (P : PilotHeadPacking D) (h : PilotHead D) : ‖P.center h‖ < 0.8 := by
  have hn : ¬ Disjoint (Metric.ball (P.center h) (P.radius h)) (Metric.ball (0 : Space3) 0.4) := by
    intro hd
    have hz := slice_zero_of_disjoint_support (P.support h)
      (D.compact (D.pilot h.1 h.2.val)) hd
    have hu := D.unit (D.pilot h.1 h.2.val)
    rw [hz] at hu
    simp [flat] at hu
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hn
  have h₁ := Metric.mem_ball.mp hx
  have h₂ := Metric.mem_ball.mp hx'
  rw [dist_comm x] at h₁
  rw [← dist_zero_right]
  linarith [dist_triangle (P.center h) x 0, P.small h]

/-- The ball used by one head at a prescribed physical center. -/
def physicalBall (P : PilotHeadPacking D) (p : Space3) (d : ℝ) (h : PilotHead D) : Set Space3 :=
  Metric.ball (p + d • P.center h) (d * P.radius h)

theorem physicalBall_cap (P : PilotHeadPacking D) (p : Space3) {d : ℝ}
    (hd : 0 < d) (h : PilotHead D) :
    P.physicalBall p d h ⊆ Metric.ball p (1.2 * d) := by
  intro x hx
  have hx' := Metric.mem_ball.mp hx
  have hc : dist (p + d • P.center h) p = d * ‖P.center h‖ := by
    rw [dist_eq_norm, show p + d • P.center h - p = d • P.center h by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  apply Metric.mem_ball.mpr
  linarith [dist_triangle x (p + d • P.center h) p, hc,
    mul_lt_mul_of_pos_left (P.center_norm h) hd, mul_lt_mul_of_pos_left (P.small h) hd]

private theorem physicalBall_preimage (P : PilotHeadPacking D) (p : Space3) {d : ℝ}
    (hd : 0 < d) (h : PilotHead D) :
    P.physicalBall p d h = (fun x : Space3 => d⁻¹ • (x - p)) ⁻¹'
      Metric.ball (P.center h) (P.radius h) := by
  ext x
  simp only [physicalBall, mem_preimage, Metric.mem_ball, dist_eq_norm]
  have he : d⁻¹ • (x - p) - P.center h = d⁻¹ • (x - (p + d • P.center h)) := by
    rw [show x - (p + d • P.center h) = x - p - d • P.center h by abel]
    simp only [smul_sub, inv_smul_smul₀ hd.ne']
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_lt_iff₀ hd]

theorem physicalBall_separated (P : PilotHeadPacking D) {a b : Space3} {d : ℝ}
    (hd : 0 < d) {h k : PilotHead D} (hne : h ≠ k)
    (hCentres : a = b ∨ 10 * d ≤ dist a b) :
    Disjoint (P.physicalBall a d h) (P.physicalBall b d k) := by
  rcases hCentres with rfl | hDist
  · rw [P.physicalBall_preimage a hd, P.physicalBall_preimage a hd]
    exact (P.separated hne).preimage _
  · apply Disjoint.mono (P.physicalBall_cap a hd h) (P.physicalBall_cap b hd k)
    exact Metric.ball_disjoint_ball (by linarith)

end PilotHeadPacking

namespace TrialHeadPacking

abbrev physicalBall (P : TrialHeadPacking) := PilotHeadPacking.physicalBall P
abbrev physicalBall_cap (P : TrialHeadPacking) := @PilotHeadPacking.physicalBall_cap dualPatternLibrary P
abbrev physicalBall_separated (P : TrialHeadPacking) :=
  @PilotHeadPacking.physicalBall_separated dualPatternLibrary P

end TrialHeadPacking

private theorem norm_axis (i : Axis) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

/-- When the prescribed entrance center is distinct, it is one full link
from the terminal, which is ten physical cell scales. -/
theorem trialCentre_separation (c : Constants) (z : Check) (S : ℝ) (n : ℕ)
    (hd : 0 < c.length * cell S n) (direct : Bool) :
    c.length • z.centre S n direct = c.length • z.centre S n true ∨
      10 * (c.length * cell S n) ≤
        dist (c.length • z.centre S n direct) (c.length • z.centre S n true) := by
  have hscale : c.length * link S n = 10 * (c.length * cell S n) := by unfold cell; ring
  have hpos : 0 < c.length * link S n := by rw [hscale]; positivity
  have haxis (i : Axis) :
      ‖c.length • (link S n • axis i)‖ = 10 * (c.length * cell S n) := by
    rw [smul_smul, norm_smul, norm_axis, mul_one, Real.norm_eq_abs, abs_of_pos hpos, hscale]
  cases direct
  · cases hp : z.port
    · right
      simp only [Check.centre, hp, Bool.false_eq_true, ite_false, ite_true, add_zero, smul_add]
      rw [dist_eq_norm, show c.length • readPoint z.site S + c.length • (link S n • axis 0) -
        c.length • readPoint z.site S = c.length • (link S n • axis 0) by abel, haxis]
    · right
      simp only [Check.centre, hp, Bool.false_eq_true, ite_false, ite_true, smul_zero,
        dist_zero_left, haxis, le_refl]
    · exact Or.inl (by simp [Check.centre, hp])
    · exact Or.inl (by simp [Check.centre, hp])
  · exact Or.inl rfl

theorem trialDirect_alternative (z : Check) : z.alternative true := by
  cases hp : z.port <;> simp [Check.alternative, hp]

theorem trialIndirect_alternative_iff (z : Check) :
    z.alternative false ↔ z.port = .standby ∨ z.port = .paired := by
  cases hp : z.port <;> simp [Check.alternative, hp]

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}

/-- The two entrances and the terminal reuse their installed joint dials. -/
structure TrialDialLayout (A : OscFrame w ι) where
  entrance : Bool → Pilot ι
  terminal : Pilot ι
  entranceDials : ∀ direct, Dials A (entrance direct)
  terminalDials : Dials A terminal
  entranceSwitch : Bool → ℝ → ℝ
  terminalSwitch : ℝ → ℝ

namespace TrialDialLayout

variable {A : OscFrame w ι}
  (address : Option Bool × Fin 10 ↪ ι)
  (entranceDials : ∀ direct, Dials A (fun j => address (some direct, j)))
  (terminalDials : Dials A (fun j => address (none, j)))
  (entranceSwitch : Bool → ℝ → ℝ) (terminalSwitch : ℝ → ℝ)

/-- Allocate each dial from the embedded address table for the entrance
alternatives and the joint terminal. -/
def ofAddresses : TrialDialLayout A where
  entrance direct j := address (some direct, j)
  terminal j := address (none, j)
  entranceDials := entranceDials
  terminalDials := terminalDials
  entranceSwitch := entranceSwitch
  terminalSwitch := terminalSwitch

omit [Fintype ι] in
theorem ofAddresses_separated (direct : Bool) :
    let L := ofAddresses address entranceDials terminalDials entranceSwitch terminalSwitch
    Disjoint (Set.range (L.entrance direct)) (Set.range L.terminal) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨j, hj⟩ ⟨k, hk⟩
  have he : (some direct, j) = (none, k) := address.injective (hj.trans hk.symm)
  have ht : some direct = none := congrArg Prod.fst he
  cases ht

end TrialDialLayout

/-- Form the certified trial grid using the exact calibration tag table. -/
def dualTrialGrid {A : OscFrame w ι} (L : TrialDialLayout A) (z : Check) : TrialGrid A where
  entrance direct :=
    ⟨L.entrance direct, L.entranceDials direct, extraTag z (some direct), L.entranceSwitch direct⟩
  terminal := L.terminal
  endDials := L.terminalDials
  endTag := extraTag z none
  endSwitch := L.terminalSwitch

/-- The calibrated trial keeps the installed wiring and adds the side rails
exactly in the paired case. -/
def trialWorking (T : Installation w ι) (z : Check) (side : Rails ι) (S : ℝ) (n : ℕ) : Set ι :=
  places (wiring T S n) z.site n ∪
    (if z.port = .paired then Set.range (Function.uncurry side) else ∅)

/-- The prescribed cell center of an entrance or terminal head. -/
def trialHeadCentre (c : Constants) (z : Check) (S : ℝ) (n : ℕ) (direct : Bool)
    (i : Fin 2) : Space3 :=
  c.length • z.centre S n (if i = 0 then direct else true)

private theorem headCentres_separated (z : Check) (S : ℝ) (n : ℕ)
    (hd : 0 < c.length * cell S n) (direct : Bool) (i j : Fin 2) :
    trialHeadCentre c z S n direct i = trialHeadCentre c z S n direct j ∨
      10 * (c.length * cell S n) ≤ dist (trialHeadCentre c z S n direct i) (trialHeadCentre c z S n direct j) := by
  fin_cases i <;> fin_cases j
  · exact Or.inl rfl
  · exact trialCentre_separation c z S n hd direct
  · rcases trialCentre_separation c z S n hd direct with he | hsep
    · exact Or.inl he.symm
    · apply Or.inr
      change _ ≤ dist (c.length • z.centre S n true) (c.length • z.centre S n direct)
      rw [dist_comm]
      exact hsep
  · exact Or.inl rfl

/-- The installed working columns carry their own pairwise disjoint support
balls. Each working ball leaves room for the fixed head balls of every
certified alternative. -/
def TrialWorkingPlacement (P : TrialHeadPacking) (T : Installation w ι) (z : Check)
    (side : Rails ι) (S : ℝ) (n : ℕ) : Prop :=
  let I := trialWorking T z side S n
  let d := c.length * cell S n
  ∃ a : ι → Space3, ∃ r : ι → ℝ,
    (∀ k ∈ I, 0 < r k ∧ r k < 0.4 * d ∧ SliceSupport (T.shapes k) (Metric.ball (a k) (r k))) ∧
    I.PairwiseDisjoint (fun k => Metric.ball (a k) (r k)) ∧
    ∀ direct, z.alternative direct → ∀ k ∈ I, ∀ h : TrialHead,
      Disjoint (Metric.ball (a k) (r k)) (P.physicalBall (trialHeadCentre c z S n direct h.1) d h)

omit [Fintype ι] in
theorem disjointCells_range {α : Type} [Nonempty α] {F : ι → Slice}
    (label : α → ι) (a : α → Space3) (r : α → ℝ) {d : ℝ}
    (hBall : ∀ i, 0 < r i ∧ r i < 0.4 * d ∧ SliceSupport (F (label i)) (Metric.ball (a i) (r i)))
    (hDisjoint : Pairwise (fun i j => Disjoint (Metric.ball (a i) (r i)) (Metric.ball (a j) (r j)))) :
    Library.disjointCells F (Set.range label) d := by
  let index := Function.invFun label
  have hIndex (k) (hk : k ∈ Set.range label) : label (index k) = k := Function.invFun_eq hk
  refine ⟨a ∘ index, r ∘ index, ?_, ?_⟩
  · intro k hk
    simpa only [Function.comp_apply, hIndex k hk] using hBall (index k)
  · intro k hk l hl hkl
    apply hDisjoint
    intro hi
    exact hkl ((hIndex k hk).symm.trans ((congrArg label hi).trans (hIndex l hl)))

private def trialLabel (I : Set ι) (entry terminal : Pilot ι) : I ⊕ TrialHead → ι
  | Sum.inl k => k.val
  | Sum.inr ⟨i, j⟩ => (if i = 0 then entry else terminal) j.val

omit [Fintype ι] in
private theorem trialLabel_range (I : Set ι) (entry terminal : Pilot ι) :
    Set.range (trialLabel I entry terminal) = I ∪ heads entry ∪ heads terminal := by
  ext k
  constructor
  · rintro ⟨a, rfl⟩
    rcases a with a | ⟨i, j⟩
    · exact Or.inl (Or.inl a.property)
    · fin_cases i
      · exact Or.inl (Or.inr ⟨j.val, j.property, rfl⟩)
      · exact Or.inr ⟨j.val, j.property, rfl⟩
  · rintro ((hk | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
    · exact ⟨Sum.inr (0, ⟨j, hj⟩), rfl⟩
    · exact ⟨Sum.inr (1, ⟨j, hj⟩), rfl⟩

/-- Each valid alternative uses preset zero at its actual entrance and preset
one at the joint terminal. The geometry certifies the union in `trialCells`,
including the coincident direct entrance and terminal. -/
theorem dualTrialGrid_trialCells {T : Installation w ι} (L : TrialDialLayout T.modes)
    (P : TrialHeadPacking) (z : Check) (side : Rails ι) (S : ℝ) (n : ℕ)
    (hEnd : ∀ j, Dilated (T.shapes (L.terminal j)) (dualPatternLibrary.pattern (dualPilotIndex 1 j))
      (c.length • z.centre S n true) (c.length * cell S n))
    (hEntry : ∀ direct, z.alternative direct → ∀ j,
      Dilated (T.shapes (L.entrance direct j)) (dualPatternLibrary.pattern (dualPilotIndex 0 j))
        (c.length • z.centre S n direct) (c.length * cell S n))
    (hFreshEnd : ∀ j, L.terminal j ∉ trialWorking T z side S n)
    (hFreshEntry : ∀ direct, z.alternative direct → ∀ j,
      L.entrance direct j ∉ trialWorking T z side S n)
    (hWorking : TrialWorkingPlacement P T z side S n) :
    trialCells T dualPatternLibrary z side (dualTrialGrid L z) S n := by
  let I := trialWorking T z side S n
  let d := c.length * cell S n
  have hd : 0 < d := (hEnd 0).1
  refine ⟨rfl, ⟨1, hEnd⟩, fun direct hAlt => ⟨rfl, ?_, ⟨0, hEntry direct hAlt⟩, ?_⟩⟩
  · change Disjoint (Set.range (L.entrance direct) ∪ Set.range L.terminal) I
    rw [Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · rintro k ⟨j, rfl⟩ hk
      exact hFreshEntry direct hAlt j hk
    · rintro k ⟨j, rfl⟩ hk
      exact hFreshEnd j hk
  · obtain ⟨a, r, hBall, hPair, hClear⟩ := hWorking
    let label := trialLabel I (L.entrance direct) L.terminal
    let p := trialHeadCentre c z S n direct
    let centers : I ⊕ TrialHead → Space3 :=
      Sum.elim (fun k => a k.val) (fun h => p h.1 + d • P.center h)
    let radii : I ⊕ TrialHead → ℝ := Sum.elim (fun k => r k.val) (fun h => d * P.radius h)
    have hHead (h : TrialHead) :
        Dilated (T.shapes (label (Sum.inr h))) (dualPatternLibrary.pattern (trialHeadPattern h)) (p h.1) d := by
      rcases h with ⟨i, j⟩
      fin_cases i
      · exact hEntry direct hAlt j.val
      · exact hEnd j.val
    change Library.disjointCells T.shapes (I ∪ heads (L.entrance direct) ∪ heads L.terminal) d
    rw [← trialLabel_range I (L.entrance direct) L.terminal]
    have : Nonempty (I ⊕ TrialHead) := ⟨Sum.inr (0, ⟨0, Or.inl rfl⟩)⟩
    apply disjointCells_range label centers radii
    · rintro (k | h)
      · exact hBall k.val k.property
      · refine ⟨mul_pos hd (P.positive h), ?_, dilated_sliceSupport (hHead h) (P.support h)⟩
        change d * P.radius h < 0.4 * d
        rw [mul_comm (0.4 : ℝ) d]
        exact mul_lt_mul_of_pos_left (P.small h) hd
    · rintro (k | h) (l | g) hne
      · exact hPair k.property l.property (fun he => hne (congrArg Sum.inl (Subtype.ext he)))
      · exact hClear direct hAlt k.val k.property g
      · exact (hClear direct hAlt l.val l.property h).symm
      · exact P.physicalBall_separated hd (fun he => hne (congrArg Sum.inr he))
          (headCentres_separated z S n hd direct h.1 g.1)

end QG.Scalar.Laboratory
