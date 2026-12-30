import QG.Scalar.Laboratory.Controls.TrialCells

/-! Main pilot addresses and the simultaneous marking of their physical heads. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

/-- The main source, terminal, and the complete set of relay locations. -/
inductive MainPilotSite (n : ℕ) where
  | source
  | terminal
  | relay (i : Fin (n + 1))
  deriving DecidableEq

/-- The exact physical centers in the certified pilot grid. -/
def MainPilotSite.center {n : ℕ} (c : Constants) (s : Program) (S : ℝ) :
    MainPilotSite n → Space3
  | .source => c.length • sourcePoint s S n
  | .terminal => c.length • readPoint s S
  | .relay i => c.length • gridPoint S n i

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {S : ℝ} {n : ℕ}

/-- A single address embedding records all main pilot labels and their
installed dials. The embedded source is the actual installation's pilot. -/
structure MainPilotLayout (T : Installation w ι) (s : Program) (n : ℕ) where
  address : MainPilotSite n × Fin 10 ↪ ι
  source_eq : T.pilot s = fun j => address (.source, j)
  sourceDials : Dials T.modes (T.pilot s)
  terminalDials : Dials T.modes (fun j => address (.terminal, j))
  relayDials : ∀ i, Dials T.modes (fun j => address (.relay i, j))
  endSwitch : ℝ → ℝ
  y : Means ι

namespace MainPilotLayout

/-- The ten indexed modes at one site. -/
def pilot (L : MainPilotLayout T s n) (v : MainPilotSite n) : Pilot ι :=
  fun j => L.address (v, j)

/-- The actual main pilot grid with the installed source dials. -/
def grid (L : MainPilotLayout T s n) : PilotGrid T.modes (T.pilot s) n where
  last := L.pilot .terminal
  relay i := L.pilot (.relay i)
  source := L.sourceDials
  endRead := L.terminalDials
  clock := L.relayDials
  endSwitch := L.endSwitch
  y := L.y

theorem pilotRanges_disjoint (L : MainPilotLayout T s n) {u v : MainPilotSite n}
    (hne : u ≠ v) : Disjoint (Set.range (L.pilot u)) (Set.range (L.pilot v)) := by
  apply Set.disjoint_left.mpr
  rintro k ⟨i, hi⟩ ⟨j, hj⟩
  exact hne (congrArg Prod.fst (L.address.injective (hi.trans hj.symm)))

/-- The installed dilations at the indexed addresses supply the exact
canonical library grid, for any finite library of presets. -/
theorem libraryGrid (L : MainPilotLayout T s n) (D : Library)
    (preset : MainPilotSite n → Fin D.presets)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j)) (D.pattern (D.pilot (preset v) j))
      (v.center c s S) (c.length * cell S n)) :
    D.grid T S n s L.grid := by
  have hSource : T.pilot s = L.pilot .source := L.source_eq
  have hAt (v : MainPilotSite n) :
      D.pilotAt T.shapes (L.pilot v) (v.center c s S) (c.length * cell S n) :=
    ⟨preset v, hPlacement v⟩
  refine ⟨?_, hAt .terminal, fun i => hAt (.relay i), ?_, ?_, ?_⟩
  · rw [hSource]
    exact hAt .source
  · change Disjoint (Set.range (T.pilot s)) (Set.range (L.pilot .terminal))
    rw [hSource]
    exact L.pilotRanges_disjoint (by intro h; cases h)
  · intro i
    change Disjoint (Set.range (L.pilot (.relay i)))
      (Set.range (T.pilot s) ∪ Set.range (L.pilot .terminal))
    rw [hSource, Set.disjoint_union_right]
    exact ⟨L.pilotRanges_disjoint (by intro h; cases h),
      L.pilotRanges_disjoint (by intro h; cases h)⟩
  · intro i j hij
    exact L.pilotRanges_disjoint (fun he => hij (MainPilotSite.relay.inj he))

end MainPilotLayout

/-- Distinct sites either have a full link of separation, or share a cell
with different prescribed pilot presets. -/
def MainPilotSpacing {m : ℕ} (c : Constants) (s : Program) (S : ℝ)
    (preset : MainPilotSite n → Fin m) : Prop :=
  Pairwise (fun u v => (u.center c s S = v.center c s S ∧ preset u ≠ preset v) ∨
    10 * (c.length * cell S n) ≤ dist (u.center c s S) (v.center c s S))

/-- The working balls realize the installed slots and clear the physical
heads of the complete simultaneous grid. -/
def MainWorkingPlacement {D : Library} (P : PilotHeadPacking D)
    (T : Installation w ι) (s : Program) (S : ℝ) (preset : MainPilotSite n → Fin D.presets) : Prop :=
  let I := places (wiring T S n) s n
  let d := c.length * cell S n
  ∃ a : ι → Space3, ∃ r : ι → ℝ,
    (∀ k ∈ I, 0 < r k ∧ r k < 0.4 * d ∧ SliceSupport (T.shapes k) (Metric.ball (a k) (r k))) ∧
    I.PairwiseDisjoint (fun k => Metric.ball (a k) (r k)) ∧
    ∀ k ∈ I, ∀ v : MainPilotSite n, ∀ j : {j : Fin 10 // j = 0 ∨ 7 ≤ j.val},
      Disjoint (Metric.ball (a k) (r k)) (P.physicalBall (v.center c s S) d (preset v, j))

private abbrev MainHead (n : ℕ) := MainPilotSite n × {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}

private def mainHeadLabel (L : MainPilotLayout T s n) (I : Set ι) : I ⊕ MainHead n → ι
  | Sum.inl k => k.val
  | Sum.inr (v, j) => L.pilot v j.val

private theorem mainHeadLabel_range (L : MainPilotLayout T s n) (I : Set ι) :
    Set.range (mainHeadLabel L I) =
      I ∪ heads (L.pilot .source) ∪ heads (L.pilot .terminal) ∪
        ⋃ i, heads (L.pilot (.relay i)) := by
  ext k
  constructor
  · rintro ⟨h, rfl⟩
    rcases h with k | ⟨v, j⟩
    · exact Or.inl (Or.inl (Or.inl k.property))
    · cases v with
      | source => exact Or.inl (Or.inl (Or.inr ⟨j.val, j.property, rfl⟩))
      | terminal => exact Or.inl (Or.inr ⟨j.val, j.property, rfl⟩)
      | relay i => exact Or.inr (Set.mem_iUnion.mpr ⟨i, j.val, j.property, rfl⟩)
  · rintro (((hk | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | hk)
    · exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
    · exact ⟨Sum.inr (.source, ⟨j, hj⟩), rfl⟩
    · exact ⟨Sum.inr (.terminal, ⟨j, hj⟩), rfl⟩
    · obtain ⟨i, j, hj, rfl⟩ := Set.mem_iUnion.mp hk
      exact ⟨Sum.inr (.relay i, ⟨j, hj⟩), rfl⟩

/-- The marked head of any installed main preset is a purely tensor rail
with a compact screen witness at its physical center. -/
theorem MainPilotLayout.headShape (L : MainPilotLayout T s n)
    (preset : MainPilotSite n → Fin 2)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j))
      (dualPatternLibrary.pattern (dualPilotIndex (preset v) j))
      (v.center c s S) (c.length * cell S n))
    (v : MainPilotSite n) :
    ∀ k ∈ heads (L.pilot v),
      RailShape (T.shapes k) true (v.center c s S) (c.length * cell S n) :=
  dualPatternLibrary_pilotAt_headShape ⟨preset v, hPlacement v⟩

/-- The main head geometry supplies simultaneous supports in the certified
marked set, which contains the working columns and all three kinds of pilot
heads. -/
theorem MainPilotLayout.marked_of_library (L : MainPilotLayout T s n) {D : Library}
    (P : PilotHeadPacking D) (preset : MainPilotSite n → Fin D.presets)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j))
      (D.pattern (D.pilot (preset v) j))
      (v.center c s S) (c.length * cell S n))
    (hRelayShape : ∀ i k, k ∈ heads (L.pilot (.relay i)) →
      RailShape (T.shapes k) true (c.length • gridPoint S n i) (c.length * cell S n))
    (hSpacing : MainPilotSpacing c s S preset)
    (hWorking : MainWorkingPlacement P T s S preset) :
    Lab.marked T S n s L.grid := by
  let I := places (wiring T S n) s n
  let d := c.length * cell S n
  have hd : 0 < d := (hPlacement .source 0).1
  refine ⟨hRelayShape, ?_⟩
  have hSource : T.pilot s = L.pilot .source := L.source_eq
  change Library.disjointCells T.shapes
    (I ∪ heads (T.pilot s) ∪ heads (L.pilot .terminal) ∪ ⋃ i, heads (L.pilot (.relay i))) d
  rw [hSource, ← mainHeadLabel_range]
  obtain ⟨a, r, hBall, hPair, hClear⟩ := hWorking
  let address (h : MainHead n) : PilotHead D := (preset h.1, h.2)
  let p (h : MainHead n) : Space3 := h.1.center c s S
  let centers : I ⊕ MainHead n → Space3 :=
    Sum.elim (fun k => a k.val) (fun h => p h + d • P.center (address h))
  let radii : I ⊕ MainHead n → ℝ :=
    Sum.elim (fun k => r k.val) (fun h => d * P.radius (address h))
  have : Nonempty (I ⊕ MainHead n) := ⟨Sum.inr (.source, ⟨0, Or.inl rfl⟩)⟩
  apply disjointCells_range (mainHeadLabel L I) centers radii
  · rintro (k | h)
    · exact hBall k.val k.property
    · refine ⟨mul_pos hd (P.positive (address h)), ?_,
        dilated_sliceSupport (hPlacement h.1 h.2.val) (P.support (address h))⟩
      change d * P.radius (address h) < 0.4 * d
      rw [mul_comm (0.4 : ℝ) d]
      exact mul_lt_mul_of_pos_left (P.small (address h)) hd
  · rintro (k | h) (l | g) hne
    · exact hPair k.property l.property (fun he => hne (congrArg Sum.inl (Subtype.ext he)))
    · exact hClear k.val k.property g.1 g.2
    · exact (hClear l.val l.property h.1 h.2).symm
    · change Disjoint (P.physicalBall (p h) d (address h)) (P.physicalBall (p g) d (address g))
      by_cases he : h.1 = g.1
      · have hp : p h = p g := congrArg (fun v : MainPilotSite n => v.center c s S) he
        have ha : address h ≠ address g := by
          intro ha
          have hh : h.2 = g.2 := congrArg (fun k : PilotHead D => k.2) ha
          exact hne (congrArg Sum.inr (Prod.ext he hh))
        exact P.physicalBall_separated hd ha (Or.inl hp)
      · rcases hSpacing he with ⟨hp, hpreset⟩ | hsep
        · exact P.physicalBall_separated hd (fun ha => hpreset (congrArg Prod.fst ha)) (Or.inl hp)
        · apply Disjoint.mono (P.physicalBall_cap (p h) hd (address h))
            (P.physicalBall_cap (p g) hd (address g))
          exact Metric.ball_disjoint_ball (by change _ ≤ dist (p h) (p g); linarith)

/-- Mark the simultaneous two-preset placement. -/
theorem MainPilotLayout.marked (L : MainPilotLayout T s n) (P : TrialHeadPacking)
    (preset : MainPilotSite n → Fin 2)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j))
      (dualPatternLibrary.pattern (dualPilotIndex (preset v) j))
      (v.center c s S) (c.length * cell S n))
    (hSpacing : MainPilotSpacing c s S preset)
    (hWorking : MainWorkingPlacement P T s S preset) :
    Lab.marked T S n s L.grid :=
  L.marked_of_library P preset hPlacement
    (fun i => L.headShape preset hPlacement (.relay i)) hSpacing hWorking

private theorem scaled_link (c : Constants) (S : ℝ) (n : ℕ) :
    c.length * link S n = 10 * (c.length * cell S n) := by unfold cell; ring

private theorem relay_center_eq (c : Constants) (S : ℝ) (i : Fin (n + 1)) :
    MainPilotSite.center c s S (.relay i) = ((i.val : ℝ) * (c.length * link S n)) • axis 2 := by
  simp only [MainPilotSite.center, gridPoint, smul_smul]
  ring_nf

theorem relay_center_zero (c : Constants) (S : ℝ) :
    MainPilotSite.center c s S (.relay (0 : Fin (n + 1))) = 0 := by
  simp [relay_center_eq]

theorem relay_center_last (c : Constants) (S : ℝ) (hn : 0 < n) :
    MainPilotSite.center c s S (.relay (Fin.last n)) = c.length • (S • axis 2) := by
  rw [relay_center_eq, smul_smul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Fin.val_last, link]
  have h : (n : ℝ) * (c.length * (S / n)) = c.length * S := by field_simp
  rw [h]

theorem relay_gap (hd : 0 < c.length * cell S n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    10 * (c.length * cell S n) ≤
      dist (MainPilotSite.center c s S (.relay i)) (MainPilotSite.center c s S (.relay j)) := by
  let a := c.length * link S n
  have ha : 0 < a := by unfold a; rw [scaled_link]; positivity
  have hnorm : ‖axis 2‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
  have habs : 1 ≤ |(i.val : ℝ) - j.val| := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (by omega : i.val + 1 ≤ j.val)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (by omega : j.val + 1 ≤ i.val)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [← scaled_link, relay_center_eq, relay_center_eq, dist_eq_norm, ← sub_smul,
    norm_smul, hnorm, mul_one, Real.norm_eq_abs]
  change a ≤ |(i.val : ℝ) * a - (j.val : ℝ) * a|
  rw [← sub_mul, abs_mul, abs_of_pos ha]
  exact le_mul_of_one_le_left ha.le habs

private theorem writer_source_gap (hw : s.trial = .writer) (hd : 0 < c.length * cell S n)
    {v : MainPilotSite n} (hv : v ≠ .source) :
    10 * (c.length * cell S n) ≤
      dist (MainPilotSite.center c s S (.source : MainPilotSite n)) (v.center c s S) := by
  let a := c.length * link S n
  have ha : 0 < a := by unfold a; rw [scaled_link]; positivity
  have hsource : MainPilotSite.center c s S (.source : MainPilotSite n) 0 = a := by
    simp [MainPilotSite.center, sourcePoint, hw, smul_add, PiLp.smul_apply, a, axis,
      EuclideanSpace.single]
  have hv0 : v.center c s S 0 = 0 := by
    cases v with
    | source => exact (hv rfl).elim
    | terminal =>
      simp [MainPilotSite.center, readPoint, hw, PiLp.smul_apply, axis, EuclideanSpace.single]
    | relay i =>
      simp [MainPilotSite.center, gridPoint, PiLp.smul_apply, axis, EuclideanSpace.single]
  rw [← scaled_link, dist_eq_norm]
  change a ≤ ‖MainPilotSite.center c s S (.source : MainPilotSite n) - v.center c s S‖
  have h := PiLp.norm_apply_le (MainPilotSite.center c s S (.source : MainPilotSite n)
    - v.center c s S) (0 : Axis)
  simpa only [PiLp.sub_apply, hsource, hv0, sub_zero, Real.norm_eq_abs, abs_of_pos ha] using h

/-- Use the first preset at the source and terminal and the second at all relays. -/
def mainPilotPreset : MainPilotSite n → Fin 2
  | .source | .terminal => 0
  | .relay _ => 1

/-- On the long and writer grids the only coincident sites are an endpoint
and its adjacent relay. All other centers are separated by a full link. -/
theorem mainPilotPreset_spacing (hs : s.trial = .long ∨ s.trial = .writer)
    (hd : 0 < c.length * cell S n) : MainPilotSpacing c s S (mainPilotPreset (n := n)) := by
  have hn : 0 < n := by
    by_contra! hz
    have hn0 : n = 0 := by omega
    simp [hn0, cell, link] at hd
  let sep (u v : MainPilotSite n) :=
    (u.center c s S = v.center c s S ∧ mainPilotPreset u ≠ mainPilotPreset v) ∨
      10 * (c.length * cell S n) ≤ dist (u.center c s S) (v.center c s S)
  have symm {u v} (h : sep u v) : sep v u := by
    rcases h with ⟨he, hn⟩ | hd
    · exact Or.inl ⟨he.symm, Ne.symm hn⟩
    · exact Or.inr (by rw [dist_comm]; exact hd)
  have hTerminal : MainPilotSite.center c s S (.terminal : MainPilotSite n) =
      MainPilotSite.center c s S (.relay (Fin.last n)) := by
    rw [relay_center_last c S hn]
    rcases hs with hl | hw
    · simp [MainPilotSite.center, readPoint, hl]
    · simp [MainPilotSite.center, readPoint, hw]
  have hEnd (v : MainPilotSite n) (i j : Fin (n + 1))
      (hv : v.center c s S = MainPilotSite.center c s S (.relay i))
      (hPreset : mainPilotPreset v = 0) : sep v (.relay j) := by
    by_cases he : i = j
    · exact Or.inl ⟨he ▸ hv, by rw [hPreset]; exact (by decide : (0 : Fin 2) ≠ 1)⟩
    · exact Or.inr (by rw [hv]; exact relay_gap hd he)
  have hSource (v : MainPilotSite n) (hv : v ≠ .source) : sep .source v := by
    rcases hs with hl | hw
    · have hZero : MainPilotSite.center c s S (.source : MainPilotSite n) =
          MainPilotSite.center c s S (.relay (0 : Fin (n + 1))) := by
        simp [MainPilotSite.center, sourcePoint, hl, gridPoint]
      cases v with
      | source => exact (hv rfl).elim
      | terminal =>
        apply Or.inr
        rw [hZero, hTerminal]
        exact relay_gap hd (fun h => by
          have := congrArg (fun i : Fin (n + 1) => i.val) h
          simp at this
          omega)
      | relay i => exact hEnd .source 0 i hZero rfl
    · exact Or.inr (writer_source_gap hw hd hv)
  intro u v hne
  change sep u v
  cases u with
  | source => exact hSource v (Ne.symm hne)
  | terminal =>
    cases v with
    | source => exact symm (hSource .terminal hne)
    | terminal => exact (hne rfl).elim
    | relay j => exact hEnd .terminal (Fin.last n) j hTerminal rfl
  | relay i =>
    cases v with
    | source => exact symm (hSource (.relay i) hne)
    | terminal => exact symm (hEnd .terminal (Fin.last n) i hTerminal rfl)
    | relay j => exact Or.inr (relay_gap hd (fun he => hne (congrArg MainPilotSite.relay he)))

/-- The chosen two-preset layout fills the library grid and all marked
supports for a long or writer programme with working-ball clearance. -/
theorem MainPilotLayout.long_writer_grid_marked (L : MainPilotLayout T s n)
    (P : TrialHeadPacking) (hs : s.trial = .long ∨ s.trial = .writer)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j))
      (dualPatternLibrary.pattern (dualPilotIndex (mainPilotPreset v) j))
      (v.center c s S) (c.length * cell S n))
    (hWorking : MainWorkingPlacement P T s S (mainPilotPreset (n := n))) :
    dualPatternLibrary.grid T S n s L.grid ∧ Lab.marked T S n s L.grid :=
  ⟨L.libraryGrid dualPatternLibrary mainPilotPreset hPlacement,
    L.marked P mainPilotPreset hPlacement (mainPilotPreset_spacing hs (hPlacement .source 0).1)
      hWorking⟩

private theorem same_dilation {f₁ f₂ g : Slice} {p : Space3} {d : ℝ}
    (h₁ : Dilated f₁ g p d) (h₂ : Dilated f₂ g p d) : f₁ = f₂ := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    ext y
    exact ((h₁.2 y).2 i j).trans ((h₂.2 y).2 i j).symm
  · ext y
    exact ((h₁.2 y).1).trans ((h₂.2 y).1).symm

private theorem dilation_nonzero {f g : Slice} {p : Space3} {d : ℝ}
    (h : Dilated f g p d) (hg : g ≠ 0) : f ≠ 0 := by
  intro hf
  apply hg
  have hAmp : d ^ (-3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h.1 _).ne'
  have hAffine (x : Space3) : d⁻¹ • (p + d • x - p) = x := by
    rw [add_comm p, add_sub_cancel_right, inv_smul_smul₀ h.1.ne']
  have hEntry (i j : Axis) (x : Space3) : g.1.val i j x = 0 := by
    have he := (h.2 (p + d • x)).2 i j
    rw [hf, hAffine] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hAmp
  have hScalar (x : Space3) : g.2 x = 0 := by
    have he := (h.2 (p + d • x)).1
    rw [hf, hAffine] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hAmp
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    ext x
    exact hEntry i j x
  · ext x
    exact hScalar x

/-- Two distinct marked labels cannot carry the same nonzero profile at the
same physical center and scale. -/
theorem repeatedPreset_not_disjointCells {α : Type} {F : α → Slice} {I : Set α}
    {a b : α} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    {g : Slice} {p : Space3} {d : ℝ} (hg : g ≠ 0)
    (hA : Dilated (F a) g p d) (hB : Dilated (F b) g p d) :
    ¬ Library.disjointCells F I d := by
  rintro ⟨a₀, r, hBall, hPair⟩
  have he : F a = F b := same_dilation hA hB
  have hSupport : SliceSupport (F a) (Metric.ball (a₀ b) (r b)) :=
    he.symm ▸ (hBall b hb).2.2
  exact dilation_nonzero hA hg
    (slice_zero_of_disjoint_support (hBall a ha).2.2 hSupport (hPair ha hb hab))

private theorem dual_pattern_nonzero (k : Fin 24) : dualPatternLibrary.pattern k ≠ 0 := by
  intro hz
  have hu := dualPatternLibrary.unit k
  rw [hz] at hu
  simp [flat] at hu

/-- Three coincident pilots force a repeated fiducial in the two-preset library. -/
theorem dualPatternLibrary_grid_not_marked_of_coincident
    {Q : PilotGrid T.modes (T.pilot s) n} (i : Fin (n + 1))
    (hGrid : dualPatternLibrary.grid T S n s Q)
    (hSource : c.length • sourcePoint s S n = c.length • gridPoint S n i)
    (hTerminal : c.length • readPoint s S = c.length • gridPoint S n i) :
    ¬ Lab.marked T S n s Q := by
  intro hMarked
  obtain ⟨hS, hT, hR, hST, hRst, _⟩ := hGrid
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  obtain ⟨q, hq⟩ := hR i
  have hA := ha 0
  have hB := hb 0
  rw [hSource] at hA
  rw [hTerminal] at hB
  let I := places (wiring T S n) s n ∪ heads (T.pilot s) ∪ heads Q.last ∪
    ⋃ j, heads (Q.relay j)
  have hCells : Library.disjointCells T.shapes I (c.length * cell S n) := hMarked.2
  have hmS : T.pilot s 0 ∈ I := Or.inl (Or.inl (Or.inr ⟨0, Or.inl rfl, rfl⟩))
  have hmT : Q.last 0 ∈ I := Or.inl (Or.inr ⟨0, Or.inl rfl, rfl⟩)
  have hmR : Q.relay i 0 ∈ I := Or.inr (Set.mem_iUnion.mpr ⟨i, 0, Or.inl rfl, rfl⟩)
  have hnST : T.pilot s 0 ≠ Q.last 0 := fun he =>
    Set.disjoint_left.mp hST (Set.mem_range_self 0) ⟨0, he.symm⟩
  have hnRS : Q.relay i 0 ≠ T.pilot s 0 := fun he =>
    Set.disjoint_left.mp (hRst i) (Set.mem_range_self 0) (Or.inl ⟨0, he.symm⟩)
  have hnRT : Q.relay i 0 ≠ Q.last 0 := fun he =>
    Set.disjoint_left.mp (hRst i) (Set.mem_range_self 0) (Or.inr ⟨0, he.symm⟩)
  have hpigeon : ∀ k l m : Fin 2, k = l ∨ k = m ∨ l = m := by decide
  rcases hpigeon a b q with he | he | he
  · subst b
    exact repeatedPreset_not_disjointCells hmS hmT hnST (dual_pattern_nonzero _) hA hB hCells
  · subst q
    exact repeatedPreset_not_disjointCells hmR hmS hnRS (dual_pattern_nonzero _) (hq 0) hA hCells
  · subst q
    exact repeatedPreset_not_disjointCells hmR hmT hnRT (dual_pattern_nonzero _) (hq 0) hB hCells

/-- The sender and receiver each put the source, terminal and a relay in one
cell. A third preset is required to mark either of these grids. -/
theorem dualPatternLibrary_grid_not_marked_sender_receiver
    {Q : PilotGrid T.modes (T.pilot s) n} (hGrid : dualPatternLibrary.grid T S n s Q)
    (hs : s.trial = .sender ∨ s.trial = .receiver) :
    ¬ Lab.marked T S n s Q := by
  have hd : 0 < c.length * cell S n := ((hGrid.1).choose_spec 0).1
  have hn : 0 < n := by
    by_contra! hz
    have hn0 : n = 0 := by omega
    simp [hn0, cell, link] at hd
  rcases hs with hs | hs
  · apply dualPatternLibrary_grid_not_marked_of_coincident (0 : Fin (n + 1)) hGrid
    · simp [sourcePoint, gridPoint, hs]
    · simp [readPoint, gridPoint, hs]
  · have hLast : c.length • gridPoint S n (Fin.last n) = c.length • (S • axis 2) :=
      relay_center_last (s := s) c S hn
    apply dualPatternLibrary_grid_not_marked_of_coincident (Fin.last n) hGrid
    · rw [hLast, sourcePoint, hs]
    · rw [hLast, readPoint, ite_eq_right (by rw [hs]; decide)]

end QG.Scalar.Laboratory
