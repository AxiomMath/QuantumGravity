import QG.Scalar.Laboratory.Controls.TripleMainPilot

/-! Finite working-rail templates and placement on the main grid. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

private theorem axis_one_norm : ‖axis 1‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

private def workingPocketCenter : Space3 := (-3 / 8 : ℝ) • axis 1

private abbrev WorkingPocket : Set Space3 := Metric.ball workingPocketCenter (1 / 100)

private theorem workingPocket_cell : WorkingPocket ⊆ Metric.ball 0 (0.4 : ℝ) := by
  intro x hx
  have hCenter : dist workingPocketCenter 0 = (3 / 8 : ℝ) := by
    rw [dist_zero_right, workingPocketCenter, norm_smul, axis_one_norm, Real.norm_eq_abs]
    norm_num
  apply Metric.mem_ball.mpr
  have hx' := Metric.mem_ball.mp hx
  linarith [dist_triangle x workingPocketCenter 0]

private def railStep (m : ℕ) : ℝ := (1 / 200) / ((m : ℝ) + 1)

private theorem railStep_pos (m : ℕ) : 0 < railStep m := by unfold railStep; positivity

private def railOffset {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) * railStep m

/-- The unit-cell center of a numbered working profile. -/
def workingRailCenter {m : ℕ} (i : Fin m) : Space3 :=
  (-3 / 8 + railOffset i) • axis 1

/-- The unit-cell support radius at this finite number of labels. -/
def workingRailRadius (m : ℕ) : ℝ := railStep m / 3

private theorem workingRailRadius_pos (m : ℕ) : 0 < workingRailRadius m :=
  div_pos (railStep_pos m) (by norm_num)

private theorem workingRailRadius_le (m : ℕ) : workingRailRadius m ≤ 1 / 600 := by
  have h : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  unfold workingRailRadius railStep
  have hStep : (1 / 200 : ℝ) / (↑m + 1) ≤ 1 / 200 :=
    div_le_self (by norm_num) h
  linarith

private theorem offset_le {m : ℕ} (i : Fin m) : railOffset i ≤ 1 / 200 := by
  have h : (i.val : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (show i.val ≤ m + 1 by omega)
  unfold railOffset railStep
  have hp : 0 < (m : ℝ) + 1 := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  calc
    (i.val : ℝ) * (1 / 200) ≤ ((m : ℝ) + 1) * (1 / 200) :=
      mul_le_mul_of_nonneg_right h (by norm_num)
    _ = (1 / 200) * ((m : ℝ) + 1) := mul_comm _ _

private theorem workingRail_in_pocket {m : ℕ} (i : Fin m) :
    Metric.ball (workingRailCenter i) (workingRailRadius m) ⊆ WorkingPocket := by
  intro x hx
  have hMove : dist (workingRailCenter i) workingPocketCenter = railOffset i := by
    rw [dist_eq_norm, workingRailCenter, workingPocketCenter, ← sub_smul,
      add_sub_cancel_left, norm_smul, axis_one_norm, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (show 0 ≤ railOffset i from mul_nonneg (Nat.cast_nonneg _) (railStep_pos m).le)]
  have h := Metric.mem_ball.mp hx
  apply Metric.mem_ball.mpr
  linarith [dist_triangle x (workingRailCenter i) workingPocketCenter,
    offset_le i, workingRailRadius_le m]

private theorem workingRail_pairwise {m : ℕ} :
    Pairwise (fun i j : Fin m =>
      Disjoint (Metric.ball (workingRailCenter i) (workingRailRadius m))
        (Metric.ball (workingRailCenter j) (workingRailRadius m))) := by
  intro i j hij
  have hD : 1 ≤ |(i.val : ℝ) - j.val| := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hp := railStep_pos m
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, workingRailCenter, workingRailCenter, ← sub_smul,
    show -3 / 8 + railOffset i - (-3 / 8 + railOffset j) = railOffset i - railOffset j by ring,
    norm_smul, axis_one_norm, mul_one, Real.norm_eq_abs]
  unfold railOffset workingRailRadius
  rw [← sub_mul, abs_mul, abs_of_pos hp]
  have hd := mul_le_mul_of_nonneg_right hD hp.le
  linarith


private theorem pocket_clears_head (h : PilotHead triplePatternLibrary) :
    Disjoint WorkingPocket (Metric.ball (tripleMainHeadPacking.center h)
      (tripleMainHeadPacking.radius h)) := by
  change Disjoint WorkingPocket (Metric.ball (tripleHeadCenter h) (tripleHeadRadius h))
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have hNorm := PiLp.norm_apply_le (workingPocketCenter - tripleHeadCenter h) (1 : Axis)
  have hCoordinate : workingPocketCenter 1 = (-3 / 8 : ℝ) := by
    norm_num [workingPocketCenter, PiLp.smul_apply, axis, EuclideanSpace.single]
  have hBounds := tripleHeadBounds h
  rw [PiLp.sub_apply, hCoordinate, Real.norm_eq_abs, abs_of_nonpos (by linarith [hBounds.1])]
    at hNorm
  linarith [hBounds.1, hBounds.2]

private theorem workingRail_exists {m : ℕ} (tensor b : Bool) (i : Fin m) :
    ∃ u : Slice, flat u u = 1 ∧
      RailShape u tensor (workingRailCenter i) (workingRailRadius m / 0.4) ∧
      (tensor = true → Screen (screenForm b) u.1) := by
  cases tensor
  · obtain ⟨u, hu, hShape⟩ := exists_scalarRail (workingRailCenter i) (workingRailRadius_pos m)
    exact ⟨u, hu, hShape, by simp⟩
  · obtain ⟨u, hPure, hScreen, hSupport, hUnit⟩ :=
      exists_screenPattern b (workingRailCenter i) (workingRailRadius_pos m)
    refine ⟨u, hUnit, ?_, fun _ => hScreen⟩
    rw [RailShape, show (0.4 : ℝ) * (workingRailRadius m / 0.4) = workingRailRadius m by ring]
    exact ⟨hSupport, hPure, screenForm b, hScreen.choose, screenForm_symm b, hScreen.choose_spec⟩

/-- A normalized scalar derivative or screened TT working rail in one of
any prescribed finite number of disjoint vacant pockets. -/
def workingRail {m : ℕ} (tensor b : Bool) (i : Fin m) : Slice :=
  (workingRail_exists tensor b i).choose

theorem workingRail_spec {m : ℕ} (tensor b : Bool) (i : Fin m) :
    flat (workingRail tensor b i) (workingRail tensor b i) = 1 ∧
    RailShape (workingRail tensor b i) tensor (workingRailCenter i) (workingRailRadius m / 0.4) ∧
    (tensor = true → Screen (screenForm b) (workingRail tensor b i).1) :=
  (workingRail_exists tensor b i).choose_spec

private theorem workingRail_support {m : ℕ} (tensor b : Bool) (i : Fin m) :
    SliceSupport (workingRail tensor b i) (Metric.ball (workingRailCenter i) (workingRailRadius m)) := by
  have h := (workingRail_spec tensor b i).2.1.1
  rwa [show (0.4 : ℝ) * (workingRailRadius m / 0.4) = workingRailRadius m by ring] at h

private def dilatedBall (p : Space3) (d : ℝ) (a : Space3) (r : ℝ) : Set Space3 :=
  Metric.ball (p + d • a) (d * r)

private theorem dilatedBall_preimage (p a : Space3) (r : ℝ) {d : ℝ} (hd : 0 < d) :
    dilatedBall p d a r = (fun x : Space3 => d⁻¹ • (x - p)) ⁻¹' Metric.ball a r := by
  ext x
  simp only [dilatedBall, Metric.mem_ball, mem_preimage, dist_eq_norm]
  have h : d⁻¹ • (x - p) - a = d⁻¹ • (x - (p + d • a)) := by
    rw [show x - (p + d • a) = x - p - d • a by abel]
    simp only [smul_sub, inv_smul_smul₀ hd.ne']
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_lt_iff₀ hd]

private theorem dilatedBall_disjoint (p : Space3) {d : ℝ} (hd : 0 < d)
    {a b : Space3} {r t : ℝ} (h : Disjoint (Metric.ball a r) (Metric.ball b t)) :
    Disjoint (dilatedBall p d a r) (dilatedBall p d b t) := by
  rw [dilatedBall_preimage p a r hd, dilatedBall_preimage p b t hd]
  exact h.preimage _

private theorem workingRail_physical_cap {m : ℕ} (i : Fin m) (p : Space3)
    {d : ℝ} (hd : 0 < d) :
    dilatedBall p d (workingRailCenter i) (workingRailRadius m) ⊆ Metric.ball p (0.4 * d) := by
  have h := (workingRail_in_pocket i).trans workingPocket_cell
  have he : dilatedBall p d 0 0.4 = Metric.ball p (0.4 * d) := by
    simp only [dilatedBall, smul_zero, add_zero, mul_comm d]
  rw [← he, dilatedBall_preimage p _ _ hd, dilatedBall_preimage p _ _ hd]
  exact preimage_mono h


private theorem mainPilot_centres {c : Constants} {s : Program} {S : ℝ} {n : ℕ}
    (hd : 0 < c.length * cell S n) (u v : MainPilotSite n) :
    u.center c s S = v.center c s S ∨
      10 * (c.length * cell S n) ≤ dist (u.center c s S) (v.center c s S) := by
  by_cases he : u = v
  · exact Or.inl (congrArg (MainPilotSite.center c s S) he)
  · exact (tripleMainPilotPreset_spacing hd he).imp And.left id

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {S : ℝ} {n : ℕ}

/-- A single finite bank of working templates may be reused at separate
centres. Slot addresses need to be distinct only within a physical cell,
including the source and terminal when they coincide with a relay. -/
theorem mainWorkingPlacement_of_siteSlots {m : ℕ}
    (hd : 0 < c.length * cell S n)
    (kind : ι → Bool × Bool)
    (site : {k // k ∈ places (wiring T S n) s n} → MainPilotSite n)
    (slot : {k // k ∈ places (wiring T S n) s n} → Fin m)
    (hSlot : ∀ k l, (site k).center c s S = (site l).center c s S → slot k = slot l → k = l)
    (hPlacement : ∀ k : {k // k ∈ places (wiring T S n) s n},
      Dilated (T.shapes k.val)
        (workingRail (kind k.val).1 (kind k.val).2 (slot k))
        ((site k).center c s S) (c.length * cell S n)) :
    MainWorkingPlacement tripleMainHeadPacking T s S (tripleMainPilotPreset (n := n)) := by
  let I := places (wiring T S n) s n
  let d := c.length * cell S n
  let p (k : I) := (site k).center c s S
  let radius := workingRailRadius m
  let a : ι → Space3 := fun k =>
    if hk : k ∈ I then p ⟨k, hk⟩ + d • workingRailCenter (slot ⟨k, hk⟩) else 0
  have hBall (k : ι) (hk : k ∈ I) :
      Metric.ball (a k) (d * radius) = dilatedBall (p ⟨k, hk⟩) d (workingRailCenter (slot ⟨k, hk⟩)) radius := by
    simp only [a, dite_eq_left hk, dilatedBall]
  refine ⟨a, fun _ => d * radius, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨mul_pos hd (workingRailRadius_pos _), ?_, ?_⟩
    · rw [mul_comm d radius]
      exact mul_lt_mul_of_pos_right ((workingRailRadius_le _).trans_lt (by norm_num)) hd
    · rw [hBall k hk]
      exact dilated_sliceSupport (hPlacement ⟨k, hk⟩) (workingRail_support _ _ _)
  · intro k hk l hl hne
    change Disjoint (Metric.ball (a k) (d * radius)) (Metric.ball (a l) (d * radius))
    rw [hBall k hk, hBall l hl]
    rcases mainPilot_centres hd (site ⟨k, hk⟩) (site ⟨l, hl⟩) with he | hDist
    · have he' : p ⟨k, hk⟩ = p ⟨l, hl⟩ := he
      rw [he']
      exact dilatedBall_disjoint _ hd (workingRail_pairwise
        (fun h => hne (congrArg Subtype.val (hSlot ⟨k,hk⟩ ⟨l,hl⟩ he h))))
    · change 10 * d ≤ dist (p ⟨k, hk⟩) (p ⟨l, hl⟩) at hDist
      refine Disjoint.mono (workingRail_physical_cap _ _ hd) (workingRail_physical_cap _ _ hd)
        (Metric.ball_disjoint_ball ?_)
      linarith
  · intro k hk v j
    change Disjoint (Metric.ball (a k) (d * radius))
      (tripleMainHeadPacking.physicalBall (v.center c s S) d (tripleMainPilotPreset v, j))
    rw [hBall k hk]
    rcases mainPilot_centres hd (site ⟨k, hk⟩) v with he | hDist
    · have he' : p ⟨k, hk⟩ = v.center c s S := he
      rw [he']
      exact dilatedBall_disjoint _ hd
        ((pocket_clears_head (tripleMainPilotPreset v, j)).mono_left (workingRail_in_pocket _))
    · change 10 * d ≤ dist (p ⟨k, hk⟩) (v.center c s S) at hDist
      refine Disjoint.mono (workingRail_physical_cap _ _ hd)
        (tripleMainHeadPacking.physicalBall_cap _ hd _) (Metric.ball_disjoint_ball ?_)
      linarith

/-- Number the actual installation labels once and attach each working
label to its physical site. The slot balls then clear every head of the
main grid, including all banks at coincident endpoints. The installed slices
are supplied by their physical dilations from the unit templates. -/
theorem mainWorkingPlacement_of_dilated
    (hd : 0 < c.length * cell S n)
    (kind : ι → Bool × Bool)
    (site : {k // k ∈ places (wiring T S n) s n} → MainPilotSite n)
    (hPlacement : ∀ k : {k // k ∈ places (wiring T S n) s n},
      Dilated (T.shapes k.val)
        (workingRail (kind k.val).1 (kind k.val).2 (Fintype.equivFin ι k.val))
        ((site k).center c s S) (c.length * cell S n)) :
    MainWorkingPlacement tripleMainHeadPacking T s S (tripleMainPilotPreset (n := n)) :=
  mainWorkingPlacement_of_siteSlots hd kind site
    (fun k => Fintype.equivFin ι k.val)
    (fun _ _ _ h => Subtype.ext ((Fintype.equivFin ι).injective h)) hPlacement

/-- Enlarge the library by the selected profile at each finite working slot.
The original pilots keep their tags, shapes, clocks and pose patch. -/
def workingRailLibrary {m : ℕ} (kind : Fin m → Bool × Bool) : Library := by
  let D := triplePatternLibrary
  let F : Fin (34 + m) → Slice :=
    Fin.addCases D.pattern (fun j => workingRail (kind j).1 (kind j).2 j)
  have hOld (i : Fin 34) : F (i.castAdd m) = D.pattern i := Fin.addCases_left i
  let P (i : Fin 3) (j : Fin 10) : Fin (34 + m) := (D.pilot i j).castAdd m
  have hShapes (i : Fin 3) : F ∘ P i = D.pattern ∘ D.pilot i :=
    funext (fun j => hOld (D.pilot i j))
  refine { D with
    count := 34 + m
    pattern := F
    unit := ?_
    compact := ?_
    pilot := P
    rigid := ?_
    inverseSlope := ?_
    continuousRows := ?_
    clockVisible := ?_ }
  · intro j
    induction j using Fin.addCases (m := 34) (n := m) with
    | left i => rw [hOld]; exact D.unit i
    | right i =>
      simp only [F, Fin.addCases_right]
      exact (workingRail_spec _ _ _).1
  · intro j
    induction j using Fin.addCases (m := 34) (n := m) with
    | left i => rw [hOld]; exact D.compact i
    | right i =>
      simp only [F, Fin.addCases_right]
      have h := (workingRail_in_pocket i).trans workingPocket_cell
      have hs := workingRail_support (kind i).1 (kind i).2 i
      exact ⟨hs.1.trans h, fun a b => (hs.2 a b).trans h⟩
  · intro i
    obtain ⟨hInj, hShape, M, hM, hRigid⟩ := D.rigid i
    refine ⟨?_, ?_, M, hM, ?_⟩
    · intro j k hk
      have hVal : (D.pilot i j).val = (D.pilot i k).val :=
        congrArg (fun r : Fin (34 + m) => r.val) hk
      exact hInj (Fin.ext hVal)
    · intro j
      simpa only [P, hOld] using hShape j
    · intro a j k y
      simpa only [P, hOld] using hRigid a j k y
  · intro i a
    rw [hShapes]
    exact D.inverseSlope i a
  · intro i p hp
    rw [hShapes]
    exact D.continuousRows i p hp
  · intro i p hp
    simp only [P, hOld]
    exact D.clockVisible i p hp

theorem workingRailLibrary_old {m : ℕ} (kind : Fin m → Bool × Bool) (i : Fin 34) :
    (workingRailLibrary kind).pattern (i.castAdd m) = triplePatternLibrary.pattern i := by
  simp only [workingRailLibrary, Fin.addCases_left]

theorem workingRailLibrary_slot {m : ℕ} (kind : Fin m → Bool × Bool) (i : Fin m) :
    (workingRailLibrary kind).pattern (i.natAdd 34) = workingRail (kind i).1 (kind i).2 i := by
  simp only [workingRailLibrary, Fin.addCases_right]

theorem workingRailLibrary_pilotAt {m : ℕ} (kind : Fin m → Bool × Bool)
    {ι : Type} {F : ι → Slice} {P : Pilot ι} {p : Space3} {d : ℝ}
    (h : triplePatternLibrary.pilotAt F P p d) :
    (workingRailLibrary kind).pilotAt F P p d := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j => ?_⟩
  change Dilated (F (P j)) ((workingRailLibrary kind).pattern ((triplePatternLibrary.pilot i j).castAdd m)) p d
  rw [workingRailLibrary_old]
  exact hi j

/-- The scalar and screened TT templates satisfy the installed working-rail
test at the supplied addresses. -/
theorem workingRailLibrary_working {m : ℕ} (kind : Fin m → Bool × Bool)
    {ι : Type} {F : ι → Slice} {I : Rails ι} {p : Space3} {d : ℝ}
    (slot : Bool → Bool → Fin m) (hKind : ∀ t b, kind (slot t b) = (t, b))
    (hPlacement : ∀ t b, Dilated (F (I t b)) (workingRail t b (slot t b)) p d) :
    (workingRailLibrary kind).working F I p d := by
  constructor
  · intro b
    refine ⟨(slot false b).natAdd 34, ?_⟩
    rw [workingRailLibrary_slot, hKind]
    exact hPlacement false b
  · intro b
    refine ⟨(slot true b).natAdd 34, ?_⟩
    rw [workingRailLibrary_slot, hKind]
    exact ⟨(workingRail_spec true b _).2.2 rfl, hPlacement true b⟩

theorem workingRailLibrary_grid_of_triple {m : ℕ} (kind : Fin m → Bool × Bool)
    (Q : PilotGrid T.modes (T.pilot s) n) (h : triplePatternLibrary.grid T S n s Q) :
    (workingRailLibrary kind).grid T S n s Q :=
  ⟨workingRailLibrary_pilotAt kind h.1, workingRailLibrary_pilotAt kind h.2.1,
    fun i => workingRailLibrary_pilotAt kind (h.2.2.1 i), h.2.2.2⟩

theorem workingRailLibrary_trialCells_of_triple {m : ℕ} (kind : Fin m → Bool × Bool)
    (z : QG.Canonical.Timing.Check) (side : Rails ι) (Q : QG.Canonical.Timing.TrialGrid T.modes)
    (h : QG.Canonical.Timing.trialCells T triplePatternLibrary z side Q S n) :
    QG.Canonical.Timing.trialCells T (workingRailLibrary kind) z side Q S n := by
  refine ⟨h.1, workingRailLibrary_pilotAt kind h.2.1, fun direct hAlt => ?_⟩
  obtain ⟨hTag, hWork, hPilot, hDisjoint⟩ := h.2.2 direct hAlt
  exact ⟨hTag, hWork, workingRailLibrary_pilotAt kind hPilot, hDisjoint⟩

end QG.Scalar.Laboratory
