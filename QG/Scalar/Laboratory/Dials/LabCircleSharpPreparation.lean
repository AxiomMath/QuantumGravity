import QG.Scalar.Laboratory.Dials.LabCircleStrictGapStock
import QG.Scalar.Laboratory.Dials.LabDialRadiusEnergy

/-! Sharp stock and actual spare preparation for both uses of the common dial. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Step Ordinary pilotShift)

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {O : Ordinary A}
  {T : Columns x.H (Clock r → ℕ)} {m : ℕ} {F : Canonical.Spares.Frame O m}

/-- When the dial rows factor through the installed zero-clock projection,
the normalized pulse transports its preparation error without a loss. -/
theorem ordinaryClockPulse_error_of_columns (B : DialBank x r)
    (hQ : ∀ v, B.Q v ∈ range (T.V 0))
    (hV : ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (C : Circle O S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    {v : x.H.E} (hv : v ∈ range (T.V 0)) :
    ‖ordinaryClockPulse T C s (zeroClockCoordinate T v) - startClock B C s v‖ =
      ‖v - B.Q v‖ := by
  have hPulse : startClock B C s v = ordinaryClockPulse T C s (zeroClockCoordinate T (B.Q v)) := by
    simp only [startClock, ordinaryClockPulse, sum_apply,
      smul_apply, hV, labUncompressedColumn, zeroClockCoordinate,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [hPulse, ← map_sub, ordinaryClockPulse_norm T C hw, ← (T.V 0).norm_map, map_sub,
    zeroClockCoordinate_reconstruct T hv, zeroClockCoordinate_reconstruct T (hQ v)]

private theorem dialPrepared_of_columns (B : DialBank x r)
    (hQ : ∀ v, B.Q v ∈ range (T.V 0))
    (hV : ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (C : Circle O S ε y g t) (hw : 0 < C.weight r) (s : Preset) (σ τ : State x.H)
    (hReset : Canonical.Spares.reset F.toColumns 0 x.o σ)
    (hSeed : ∀ j, pilotShift A y (σ.vec j) ∈ range (T.V 0))
    (hPulse : ∀ j, τ.vec j = ordinaryClockPulse T C s
      (zeroClockCoordinate T (pilotShift A y (σ.vec j))))
    (hPrep : (∑' j, ENNReal.ofReal
      (‖pilotShift A y (σ.vec j) - B.Q (pilotShift A y (σ.vec j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    Canonical.Spares.prepared F B C s τ σ := by
  refine ⟨hReset, ?_⟩
  have hError (j : ℕ) : ‖τ.vec j - startClock B C s (pilotShift A y (σ.vec j))‖ =
      ‖pilotShift A y (σ.vec j) - B.Q (pilotShift A y (σ.vec j))‖ := by
    rw [hPulse]
    exact ordinaryClockPulse_error_of_columns B hQ hV C hw s (hSeed j)
  simp only [hError, hPrep]

/-- The same sharp stock prepares both original resets and compresses the
entire compact dated family. Its actual excited and reflected columns
stay inside the prescribed outer stock cap plus one momentum radius. -/
theorem InstalledDialModes.exists_sharp_prepared_pair_with_profiles
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D R ε η : ℝ} (hGap : d < D) (hε : 0 < ε) (hη : 0 < η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    (σ τ : Bool → State x.H) {L : Bool → ℝ} {y : Bool → Means ι}
    {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ bit, Circle O (L bit) ε (y bit) (g bit) (t bit))
    (hw : ∀ bit, 0 < (C bit).weight r) (s : Bool → Preset)
    (hReset : ∀ bit, Canonical.Spares.reset F.toColumns 0 x.o (σ bit))
    (hSeed : ∀ bit j, let v := pilotShift A (y bit) ((σ bit).vec j)
      v ∈ range (T.V 0) ∧ x.F.energy.P (Iic d) v = v)
    (hPulse : ∀ bit j, (τ bit).vec j =
      ordinaryClockPulse T (C bit) (s bit)
        (zeroClockCoordinate T (pilotShift A (y bit) ((σ bit).vec j))))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z t, profiles z t ∈ range (T.V 0) ∧
      x.F.energy.P (Iic d) (profiles z t) = profiles z t) :
    ∃ B : DialBank x r, B.f = M.f ∧ B.Q ≠ 0 ∧
      Canonical.Spares.disjointClock F B ∧
      (∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) ∧
      (∀ bit, Canonical.Spares.prepared F B (C bit) (s bit) (τ bit) (σ bit)) ∧
      (∀ z, let u := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖u - B.Q.compLp u‖ ≤ η) ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ s k v, x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
        x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
          x.θ.boundary.symmetry.mate (B.V s k v)) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  let u (bit : Bool) (j : ℕ) := pilotShift A (y bit) ((σ bit).vec j)
  have hu (bit : Bool) : HasSum (fun j => ‖u bit j‖ ^ 2) 1 :=
    ((σ bit).trace_one).congr_fun fun j => by
      change ‖pilotShift A (y bit) ((σ bit).vec j)‖ ^ 2 = ‖(σ bit).vec j‖ ^ 2
      rw [(pilotShift A (y bit)).norm_map]
  obtain ⟨P, B, hB, hNonzero, hRange, hCap, hPrep, hProfile, hColumn⟩ :=
    M.exists_bank_prepared_for_profiles_with_columns_of_strictGap a S b hx hL hGap
      u hu hSeed profiles hProfiles hDated hε hη
  have hZero (v : x.H.E) : B.Q v ∈ range (T.V 0) := by
    obtain ⟨z, _, hz⟩ := hRange v
    exact ⟨z, hz⟩
  obtain ⟨hSep, hSmall⟩ := M.forInstalledLowGram B hB
  refine ⟨B, hB, hNonzero, hSep, hSmall, ?_, hProfile, hCap,
    M.columns_energyCutoff_at_radius B hB hCap hradius, hColumn⟩
  intro bit
  exact dialPrepared_of_columns B hZero hColumn (C bit) (hw bit) (s bit) (σ bit) (τ bit)
    (hReset bit) (fun j => (hSeed bit j).1) (hPulse bit) (hPrep bit)

/-- If the cap may depend on the requested errors and profile family,
dense packets prepare both original resets and compress all dated
profiles in one finite bank. The original inputs only use the
zero-clock range. The stock and its ordinary and reflected rows then
have finite sharp energy caps on that same bank. -/
theorem InstalledDialModes.exists_finiteCap_prepared_pair_with_profiles
    (M : InstalledDialModes F r) (P : DialPacketCore T M.f)
    {R ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    (σ τ : Bool → State x.H) {L : Bool → ℝ} {y : Bool → Means ι}
    {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ bit, Circle O (L bit) ε (y bit) (g bit) (t bit))
    (hw : ∀ bit, 0 < (C bit).weight r) (s : Bool → Preset)
    (hReset : ∀ bit, Canonical.Spares.reset F.toColumns 0 x.o (σ bit))
    (hSeed : ∀ bit j, pilotShift A (y bit) ((σ bit).vec j) ∈ range (T.V 0))
    (hPulse : ∀ bit j, (τ bit).vec j =
      ordinaryClockPulse T (C bit) (s bit)
        (zeroClockCoordinate T (pilotShift A (y bit) ((σ bit).vec j))))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z t, profiles z t ∈ range (T.V 0)) :
    ∃ (B : DialBank x r) (D : ℝ), B.f = M.f ∧ B.Q ≠ 0 ∧ 0 ≤ D ∧
      Canonical.Spares.disjointClock F B ∧
      (∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) ∧
      (∀ bit, Canonical.Spares.prepared F B (C bit) (s bit) (τ bit) (σ bit)) ∧
      (∀ z, let u := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖u - B.Q.compLp u‖ ≤ η) ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ s k v, x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
        x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
          x.θ.boundary.symmetry.mate (B.V s k v)) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  let u (bit : Bool) (j : ℕ) :=
    zeroClockCoordinate T (pilotShift A (y bit) ((σ bit).vec j))
  have hReconstruct (bit : Bool) (j : ℕ) :
      T.V 0 (u bit j) = pilotShift A (y bit) ((σ bit).vec j) :=
    zeroClockCoordinate_reconstruct T (hSeed bit j)
  have hu (bit : Bool) : HasSum (fun j => ‖u bit j‖ ^ 2) 1 :=
    ((σ bit).trace_one).congr_fun fun j => by
      rw [← (T.V 0).norm_map (u bit j), hReconstruct, (pilotShift A (y bit)).norm_map]
  have hApprox (z : Z) (t : AddCircle (16 : ℝ)) :
      profiles z t ∈ closure (T.V 0 '' (P.space : Set T.rem.E)) := by
    obtain ⟨v, hv⟩ := hDated z t
    rw [← hv]
    exact mem_closure_image (T.V 0).continuous.continuousAt (P.dense v)
  obtain ⟨B, hB, hNonzero, hRange, hPrep, hProfile, hColumn⟩ :=
    P.exists_bank_prepared_for_profiles_with_columns_within P.space le_rfl M.smooth M.distinct
      u hu (fun _ _ => P.dense _) profiles hProfiles hApprox hε hη
  have hZero (v : x.H.E) : B.Q v ∈ range (T.V 0) := by
    obtain ⟨z, _, hz⟩ := hRange v
    exact ⟨z, hz⟩
  obtain ⟨hSep, hSmall⟩ := M.forInstalledLowGram B hB
  obtain ⟨D, hD, hCap, hRows⟩ := M.columnEnergyCutoff_of_radius B hB hradius
  refine ⟨B, D, hB, hNonzero, hD, hSep, hSmall, ?_, hProfile, hCap, hRows, hColumn⟩
  intro bit
  exact dialPrepared_of_columns B hZero hColumn (C bit) (hw bit) (s bit) (σ bit) (τ bit)
    (hReset bit) (hSeed bit) (hPulse bit) (by simpa only [hReconstruct] using hPrep bit)

end QG.Scalar.Laboratory
