import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedBodies
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedFeed

/-! The original low, high and stored body axes from the physical
particle/radial energy identification, before terminal factor registration. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.ScalarModel hiding axis
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPreassignedBodies

open QG.Canonical.BH.IdleLaw (Bodies Feed Live)
open PhysicalBodyAxes (LowAxes LargeAxes)
open PhysicalFillingOpening (HighLevel FillingAxes)
open PhysicalInstalledStoredFrame (Family)
open PhysicalInstalledPartnerBody (Assembly fixedIndex level)
open PhysicalHighBodyInstalled (FillingInput)
open PhysicalInstalledStoredInterior (Stage)
open PhysicalStationaryLevelFilling (MeshFilling)
open private axis axis_basis vacuum_rotation high_ne_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes
open private cast_reads from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStoredBodyTransport

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

/-- The only action of the energy identification used to turn the
physical Fock singlets into the original body singlets. -/
def EnergyRotation (x : Realized c) : Prop :=
  ∀ (A : Lorentz), A.L (1,0) = (1,0) → ∀ v : x.H.E,
    x.energyMap (x.F.boost A v) = x.F.boost A (x.energyMap v)

/-- The actual particle and radial rest-rotation laws imply the required
law of the original energy identification. -/
theorem energyRotation_of_particle_radial (particle radial : Unitary x.H x.H)
    (hE : x.energyMap = particle.symm.trans radial)
    (hParticle : ∀ (A : Lorentz), A.L (1,0) = (1,0) → ∀ v : x.H.E,
      particle (x.F.boost A v) = x.F.boost A (particle v))
    (hRadial : ∀ (A : Lorentz), A.L (1,0) = (1,0) → ∀ v : x.H.E,
      radial (x.F.boost A v) = x.F.boost A (radial v)) : EnergyRotation x := by
  intro A hA v
  have hi (u : x.H.E) :
      particle.symm (x.F.boost A u) = x.F.boost A (particle.symm u) := by
    apply particle.injective
    rw [particle.apply_symm_apply, hParticle A hA, particle.apply_symm_apply]
  rw [hE]
  simp only [LinearIsometryEquiv.trans_apply, hi, hRadial A hA]

/-- The particle/radial clause of the original factor interface supplies
the same energy action independently of its remaining clauses. -/
theorem energyRotation_of_factors (hE : x.energyMap = f.particle.symm.trans f.radial) :
    EnergyRotation x :=
  energyRotation_of_particle_radial f.particle f.radial hE
    ((f.symmetries _ (by simp)).2.2.2.2) ((f.symmetries _ (by simp)).2.2.2.2)

theorem singlet_of_rotation (hE : EnergyRotation x) {v : x.H.E}
    (hv : BodyPlacement.RotationSinglet x v) : Body.singlet x v := by
  intro A hA
  rw [x.Q.action, ← hE A hA, x.energyMap.symm_apply_apply]
  exact hv A hA

section Axes

variable {τ C Cf : ℝ} (L : LowAxes x s) (U : LargeAxes P p τ C) (hE : EnergyRotation x)
  (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))

/-- Assemble the same vacuum, two-tensor and occupied high axes on the
original opening. Only the proof of the low singlet uses the energy map. -/
def assemble : Bodies p P where
  C := C
  τ := τ
  range := hr
  axis := axis L U
  basis := axis_basis L U
  empty j := by simp [axis]
  support m hm j n := by
    by_cases h : threshold s < IdleLaw.mass s m
    · simpa [axis, hm.ne', h] using U.support m h j n
    · simpa [axis, hm.ne', h] using (L.low (Nat.pair m j.val)).2.2 n
  singlet m j hm := by
    by_cases h : m = 0
    · have hfixed : BodyPlacement.RotationSinglet x x.o := fun A _ => vacuum_rotation A
      simpa [axis, h] using singlet_of_rotation hE hfixed
    · simpa [axis, h, not_lt_of_ge hm] using singlet_of_rotation hE (L.low (Nat.pair m j.val)).1
  large m _ h := by
    have he : axis L U m = U.axis m h := by
      funext j
      rw [axis, ite_eq_right (high_ne_zero h), dite_eq_left h]
    rw [he]
    exact U.large m h
  low m hm h j := by
    simpa [axis, hm.ne', not_lt_of_ge h] using L.low (Nat.pair m j.val)

/-- The weakening preserves the entire canonical body, including its
indexed high witnesses, when the original assignment is available. -/
theorem assemble_eq_assigned (hf : Assigned x f) :
    assemble L U hE hr = PhysicalBodyAxes.assemble L U hf hr := rfl

/-- The literal filling, hard shell and fixed stored partner survive
the same dependent transport as in the original assembler. -/
theorem level_reads (i : HighLevel s) :
    (level (assemble L U hE hr) i).filling = (U.large i.1 i.2).filling ∧
    (level (assemble L U hE hr) i).hard = (U.large i.1 i.2).hard ∧
    (level (assemble L U hE hr) i).partner = (U.large i.1 i.2).partner := by
  have ha : axis L U i.1 = U.axis i.1 i.2 := by
    funext j
    rw [axis, ite_eq_right (high_ne_zero i.2), dite_eq_left i.2]
  exact cast_reads (P := P) ha (U.large i.1 i.2)

variable {T : Family P τ C}

/-- The original normalized filling and the fixed stored slice give the
same canonical full installed angular partner. -/
private theorem assembly_of_largeAxes (M : FillingAxes p P τ Cf)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf) (narrow : Cf ≤ C)
    (hFill : ∀ i : HighLevel s, (U.large i.1 i.2).filling = M.column i)
    (hPartner : ∀ i : HighLevel s, ∀ j,
      (U.large i.1 i.2).partner j = T.column i (fixedIndex P)) :
    Assembly (assemble L U hE hr) T Cf where
  geometry := geometry
  narrow := narrow
  filled i j := by
    rw [(level_reads L U hE hr i).1, hFill i]
    exact M.filling i j
  same i j k := by
    rw [(level_reads L U hE hr i).1, hFill i]
    exact M.same i j k
  distinct i i' h j k := by
    rw [(level_reads L U hE hr i).1, (level_reads L U hE hr i').1, hFill i, hFill i']
    exact M.distinct i i' h j k
  base_partner i j := by
    rw [(level_reads L U hE hr i).2.2]
    exact hPartner i j

private def fillingInput_of_largeAxes {rate nCount ext : ℝ} {bd : ℕ → ℝ} (M : FillingAxes p P τ Cf)
    (i : HighLevel s) (hFill : (U.large i.1 i.2).filling = M.column i)
    (V : FillingInput (M.column i) p (mass s i.1) τ rate nCount ext bd) :
    FillingInput (level (assemble L U hE hr) i).filling p (mass s i.1) τ rate nCount ext bd := by
  rw [(level_reads L U hE hr i).1, hFill]
  exact V

/-- The ordinary interior graph reads follow the original normalized
filling, hard shell and full stored frame on the same body. -/
def stage_of_largeAxes {rate nCount ext : ℝ} {bd : ℕ → ℝ} {hard : ℝ → x.H.E}
    (M : FillingAxes p P τ Cf)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf) (narrow : Cf ≤ C)
    (hFill : ∀ i : HighLevel s, (U.large i.1 i.2).filling = M.column i)
    (hPartner : ∀ i : HighLevel s, ∀ j,
      (U.large i.1 i.2).partner j = T.column i (fixedIndex P))
    (hHard : ∀ i : HighLevel s, (U.large i.1 i.2).hard = hard (mass s i.1))
    (fillingRead : ∀ i : HighLevel s, FillingInput (M.column i) p (mass s i.1) τ rate nCount ext bd) :
    Stage p P τ C rate nCount ext bd hard where
  bodies := assemble L U hE hr
  narrowness := rfl
  bandBudget := rfl
  storedFrame := T
  fillingBudget := Cf
  assembly := assembly_of_largeAxes L U hE hr M geometry narrow hFill hPartner
  fillingRead i := fillingInput_of_largeAxes L U hE hr M i (hFill i) (fillingRead i)
  hard_eq i := ((level_reads L U hE hr i).2.1).trans (hHard i)

/-- The old and weakened constructions give the same entire stage for
the same supplied high axes and stored frame. -/
theorem stage_eq_assigned {rate nCount ext : ℝ} {bd : ℕ → ℝ} {hard : ℝ → x.H.E}
    (hf : Assigned x f) (M : FillingAxes p P τ Cf)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf) (narrow : Cf ≤ C)
    (hFill : ∀ i : HighLevel s, (U.large i.1 i.2).filling = M.column i)
    (hPartner : ∀ i : HighLevel s, ∀ j,
      (U.large i.1 i.2).partner j = T.column i (fixedIndex P))
    (hHard : ∀ i : HighLevel s, (U.large i.1 i.2).hard = hard (mass s i.1))
    (fillingRead : ∀ i : HighLevel s, FillingInput (M.column i) p (mass s i.1) τ rate nCount ext bd) :
    stage_of_largeAxes L U hE hr M geometry narrow hFill hPartner hHard fillingRead =
      PhysicalStoredBodyTransport.stage_of_largeAxes L U hf hr M geometry narrow hFill hPartner hHard
        fillingRead := rfl

end Axes

section Installed

variable {τ C Cf rate count exteriorRadius : ℝ} {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

/-- The normalized physical filling and stored frame at one opening. -/
structure Installed (M : MeshFilling p P τ Cf rate count exteriorRadius bound)
    (hE : EnergyRotation x) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)) (hard : ℝ → x.H.E) where
  stage : Stage p P τ C rate count exteriorRadius bound hard
  large : LargeAxes P p τ C
  bodies_eq : stage.bodies = assemble (PhysicalLowBodyRotation.lowAxes B.H s x) large hE hr
  filling_eq : ∀ m hh j, (large.large m hh).filling j = M.axes.column ⟨m, hh⟩ j

/-- Use the original stored frame selection and the fixed hard family. -/
theorem exists_installed (M : MeshFilling p P τ Cf rate count exteriorRadius bound)
    (hE : EnergyRotation x) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
    (hNarrow : Cf ≤ C) (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf)
    (hPorts : 7 * P.ports.C < C) (hMesh : P.d.C < C)
    (hHard : ∀ m > 0, BodyPlacement.Hard x b m τ C (hard m)) :
    Nonempty (Installed M hE hr hard) := by
  obtain ⟨T⟩ := PhysicalInstalledStoredFrame.exists_family (P := P) (τ := τ) hPorts hMesh
  obtain ⟨U, hH, hU⟩ := PhysicalHighFillingGram.install_axes_with_hard M.axes
    (T.baseStored p (fixedIndex P)) geometry hNarrow hard hHard
  let L := PhysicalLowBodyRotation.lowAxes B.H s x
  let W := stage_of_largeAxes (T := T) L U hE hr M.axes geometry hNarrow
    (fun i => funext fun j => (hU i.1 i.2 j).1) (fun i j => (hU i.1 i.2 j).2)
    (fun i => hH i.1 i.2) (fun i => Classical.choice (M.level i).interiorInput)
  exact ⟨⟨W, U, rfl, fun m hh j => (hU m hh j).1⟩⟩

/-- Reuse the very same chosen witness in the original interface once the
full factor assignment is available. -/
def Installed.toAssigned {M : MeshFilling p P τ Cf rate count exteriorRadius bound}
    {hE : EnergyRotation x} {hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)}
    (I : Installed M hE hr hard) (hf : Assigned x f) :
    PhysicalInstalledFillingBodies.Installed M hf hr hard :=
  ⟨I.stage, I.large, I.bodies_eq.trans (assemble_eq_assigned _ _ _ _ hf), I.filling_eq⟩

end Installed

section Stationary

open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalHighFillingGram (partner_axis_restore_inner_eq_zero_of_axes)

variable {τ C Cf rate count exteriorRadius : ℝ} {bound : ℕ → ℝ} {hard : ℝ → x.H.E}
  (A : PhysicalStationaryOpening.Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- The actual registered stationary coefficient Gram on the original
feed follows from the normalized body and its restored filling Gram. -/
theorem installed_sameArmGram
    (M : MeshFilling p O τ Cf rate count exteriorRadius bound)
    {hE : EnergyRotation x} {hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)} (I : Installed M hE hr hard)
    (geo : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hBodies : G.bodies = I.stage.bodies) (hw : Windows key.val G.bodies.C) (hj : 25 ≤ key.val.1) :
    SameArmGram A key G := by
  let L := PhysicalLowBodyRotation.lowAxes B.H key.val x
  let W := assemble L I.large hE hr
  have hW : G.bodies = W := hBodies.trans I.bodies_eq
  have hτ : G.bodies.τ = τ := congrArg (fun V => V.τ) hW
  have hC : G.bodies.C = C := congrArg (fun V => V.C) hW
  have ⟨hTravel, hBand⟩ := PhysicalHighBodyTravelCut.atKey A key G hj hw
  refine PhysicalStationarySameArmGram.sameArmGram A key G hw ?low hTravel hBand ?high
  case low =>
    intro m j hm hl
    rw [hW]
    change axis L I.large m j = _
    rw [axis, ite_eq_right hm.ne', dite_eq_right (not_lt_of_ge hl)]
    rfl
  case high =>
    intro m m' j j' hh hh' hne l l' X X'
    have hFill (V : Bodies p O) (h : V = W) :
        let Q : FillingAxes p O V.τ Cf := (congrArg (fun V : Bodies p O => V.τ) h).symm ▸ M.axes
        ∀ q hq hq' i, (V.large q hq hq').filling i = Q.column ⟨q,hq'⟩ i := by
      subst V
      dsimp only
      intro q hq hq' i
      exact (congrFun (level_reads L I.large hE hr ⟨q,hq'⟩).1 i).trans (I.filling_eq q hq' i)
    let Q : FillingAxes p O G.bodies.τ Cf := hτ.symm ▸ M.axes
    have hgeo : PhysicalLargeBodyOpening.Geometry (s := key.val) G.bodies.τ G.bodies.C Cf := by
      rw [hτ, hC]
      exact geo
    have hQ : ∀ {i i' : HighLevel key.val} {j : Fin (dimension (O).d i.1)}
        {j' : Fin (dimension (O).d i'.1)}, (i, j.val) ≠ (i', j'.val) → ∀ X X' : Space3,
        ⟪restore x 0 X (Q.column i j), restore x 0 X' (Q.column i' j')⟫_ℂ = 0 := by
      generalize hτ.symm = he at Q
      cases he
      exact M.restore_inner_eq_zero
    exact partner_axis_restore_inner_eq_zero_of_axes G Q hQ hgeo (hFill G.bodies hW)
      (Nat.pos_of_ne_zero (high_ne_zero hh)) (Nat.pos_of_ne_zero (high_ne_zero hh'))
      hh hh' j j' hne l l' X X'

section Source

open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalSelectedFeed (Front inputs source_axes)
open QG.Canonical.BH.IdleLaw (Exit)

variable {a : QG.Canonical.BH.Inputs B} {calibration : IncidentCalibration.OnInputs a}
  [∀ k : Live B, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
  [∀ k : Live B, SFinite (a.released.placement (r k.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (U : ∀ k : Live B, FeedInputs (p := p) calibration A k)

/-- Read the same Gram on the actual stationary source obtained by
mounting the original front and dated exit on this chosen body. -/
theorem source_sameArmGram
    (M : MeshFilling p O τ Cf rate count exteriorRadius bound)
    {hE : EnergyRotation x} {hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)} (I : Installed M hE hr hard)
    (front : Front calibration A key) (exit : Exit O)
    (hSource : U key = inputs front I.stage exit)
    (geo : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hw : Windows key.val (source reads U key).bodies.C) (hj : 25 ≤ key.val.1) :
    SameArmGram A key (source reads U key) :=
  installed_sameArmGram A key _ M I geo (source_axes reads U front I.stage exit hSource).1 hw hj

end Source

end Stationary

section Selected

open PhysicalSelectedFilling (StageFilling table_meshFilling)
open PhysicalSelectedBodyWidth (width width_gt_ports opening_bounds)
open PhysicalCommonStageInterior (Fixed)
open PhysicalStationaryOpening (SignedTail EarlyRoundedDefaults)

universe u

variable {τ angle quality : ℝ} {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  (W : ∀ k, StageFilling B p τ k)

/-- The normalized filling and localized hard shell of the original
signed draw select the same physical stored-body stage before registration. -/
theorem table_installed
    (S : SignedTail.{u} B angle quality gap δ hmesh ready)
    (V : ∀ k, Fixed B p τ k (S.design k) (W k).rate (W k).count
      (W k).exteriorRadius (W k).bound)
    (defaults : EarlyRoundedDefaults S.tail) {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hf : charts.floor ≤ B.clock.s.floor) (key : Live B)
    (hlate : S.tail.floor ≤ key.val.1)
    (hReady : let k := S.tail.stage key.val.1
      (W k).Ready (S.design k) key.val.1 ∧ (V k).Ready key.val.1)
    (hE : EnergyRotation x) (hτ : τ ∈ Ioc 0 (1/2048)) :
    let k := S.tail.stage key.val.1
    let C := width k (S.design k) (W k).count
    let P := (S.family defaults charts copy hf).table.atKey key
    ∃ M : MeshFilling p P τ (C / 2) (W k).rate (W k).count (W k).exteriorRadius (W k).bound,
      ∃ hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048), Nonempty (Installed M hE hr (V k).hard) := by
  let k := S.tail.stage key.val.1
  let D := S.design k
  let C := width k D (W k).count
  have hC : 1 < C := (by norm_num : (1 : ℝ) < 392).trans (width_gt_ports k D (W k).count)
  obtain ⟨M⟩ := table_meshFilling W S defaults charts copy hf key hlate hReady.1
  obtain ⟨hPorts, hMesh, _⟩ := opening_bounds (S.family defaults charts copy hf)
    (S.tail.select key hlate).val (S.family_input defaults charts copy hf key hlate) (W k).count
  exact ⟨M, ⟨hC, hτ⟩, exists_installed M hE ⟨hC, hτ⟩ (by linarith)
    (hReady.1.1.keys key rfl).2 hPorts hMesh (V k).hard_physical⟩

end Selected

end QG.Scalar.Microscopic.PhysicalPreassignedBodies
