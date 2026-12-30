import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedStationaryFamily
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalArrivalOrientation

/-! The original ordered stage menu on the full admitted orientation space. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open PhysicalShapeDemand (LiveKey)
open StationaryFirstZeroTrace

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

section Menu

variable {s : IdleLaw.Setting} {d : Mesh s} {gap : ℝ}

/-- Test the complete orientation space by its identity. The original
entrance into the initial body, frame measure and menu are retained. -/
def OrderedStageMenu.fullOrientation (U : Entrance B d) (hpos : 0 < U.orient)
    (margin : Real.log (U.orient : ℝ) + gap * r s.1 ^ 2 ≤ d.rate * mass s (entry d B) ^ 2)
    (levels : Finset ℕ) (upper : ∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels)
    (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert) {κ : Type u} [Fintype κ]
    (menu : OriginalMenu (fun m : levels => dimension d m.val) (r s.1) U.frames.μ fibre κ)
    (accuracy : 3 ≤ menu.accuracy) : OrderedStageMenu.{u} B d gap := by
  letI : Nonempty (Fin U.orient) := ⟨⟨0, hpos⟩⟩
  have hreal : (0 : ℝ) < U.orient := Nat.cast_pos.mpr hpos
  exact
    { entrance := U
      space := Dits U.orient
      enter := LinearIsometry.id
      entropy := Real.log (U.orient : ℝ)
      rank := by simp only [Dits, finrank_euclideanSpace_fin, Real.exp_log hreal, le_refl]
      rankGap := margin
      levels := levels
      upper := upper
      fibre := fibre
      Supplement := κ
      menu := menu
      accuracy := accuracy }

theorem OrderedStageMenu.fullOrientation_surjective (U : Entrance B d) (hpos : 0 < U.orient)
    (margin : Real.log (U.orient : ℝ) + gap * r s.1 ^ 2 ≤ d.rate * mass s (entry d B) ^ 2)
    (levels : Finset ℕ) (upper : ∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels)
    (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert) {κ : Type u} [Fintype κ]
    (menu : OriginalMenu (fun m : levels => dimension d m.val) (r s.1) U.frames.μ fibre κ)
    (accuracy : 3 ≤ menu.accuracy) :
    Function.Surjective (OrderedStageMenu.fullOrientation U hpos margin levels upper fibre menu accuracy).enter :=
  fun v => ⟨v, rfl⟩

theorem OrderedStageMenu.finrank_eq_orientation (M : OrderedStageMenu B d gap)
    (hsurj : Function.Surjective M.enter) :
    Module.finrank ℂ M.space.E = M.entrance.orient := by
  let e := LinearEquiv.ofBijective M.enter.toLinearMap ⟨M.enter.injective, hsurj⟩
  simpa only [Dits, finrank_euclideanSpace_fin] using e.finrank_eq

/-- The entropy margin used by the selected menu covers the entire actual
orientation rank whenever its tested entrance is surjective. -/
theorem OrderedStageMenu.fullOrientation_rankGap (M : OrderedStageMenu B d gap)
    (hsurj : Function.Surjective M.enter) :
    Real.log (M.entrance.orient : ℝ) + gap * r s.1 ^ 2 ≤ d.rate * mass s (entry d B) ^ 2 := by
  have hcard := M.finrank_eq_orientation hsurj
  have hpos : 0 < M.entrance.orient := hcard ▸ Module.finrank_pos
  have hrank : (M.entrance.orient : ℝ) ≤ Real.exp M.entropy := hcard ▸ M.rank
  have hlog := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mpr hrank
  linarith only [hlog, M.rankGap]

/-- The original binding load supplies the logarithmic orientation count if the full
orientation embeds into that old register. A capacity comparison at the realized key then
gives the margin for the identity menu. -/
theorem fullOrientation_margin_of_originalLoad {R ε loss : ℝ} {i : Bool}
    {Occ : QG.Canonical.BH.Occupation B} {hR : R ≥ Occ.first}
    {frame : Sides x R} {cut : Submodule ℂ frame.Z.E} [cut.HasOrthogonalProjection]
    {n : ℕ} {sections : Fin n → frame.Z.E} {loadMesh : QG.ScalarModel.BH.Driven.Mesh} {s₀ : ℕ}
    (L : QG.Scalar.Binding.OrderedEntrance.LoadInputs frame cut Occ i hR loadMesh s₀ ε loss sections)
    (U : Entrance B d) (intoOld : Iso (Dits U.orient) (Dits L.old))
    (capacity : R ^ 2 * (QG.Canonical.BH.oldEntropy B.pair F i 120 + ε) + gap * r s.1 ^ 2
      ≤ d.rate * mass s (entry d B) ^ 2) :
    Real.log (U.orient : ℝ) + gap * r s.1 ^ 2 ≤ d.rate * mass s (entry d B) ^ 2 :=
  (add_le_add (PhysicalArrival.log_orientation_of_originalLoad L U intoOld) le_rfl).trans capacity

end Menu

/-- At each fixed mesh the original menus must fit the signed budget
and their tested entrances must cover their full orientation spaces. -/
def FullSignedStageSupply (B : QG.Canonical.BH.System w f J F) (A : ℝ) (gap : ℕ → ℝ)
    (hmesh : mesh B.clock.s) : Prop :=
  ∀ (k : ℕ) (D : StageDesign), D.A = A →
    ∀ᶠ j : ℕ in atTop, ∀ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
      letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
      ∀ L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val,
      ∃ M : ∀ l, OrderedStageMenu.{u} B (D.mesh (L l) k) (gap k),
        (∀ l, Function.Surjective (M l).enter) ∧
        (∑ l, (M l).menu.signedRejection) ≤ 1 / 8

theorem FullSignedStageSupply.toSignedStageSupply {A : ℝ} {gap : ℕ → ℝ} {hmesh : mesh B.clock.s}
    (supply : FullSignedStageSupply.{u} B A gap hmesh) : SignedStageSupply.{u} B A gap hmesh := by
  intro k D hA
  filter_upwards [supply k D hA] with j h hstep
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  intro L
  obtain ⟨M, _, hM⟩ := h hstep L
  exact ⟨M, hM⟩

/-- The supplemental charges on the very same surjective menus suffice
under the signed scalar and clock budget. -/
theorem FullSignedStageSupply.of_menuCosts {A : ℝ} {gap : ℕ → ℝ} {hmesh : mesh B.clock.s}
    (supply : ∀ (k : ℕ) (D : StageDesign), D.A = A →
      ∀ᶠ j : ℕ in atTop, ∀ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
        letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
        ∀ L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val,
        ∃ M : ∀ l, OrderedStageMenu.{u} B (D.mesh (L l) k) (gap k),
          (∀ l, Function.Surjective (M l).enter) ∧
          (∑ l, ∑ a, (M l).menu.budget a) ≤ ENNReal.ofReal (3 / 32)) :
    FullSignedStageSupply.{u} B A gap hmesh := by
  intro k D hA
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [supply k D hA, hr.eventually_ge_atTop 8] with j hs hR hstep
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  intro L
  obtain ⟨M, hsurj, hM⟩ := hs hstep L
  exact ⟨M, hsurj, liveDyad_signedRejection_le_eighth hR (hmesh.2.2 j).1 hstep
    (fun l => (M l).menu) (fun l => (M l).accuracy) hM⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
