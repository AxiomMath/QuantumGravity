import QG.Scalar.Fields.Probes.Moments.ResponseInitialLateCut
import QG.Scalar.Integration.Placement.RegisteredPlacedClock

/-! Both sides of the placed clock have the initial mixed graph price. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Boson QG.Scalar.Binding QG.Scalar.Microscopic
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.MovingProduct (Cell)
open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary physicalLevels)
open MovingVacancyGeometry (defectReference)
open MovingShiftGraph (HeadBand)
open PhysicalClockFactor (Inputs Q block image cosine sine)
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock

set_option maxHeartbeats 2500000
set_option maxRecDepth 2048

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The two coordinates of the rotated active vector exhaust its Hilbert
norm, including the emitted reserve. -/
theorem response_initial_active_clock_norm_sq
    {S : PhysicalSources x} {E : FactorInputs S} (clock : Inputs E f)
    (j : ℕ) (u : x.H.E) :
    let w := (image clock j).adjoint u
    let a := cosine clock j u - sine clock j w
    let d := sine clock j u + cosine clock j w
    ‖a‖^2 + ‖(clock.defect j).second d‖^2 = ‖(block clock j).activeProjection u‖^2 := by
  intro w a d
  let T := block clock j
  have ha : T.source a = a := by
    change T.source (T.cosine u - T.sine w) = _
    have hc : T.source (T.cosine u) = T.cosine u := DFunLike.congr_fun T.source_cosine u
    have hs : T.source (T.sine w) = T.sine w := DFunLike.congr_fun T.source_sine w
    rw [map_sub, hc, hs]
  have hi : T.source (T.image d) = 0 := DFunLike.congr_fun T.imageApart d
  have hOrth : ⟪a, T.image d⟫_ℂ = 0 := by
    calc
      _ = ⟪T.source.adjoint a, T.image d⟫_ℂ := by
        rw [T.sourceProjection.isSelfAdjoint.adjoint_eq, ha]
      _ = _ := by rw [T.source.adjoint_inner_left, hi, inner_zero_right]
  have hn : ‖T.image d‖ = ‖(clock.defect j).second d‖ := by
    change ‖image clock j d‖ = _
    rw [show image clock j d = f.occupied (factorUnitary E ((clock.defect j).second d)) from
      installedImage_apply f.occupied (factorUnitary E) (clock.defect j).second d,
      f.occupied.norm_map, (factorUnitary E).norm_map]
  have hCols : PhysicalClockFactor.unitary clock (T.activeProjection u) = a + T.image d :=
    PhysicalClockFactor.columns clock j u w
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  rw [← hCols, (PhysicalClockFactor.unitary clock).norm_map, hn] at h
  simpa only [pow_two] using h.symm

variable {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
  {src : PhysicalSources x} {E : FactorInputs src}
  (clock : Inputs E f)
  (cover : ∀ j u,
    let T := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
    T.source.level 0 (j, true) ((clock.defect j).second u) +
      T.source.level 0 (j, false) ((clock.defect j).second u) = (clock.defect j).second u)
  (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
  (D : OccupiedReserve x p n C τ)
  (U : ∀ a : Cell, Between x.H (OccupiedSynthesis.E c n a))
  (hU : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then U a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
  {P : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x P)
  (hOcc : ∀ j v, f.occupied.symm (Q clock j v) =
    (OccupiedColumn.Reserve.column D U hU H j).second v)
  (hτ : τ ≤ 1 / 2)
  (hClock : f.clockRotation = PhysicalClockFactor.unitary clock)
  (hEmission : f.emission = factorUnitary E)

include cover hF hOcc hτ hClock hEmission in
/-- Price the entire active clock extraction after the two literal inverse factors,
including the second input leg in every rotated block. The placement support and radial
fixation are the ones in the clock bound. -/
theorem response_initial_placed_active_clock_mixed_graph
    (source : HeadBand x (fun j v => f.placement (f.binding (Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v) :
    ∃ K ≥ (0 : ℝ), ∀ (v y : x.H.E),
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      Graph (x.F.energy.power (23/15)) pre y →
      ∃ uClock, HasSum (fun j => (block clock j).activeProjection u) uClock ∧
        let out := f.emission.symm (f.occupied.symm (f.clockRotation uClock))
        ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  let V := f.binding.trans f.placement
  let π j := (block clock j).activeProjection
  have hBand : HeadBand x (fun j u => V (π j u)) r := active_band clock V source fix
  obtain ⟨L, hL, hBudget⟩ := response_initial_placed_projection_square V π
    (fun j => (block clock j).activeProjection_project) hBand.lower_pos hBand.fixes
    (q := 23/15) (by norm_num)
  obtain ⟨K, hK, hSeries⟩ := response_initial_clock_columns_mixed_series A G windows S actions
    clock cover FockRows hF D U hU H hτ
  refine ⟨K * L, by positivity, ?_⟩
  intro v y pre u hy
  let w j := (image clock j).adjoint u
  let a j := cosine clock j u - sine clock j (w j)
  let d j := sine clock j u + cosine clock j (w j)
  have ha (j : ℕ) : Q clock j (a j) = a j := by
    let T := block clock j
    change T.source (T.cosine u - T.sine (w j)) = _
    have hc : T.source (T.cosine u) = T.cosine u := DFunLike.congr_fun T.source_cosine u
    have hs : T.source (T.sine (w j)) = T.sine (w j) := DFunLike.congr_fun T.source_sine (w j)
    rw [map_sub, hc, hs]
  have hOccupied (j : ℕ) : f.occupied.symm (a j) =
      (OccupiedColumn.Reserve.column D U hU H j).second (a j) :=
    (congrArg f.occupied.symm (ha j).symm).trans (hOcc j (a j))
  have hNorm (j : ℕ) : ‖(OccupiedColumn.Reserve.column D U hU H j).second (a j)‖^2 +
      ‖(clock.defect j).second (d j)‖^2 = ‖π j u‖^2 := by
    rw [← hOccupied, f.occupied.symm.norm_map]
    exact response_initial_active_clock_norm_sq clock j u
  obtain ⟨out, hSum, z, m, hz, hm, hNormSum⟩ :=
    hSeries a d (L * ‖y‖) (mul_nonneg hL (norm_nonneg _)) (fun I => by
      simp only [hNorm]
      simpa only [V, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, u]
        using hBudget pre y hy I)
  let Z := (f.clockRotation.trans f.occupied.symm).trans f.emission.symm
  have hZ (j : ℕ) : Z (π j u) =
      (OccupiedColumn.Reserve.column D U hU H j).second (a j) + (clock.defect j).second (d j) := by
    change f.emission.symm (f.occupied.symm (f.clockRotation (π j u))) = _
    have hu : π j u = Q clock j u + image clock j (w j) := rfl
    rw [hClock, hEmission, ← hOccupied, hu]
    simpa only [a, d] using (PhysicalClockFactor.relative_columns clock j u (w j)).1
  let uClock := Z.symm out
  have hClockSum : HasSum (fun j => π j u) uClock :=
    ((hSum.congr_fun hZ).map Z.symm Z.symm.continuous).congr_fun
      (fun j => (Z.symm_apply_apply _).symm)
  refine ⟨uClock, hClockSum, z, m, Z.apply_symm_apply out ▸ hz, Z.apply_symm_apply out ▸ hm, ?_⟩
  rwa [mul_assoc]

end QG.Scalar.Fields
