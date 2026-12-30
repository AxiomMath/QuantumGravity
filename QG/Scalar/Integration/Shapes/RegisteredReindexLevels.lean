import QG.Scalar.Integration.Shapes.RegisteredReindexCopies

/-! Identify the installed source levels with the levels of the reindexed copies. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH
open Canonical.BH.IdleLaw (Feed Live Placement Table)
open Canonical.EmissionSpace (Copies)
open QG.Scalar.Microscopic.PhysicalAdmittedDepths (level level_fixed_iff level_project)
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {H : Barrier} {Y : Canonical.BH.System w f J H} {T : Table Y}
    {M : Body.Assignment f QG.Scalar.Binding.radiusCalibration} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}

/-- If the installed source encloses the raw waves, its levels are the projections
onto the closed spans of the reindexed generators. -/
theorem reindexLevels (D : RawCopies x IZ C₀ N)
    (G : ∀ t : Live Y, Feed QG.Scalar.Binding.radiusCalibration (T.atKey t)) (e : D.Key ≃ Live Y)
    (same : D.ReindexData T G e) (E : Placement M T)
    (h : ∀ d j v, v ∈ D.slots d j → E.shifts.IZ v = IZ v)
    (enclosure : ∀ d j v, E.shifts.source.level d (j, true) v = v ↔
      v ∈ closure (Submodule.span ℂ (D.waves d j) : Set x.H.E)) :
    ∃ copies : ∀ t : Live Y, Copies QG.Scalar.Binding.radiusCalibration (T.atKey t).initial
        (G t).bodies.τ (G t).bodies.C (T.atKey t).d (T.atKey t).polygonShapes E.shifts.IZ,
      (∀ q d, (copies (e q)).generators d = (D.copies q).generators d) ∧
      ∀ d j, E.shifts.source.level d (j, true) = level (T := T) (feed := G) copies d j := by
  obtain ⟨copies, keywise, waves⟩ := D.reindexCopies T G e same E.shifts.IZ h
  refine ⟨copies, keywise, ?_⟩
  intro d j
  let P := E.shifts.source.level d (j, true)
  let Q := level (T := T) (feed := G) copies d j
  have hp : Body.project P := E.shifts.source.projection d (j, true)
  have hq : Body.project Q := level_project (T := T) (feed := G) copies d j
  have fixed (v : x.H.E) : P v = v ↔ Q v = v := by
    have hqFixed := level_fixed_iff (T := T) (feed := G) copies d j v
    rw [waves] at hqFixed
    exact (enclosure d j v).trans hqFixed.symm
  change P = Q
  apply range_projection_eq (x := x) (P := P) (Q := Q) ⟨hp.2, hp.1⟩ ⟨hq.2, hq.1⟩
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨P u, (fixed (P u)).mp (DFunLike.congr_fun hp.2 u)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Q u, (fixed (Q u)).mpr (DFunLike.congr_fun hq.2 u)⟩

end QG.Scalar.Integration.RegisteredEmission.RawCopies
