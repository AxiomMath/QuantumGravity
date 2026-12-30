import QG.Scalar.Scattering.Transport.FieldGuardAverage
import QG.Scalar.Scattering.Transport.FieldGuardFrame
import QG.Scalar.Scattering.Transport.FieldGuardInverse
import QG.Scalar.Scattering.Transport.FieldGuardSeries

/-! On each occupation the principal gate is the selector applied to
the bounded reciprocal lift. The selector formula runs over the
original ordered triples and its own probability law on frames. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Fields
open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} (b : Guard.Cut x s J)

theorem FieldCutAction.selector : FieldCutAction x (b.M.P (Ici 1)) := by
  intro v hv g n l
  obtain ⟨A, hA⟩ := fieldGuardInverse b n
  obtain ⟨μ, hμ, hSel⟩ := b.separated.2
  let : IsProbabilityMeasure μ := hμ.1
  let u (i : ℕ) := A (v i)
  let a (j i : ℕ) (k : Shell n) := Guard.triples c μ j (x.F.wave n (u i)) k l
  have hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C := fieldCut_bound_op A hv
  refine FieldCutTest.of_guard_series b l _ (fieldCut_bound_op _ hv) a ?_ ?_
  · intro j
    let z (i : ℕ) : GuardShellL2 n := spinCoord (fieldSectorCoordinates x) n l (u i)
    have hz : ∃ C : ℝ, ∀ i, ‖z i‖ ≤ C := by
      obtain ⟨C, hC⟩ := hu
      refine ⟨C, fun i => le_trans ?_ (hC i)⟩
      exact le_of_sq_le_sq (le_hasSum ((fieldSectorCoordinates x).coordinate_sum (u i))
        ⟨n,l⟩ (fun _ _ => sq_nonneg _)) (norm_nonneg _)
    refine (FieldCutTest.guardTriples (c := c) (g := g) μ j l z hz
      (fun Q e => FieldCutTest.guardAverage j Q e l z hz)).congr ?_
    intro i
    have hi := (x.F.valid n (u i)).1 l
    have he : z i = hi.toLp (fun k => x.F.wave n (u i) k l) :=
      Lp.ext ((spinCoord_ae (fieldSectorCoordinates x) (u i) l).trans hi.coeFn_toLp.symm)
    rw [he]
    exact guardTriplesOp_apply_toLp_ae c μ j l (x.F.wave n (u i)) hi
  · intro i
    obtain ⟨hi, y, hy, hw⟩ := hA (v i)
    obtain ⟨y', hy', hsum⟩ := hSel n (u i) hi
    have he : y' = y := QG.Spectral.graphUnique hy' hy
    subst y'
    filter_upwards [hw n le_rfl, hsum n] with k hk hs
    rw [← hk]
    exact hs l

/-- The principal input projection satisfies every moving cut test. -/
theorem FieldCutAction.guard : FieldCutAction x b.Pg := by
  intro v hv g n l
  have hp := FieldCutAction.selector b v hv g n l
  refine (hp.indicator (measurable_sharp c s b.base J n)).congr fun i => ?_
  filter_upwards [b.region.2.2 (v i) n] with k hk
  by_cases h : Guard.sharp c s b.base J k <;> simp [Set.indicator, hk, h]

end QG.Scalar.Scattering
