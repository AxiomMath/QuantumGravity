import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTravel

/-! Reconstruction of admissible moving-cell coefficients from screened Bochner sections. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedPack

open MovingCellCoefficients (State)
open MovingCellSections (curry product)

set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (a : Cell) (first N : ℕ)

private def curryIsometry :
    State a c first N →ₗᵢ[ℂ] Lp (MovingCellInternal.internal x.H N).E 2
      (volume : Measure (ℝ × Space3)) where
  toLinearMap := curry x
  norm_map' := MovingSectionSupport.curry_norm x

/-- The adjoint of currying into the internal Bochner section. -/
def pack :
    Lp (MovingCellInternal.internal x.H N).E 2 (volume : Measure (ℝ × Space3)) →L[ℂ]
      State a c first N :=
  (curryIsometry x a first N).toContinuousLinearMap.adjoint

/-- Packing is contractive for the section and coefficient Hilbert norms. -/
theorem pack_norm : ‖pack x a first N‖ ≤ 1 :=
  ((ContinuousLinearMap.adjoint.norm_map (curryIsometry x a first N).toContinuousLinearMap).le).trans
    (curryIsometry x a first N).norm_toContinuousLinearMap_le

private theorem left_pull_apply (H : Hilbert) (N : ℕ) (T : Op H)
    (v : (MovingCellInternal.internal H N).E) (i : MovingCellInternal.Allowed N) :
    ((MovingCellInternal.split H N).left.pull T v) i = T (v i) := by
  let S := MovingCellInternal.split H N
  let e : (MovingCellInternal.internal H N).E →L[ℂ] H.E :=
    lp.evalCLM ℂ (fun _ : MovingCellInternal.Allowed N => H.E) 2 i
  have h : e.comp (S.left.pull T) = T.comp e := by
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨t, w, rfl⟩
    change (S.left.pull T (S.pair t w)) i = T (S.pair t w i)
    rw [S.first]
    change (MovingCellInternal.split H N).pair (T t) w i =
      T ((MovingCellInternal.split H N).pair t w i)
    simp only [MovingCellInternal.split_pair_apply, map_smul]
  exact DFunLike.congr_fun h v

variable (u : Lp (MovingCellInternal.internal x.H N).E 2 (volume : Measure (ℝ × Space3)))

/-- Currying recovers a section fixed by the travelling cut on an admissible cell. -/
theorem curry_pack (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hu : ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (MovingCellInternal.split x.H N).left.pull (OccupiedTravel.cut x a z.1 z.2) (u z) = u z) :
    curry x (pack x a first N u) = u := by
  have hs : ∃ v : State a c first N, curry x v = u := by
    apply MovingAttachmentRotation.exists_curry_of_support x u
    filter_upwards [hu] with z hz i n
    have hfix : OccupiedTravel.cut x a z.1 z.2 (u z i) = u z i :=
      (left_pull_apply x.H N (OccupiedTravel.cut x a z.1 z.2) (u z) i).symm.trans
        (congrArg (fun w : (MovingCellInternal.internal x.H N).E => w i) hz)
    filter_upwards [OccupiedTravel.wave x a z.1 z.2 n (u z i)] with k hk h
    rw [hfix, ite_eq_right (fun he => h ⟨hfirst, hband, he⟩)] at hk
    exact hk
  obtain ⟨v, rfl⟩ := hs
  have hp : pack x a first N (curry x v) = v :=
    DFunLike.congr_fun (curryIsometry x a first N).adjoint_comp_self v
  rw [hp]

/-- The reconstructed coefficient state has the original section as its fibre almost everywhere. -/
theorem product_fibre_ae (hN : 0 < N) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hu : ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (MovingCellInternal.split x.H N).left.pull (OccupiedTravel.cut x a z.1 z.2) (u z) = u z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (product x hN).fibre (pack x a first N u) z.1 z.2 = u z := by
  have h := MovingSectionSupport.product_fibre_ae x hN (pack x a first N u)
  rwa [curry_pack x a first N u hfirst hband hu] at h

end QG.Scalar.Binding.OccupiedPack
