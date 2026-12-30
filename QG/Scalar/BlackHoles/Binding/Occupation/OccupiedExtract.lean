import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSection
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSigned
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBudget

/-! Read the selected complementary axes in the screened field and pack
the resulting travelling waves in the actual coefficient Hilbert space. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedExtract

open MovingCellInternal (complement internal split)
open MovingReleaseFibre (extension)
open OccupiedFourier (Carrier mask)
open OccupiedSection (sectionMap section_norm_le section_fixed)
open OccupiedPack (pack)
open MovingCellCoefficients (State)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B) (j : ℕ)

abbrev MeasureAxis : Measure (Front.Fine × ℝ) :=
  (I.released.placement (r j)).labelMeasure.prod volume

abbrev Read (N : ℕ) :=
  (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 (MeasureAxis I j)

variable {N : ℕ} (read : Read I j N)

local notation "residual" => (Canonical.ReleasedColumn.Placement.residual (I.released.placement (r j)))

/-- The coordinates on the whole fibre keep the travelling variable
on the right of the residual pairing. -/
def embed : (internal x.H N).E →L[ℂ] Lp x.H.E 2 (MeasureAxis I j) :=
  (extension (split x.H N) residual read).toContinuousLinearMap

variable [hLabels : SFinite (I.released.placement (r j)).labelMeasure]
    (b : ℝ) (a : Cell)

include hLabels

/-- The adjoint reads a section at fixed hard energy and centre momentum. -/
def readSection : Carrier I j →L[ℂ] Lp (internal x.H N).E 2 (volume : Measure (ℝ × Space3)) :=
  ((embed I j read).adjoint.compLpL 2 volume).comp (sectionMap I j a b)

theorem readSection_ae (u : Carrier I j) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      readSection I j read b a u z = (embed I j read).adjoint (sectionMap I j a b u z) :=
  (embed I j read).adjoint.coeFn_compLpL _

theorem readSection_fixed (u : Carrier I j) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (split x.H N).left.pull (OccupiedTravel.cut x a z.1 z.2)
        (readSection I j read b a u z) = readSection I j read b a u z := by
  filter_upwards [readSection_ae I j read b a u, section_fixed I j a b u] with z hz hs
  rw [hz]
  exact OccupiedAxes.adjoint_fixed (split x.H N) residual read (OccupiedTravel.cut x a z.1 z.2)
    (OccupiedTravel.project x a z.1 z.2).isSelfAdjoint _ hs

/-- The actual state, including the travelling shell support cut. -/
def coefficient (first : ℕ) : Carrier I j →L[ℂ] State a c first N :=
  (pack x a first N).comp (readSection I j read b a)

theorem recover (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (u : Carrier I j) :
    MovingCellSections.curry x (coefficient I j read b a first u) = readSection I j read b a u :=
  OccupiedPack.curry_pack x a first N _ hfirst hband (readSection_fixed I j read b a u)

theorem coefficient_ae (first : ℕ) (hN : 0 < N) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) (u : Carrier I j) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (MovingCellSections.product x hN).fibre (coefficient I j read b a first u) z.1 z.2 =
        (embed I j read).adjoint (sectionMap I j a b u z) := by
  filter_upwards [OccupiedPack.product_fibre_ae x a first N _ hN hfirst hband
    (readSection_fixed I j read b a u), readSection_ae I j read b a u] with z h h'
  exact h.trans h'

private theorem coefficient_le (first : ℕ) (u : Carrier I j) :
    ‖coefficient I j read b a first u‖ ≤ ‖readSection I j read b a u‖ := by
  simpa only [one_mul, coefficient, comp_apply] using (pack x a first N).le_of_opNorm_le
    (OccupiedPack.pack_norm x a first N) (readSection I j read b a u)

/-- The orthogonal parity reads share the cost of a single physical mask. -/
theorem parity (read' : Read I j N) (apart : ∀ u v, ⟪read u, read' v⟫_ℂ = 0)
    (first : ℕ) (u : Carrier I j) :
    ‖coefficient I j read b {a with parity := false} first u‖ ^ 2 +
    ‖coefficient I j read' b {a with parity := true} first u‖ ^ 2 ≤ ‖mask I j a u‖ ^ 2 := by
  apply le_trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (coefficient_le I j read b _ first u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (coefficient_le I j read' b _ first u) 2))
  exact (OccupiedAxes.adjoint_outer_sq_le (split x.H N) residual read (split x.H N) read'
    apart (sectionMap I j a b u)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (section_norm_le I j a b u) 2)

end QG.Scalar.Binding.OccupiedExtract
