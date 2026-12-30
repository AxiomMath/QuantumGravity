import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveProduct
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysis
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedResolve

/-! Install the ordered axes on the actual moving rows and recover
each screened Fourier section from its two parity coefficients. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedReleaseAxes

open MovingReleaseFibre (extension Complement eligible)
open MovingDigitSupply (digits digits_pos)
open GlobalTableSpectrum (floor)
open OccupiedAnalysis (Axes Ordered bandAxes)
open OccupiedExtract (embed coefficient MeasureAxis)
open OccupiedSection (sectionMap section_ae)
open OccupiedFourier (Carrier)
open private cellEvent cellEvent_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))

local notation "M₀" => FixedCompression.assignment D.fixed K
local notation "A₀" => OccupiedReserve.product D K hC hτ

/-- Both orientation spaces are read in the same physical multiplicity
at every release radius. The coefficient spaces are the assigned rows. -/
def reserveCoordinates (R : ℝ) : Complement (A₀) (I.released.placement R) where
  read a ha := ((bandAxes I common G R a ha.2).read a.parity).comp
    (D.readBack K hC hτ a).toLinearIsometry
  support a ha u := by
    let V := bandAxes I common G R a ha.2
    exact OccupiedBasis.read_support V.vector V.ortho (cellEvent_measurable _)
      V.support a.parity (D.readBack K hC hτ a u)
  parity a ha ha' u v := by
    let V := bandAxes I common G R a ha.2
    have h (s : Bool) (y z : (MovingCellInternal.complement (digits a.scaleIndex)).E) :
        ⟪V.read s y, V.read (!s) z⟫_ℂ = 0 := by
      cases s
      · exact OccupiedBasis.read_orthogonal V.vector V.ortho y z
      · exact inner_eq_zero_symm.mp (OccupiedBasis.read_orthogonal V.vector V.ortho z y)
    exact h a.parity (D.readBack K hC hτ a u) (D.readBack K hC hτ {a with parity := !a.parity} v)

/-- On the entire selected table the two representative choices agree
almost everywhere in the physical base variables. -/
theorem fibre_ae (R : ℝ) (a : Cell) (hR : active R a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v : (OccupiedSynthesis.E c n a).E) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      (reserveCoordinates I common G D K hC hτ R).fibre a
        (((A₀).row a).product.fibre (D.fromState K hC hτ a v) z.1 z.2) =
      extension (MovingCellInternal.split x.H (digits a.scaleIndex))
        (I.released.placement R).residual ((bandAxes I common G R a ha).read a.parity)
        ((MovingCellSections.product (a := a) (first := floor n) x (digits_pos a.scaleIndex)).fibre
          v z.1 z.2) := by
  simp only [Complement.fibre, dite_eq_left (show eligible (M₀) R a from ⟨hR, ha⟩)]
  exact D.extension_ae K hC hτ a (I.released.placement R).residual
    ((bandAxes I common G R a ha).read a.parity) v

open private change_extension change_apply from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveProduct

abbrev coordinates (D : BindingReserveInputs.Data x p n C τ)
    (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    (R : ℝ) : Complement (MovingReserveInstall.assignedProduct x D.supply D.charts D.enclosure K hC hτ)
      (I.released.placement R) :=
  reserveCoordinates I common G (.original D) K hC hτ R

/-- On the original table the two fibres use exactly the same representative. -/
theorem fibre (D : BindingReserveInputs.Data x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    (R : ℝ) (a : Cell) (hR : active R a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v : (OccupiedSynthesis.E c n a).E)
    (d : ℝ) (P : Space3) :
    let M := FixedCompression.assignment D.fixed K
    let A := MovingReserveInstall.assignedProduct x D.supply D.charts D.enclosure K hC hτ
    (reserveCoordinates I common G (.original D) K hC hτ R).fibre a
      ((A.row a).product.fibre (MovingRowSet.fromState (M := M) D.supply D.charts a v) d P) =
    extension (MovingCellInternal.split x.H (digits a.scaleIndex))
      (I.released.placement R).residual ((bandAxes I common G R a ha).read a.parity)
        ((MovingCellSections.product (a := a) (first := floor n) x (digits_pos a.scaleIndex)).fibre v d P) := by
  let M := FixedCompression.assignment D.fixed K
  have h := MovingRowSet.product_eq (M := M) D.supply D.charts a
  have e := change_extension h (I.released.placement R).residual
    ((bandAxes I common G R a ha).read a.parity) v d P
  rw [change_apply h v] at e
  dsimp only
  rw [Complement.fibre, dite_eq_left (show eligible
    (FixedCompression.assignment (OccupiedReserve.original D).fixed K) R a from ⟨hR, ha⟩)]
  exact e

theorem norm_fromState (a : Cell) (v : (OccupiedSynthesis.E c n a).E) :
    ‖D.fromState K hC hτ a v‖ = ‖v‖ :=
  (D.fromState K hC hτ a).norm_map v

section Physical

variable (j : ℕ) [hLabels : SFinite (I.released.placement (r j)).labelMeasure]
    (a : Cell) (phase : ℝ)

include hLabels

private theorem supported (ha : a.dyad = j) (u : Carrier I j) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)), ∀ᵐ e ∂MeasureAxis I j,
      sectionMap I j a phase u z e ≠ 0 → e ∈ cellEvent a := by
  filter_upwards [section_ae I j a phase ha u] with z hz
  filter_upwards [hz] with e he hn
  by_cases h : e.1.1.1 = j ∧ a.good z.1 e.2
  · exact ⟨h.1.trans ha.symm, h.2.1⟩
  · rw [ite_eq_right h] at he
    exact (smul_ne_zero (show a.phase phase z.1 ≠ 0 from Complex.exp_ne_zero _) hn he).elim

/-- Exact reconstruction on the original Bochner base. Each term uses
the parity adjoint of the same screened section. -/
theorem reconstruct (ha : a.dyad = j) (u : Carrier I j)
    (V : Axes x.H (I.released.placement (r j)).labelMeasure {a with parity := false}) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      let w := sectionMap I j a phase u z
      let X := embed I j (V.read false)
      let Y := embed I j (V.read true)
      X (X.adjoint w) + Y (Y.adjoint w) = w := by
  filter_upwards [supported I j a phase ha u] with z hz
  let J := MovingCellInternal.split x.H (digits a.scaleIndex)
  exact OccupiedResolve.reconstruct J (I.released.placement (r j)).residual
    (V.read false) J (V.read true) (cellEvent_measurable _) (OccupiedBasis.read_orthogonal V.vector V.ortho)
    (OccupiedBasis.full V.vector V.ortho V.total) (sectionMap I j a phase u z) hz

end Physical

end QG.Scalar.Binding.OccupiedReleaseAxes
