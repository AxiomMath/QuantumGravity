import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateHighCode
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedCuts
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedReverse
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMateExterior
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivatePhysicalRange

/-! Common digits at one scale, with all recoil moments and prices
read on the physical marked Bose axes. The reverse sign is obtained
by the original antiunitary on the Fock space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivatePhysicalCode

open QG.Canonical.BindingRanges (scale)
open QG.Canonical.MovingProduct (Cell)
open MovingFillingFamilies (ActiveCell RowCell rowCell mate)
open PrivateStage (radix)
open PrivatePhysicalRange (Chart Source Localized)
open PrivateMarkedReverse (reversed)
open PrivateTaylor (Moment monomial ball)
open PrivateHighCode (Code)

variable {c : Constants} {radius : Radius} {x : Realized c} {p : Body.Calibration radius}
    {k m : ℕ} {C τ r : ℝ}

def limit (C τ : ℝ) (m : ℕ) : ℝ := C * (scale m) ^ (-1 + 2*τ : ℝ)

/-- Keep each source and its chart attached to the selected subspace.
A representative labels the pair of signs. Its unsigned midpoint
determines the calibrated target in both directions. -/
structure Family (x : Realized c) (p : Body.Calibration radius) (C τ r : ℝ) (m k : ℕ) where
  source : ∀ i : RowCell m, Source x p C τ r k i.val
  code : Code p x m k (limit C τ m)
  inside : ∀ i v, code.digit i v ∈ (source i).space

theorem select (x : Realized c) (p : Body.Calibration radius) (hk : 0 < k)
    (S : ∀ i : RowCell m, Source x p C τ r k i.val) :
    Nonempty (Family x p C τ r m k) := by
  have hfit (i : RowCell m) : PrivateStage.cost k m < Module.finrank ℂ (S i).space := by
    simpa only [i.property.2.1] using (S i).fit
  have hcuts (i : RowCell m) (v) (hv : v ∈ (S i).space) :
      RowMomentum.cut x (ball (limit C τ m)) v = v ∧
        (PrivateMesh.spectrum p x (scale m)).P (Set.Icc 0 (4 * scale m)) v = v := by
    have h := PrivateMarkedCuts.cuts p x i.val ((S i).read v hv).1.2.2.1
    simpa only [Cell.scale, i.property.2.1, limit] using h
  obtain ⟨Z,hZ⟩ := PrivateHighCode.select p x hk (fun i => (S i).space) hfit
    (fun i v h => (hcuts i v h).1) (fun i v h => (hcuts i v h).2)
  exact ⟨⟨S,Z,hZ⟩⟩

variable (F : Family x p C τ r m k)

theorem localized (i : RowCell m) (v) :
    Localized x p C τ r k (F.source i).chart (F.code.digit i v) :=
  (F.source i).read _ (F.inside i v)

/-- This support distinguishes scales even after the insertion of
arbitrary Cartesian monomials on the two vectors. -/
theorem pattern (i : RowCell m) (v) :
    QG.Canonical.BodyPlacement.Supported x (F.code.digit i v)
      (fun _ z _ => PrivateScaleApart.pattern p i.val c z) := by
  intro n
  exact ((localized F i v).1.2.2.1 n).mono fun _ h σ hn => (h σ hn).2.1

/-- The forward direction uses the common moment code. -/
def digit (a : ActiveCell m) : Iso (Dits (radix k m)) x.H :=
  if a.val.positive then F.code.digit (rowCell a)
    else reversed x (F.code.digit (rowCell a))

def chart (a : ActiveCell m) : Chart c a.val :=
  let z := (F.source (rowCell a)).chart
  ⟨z.n,z.l,z.ℓ,z.pos,z.lengths,z.degree,z.secondary⟩

theorem digit_mate (a : ActiveCell m) (j : Fin (radix k m)) :
    digit F (mate a) (ket j) = x.θ.boundary.symmetry.mate (digit F a (ket j)) := by
  have hm : (mate a).val.positive = !a.val.positive := rfl
  simp only [digit, hm, MovingFillingFamilies.rowCell_mate]
  have h := PrivateMarkedReverse.reversed_ket x (F.code.digit (rowCell a)) j
  cases a.val.positive
  · exact ((congrArg x.θ.boundary.symmetry.mate h).trans
      (x.θ.boundary.symmetry.involutive _)).symm
  · exact h

theorem digit_localized (a : ActiveCell m) (v) :
    Localized x p C τ r k (chart F a) (digit F a v) := by
  rw [digit]
  split
  · exact localized F (rowCell a) v
  · rw [PrivateMarkedReverse.reversed_apply]
    let w := F.code.digit (rowCell a) (WithLp.toLp 2 fun j => star (v j))
    have hw : Localized x p C τ r k (F.source (rowCell a)).chart w :=
      localized F (rowCell a) _
    refine ⟨PrivateMarkedReverse.marked_mate x p (rowCell a).val hw.1,?_⟩
    have hnorm : ‖x.θ.boundary.symmetry.mate w‖ = ‖w‖ :=
      (bindingRealFockMate x.θ.boundary.symmetry).norm_map w
    rw [PrivateMateExterior.test_mate_norm]
    exact hw.2.trans_eq (congrArg (fun z : ℝ => 1/a.val.scale^k * z) hnorm.symm)


end QG.Scalar.Binding.PrivatePhysicalCode
