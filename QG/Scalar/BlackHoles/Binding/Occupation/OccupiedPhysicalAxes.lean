import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMultiplicity
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinCopies
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMateAxes

/-! Actual infinite magnetic multiplicities and ordered positive axes
on the dyad and frequency cells of the common native carrier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReserveFibre (spinEntry)
open scoped Classical ComplexConjugate Matrix InnerProductSpace

namespace QG.Scalar.Binding.OccupiedPhysicalAxes

open MovingSpinCover (descended descended_spinEntry physicalRotation)
open MovingAttachmentRotation (restLift withMagnetic)
open OccupiedMagnetic (Magnetic Transforms)
open OccupiedAxisAction (rotation rotation_continuous)
open OccupiedCellSpace (embed embed_rotation embed_sign embed_mem_supported)
open OccupiedMultiplicity (space scalar W)
open MovingCellInternal (Allowed basis)
open MovingDigitSupply (digits)
open private restLorentz properRotation from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
    (a : Cell) (hpos : 0 < μ {q | q.1.1 = a.dyad}) (hb : a.band.Nonempty)

local notation "ν" => μ.prod (volume : Measure ℝ)
local notation "V" => Lp x.H.E 2 ν
local notation "copies" => OccupiedMultiplicity.K x μ hrev a

private theorem lift_descended (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (l : ℕ) (i k : Magnetic l) :
    descended l (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)) i k =
      spinEntry (restLift A hA) l i k :=
  descended_spinEntry (restLift A hA) l i k

private theorem embedded_transforms {l : ℕ} {y : Magnetic l → x.H.E}
    (hy : ∀ (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) i,
      x.F.boost A (y i) = ∑ k : Magnetic l, conj (spinEntry (restLift A hA) l k i) • y k) :
    Transforms (rotation x μ) (fun i => embed x μ a hpos hb (y i)) := by
  intro g i
  let A := restLorentz g
  have hA : A.L (1, 0) = (1, 0) := by
    change (1, PressureFillingNeutralSpectral.spatial g 0) = _
    rw [map_zero]
  have hg : vacancySpatialRotationMatrix (vacancyLorentzRotation A hA) = g := by
    have he : vacancyLorentzRotation A hA = properRotation g := by
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro k
      exact (congrArg Prod.snd (vacancyLorentzRotation_apply A hA (0,k))).symm
    rw [he]
    exact (vacancySpatialRotationMatrix_surjective g).choose_spec
  rw [embed_rotation]
  change embed x μ a hpos hb (x.F.boost A (y i)) = _
  rw [hy A hA, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he := lift_descended A hA l k i
  rw [hg] at he
  rw [map_smul, he]

include D hpos hb in
/-- The travelling vacuum in one interior hard cell supplies infinitely
many independent shape quotients in every occupied multiplicity. -/
theorem infinite (s : Bool) (l : ℕ) : ¬FiniteDimensional ℂ (copies s l).E := by
  obtain ⟨y, ho, hs, hr⟩ := OccupiedSpinCopies.exists_spin_copies D s l
  let u (q : ℕ) (i : Magnetic l) := embed x μ a hpos hb (y q i)
  have hu (q : ℕ) : u q 0 ∈ space x μ hrev a s l := by
    have hrot : Transforms (rotation x μ) (u q) :=
      embedded_transforms μ a hpos hb (y := y q) (hr q)
    refine ⟨embed_mem_supported x μ a hpos hb _, ?_, ?_⟩
    · unfold u
      rw [embed_sign, hs, map_smul]
      rfl
    · exact (OccupiedMagnetic.entry_on_column _ (rotation_continuous x μ) hrot 0 0 0).trans
        (ite_eq_left rfl)
  let v (q : ℕ) : (copies s l).E := ⟨u q 0, hu q⟩
  have ho' := ho.comp_linearIsometry (embed x μ a hpos hb)
  have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j =>
    orthonormal_iff_ite.mp ho' i j
  intro hdim
  exact Module.Finite.not_linearIndependent_of_infinite v hv.linearIndependent

variable {N : Bool → ℕ → ℕ}
    (raw : ∀ (s : Bool) (l : ℕ), Fin (N s l) → (OccupiedMultiplicity.K x μ hrev a s l).E)

/-- Complete a prescribed ordered raw list inside its own physical
multiplicity. The digit and quotient are read in Euclidean division order. -/
def axes : OccupiedAnalysis.Axes x.H μ a := by
  exact OccupiedSpinAxes.axes (H := x.H) (μ := μ) a (K := copies) (n := N) (infinite D μ hrev a hpos hb)
    (W x μ hrev a) raw (OccupiedMultiplicity.support x μ hrev a)
    (OccupiedMultiplicity.orthogonal x μ hrev a) (OccupiedMultiplicity.total x μ hrev a)

def digitVector (s : Bool) (i : Allowed (digits a.scaleIndex)) : (copies s i.val.2.2.1).E := by
  exact OccupiedPrefix.basis (H := copies s i.val.2.2.1) (raw s i.val.2.2.1)
    (infinite D μ hrev a hpos hb s i.val.2.2.1)
    (i.val.1 + digits a.scaleIndex * i.val.2.1)

theorem read_basis (s : Bool) (i : Allowed (digits a.scaleIndex)) :
    (axes D μ hrev a hpos hb raw).read s (basis _ i) =
      W x μ hrev a s i.val.2.2.1 ⟨i.val.2.2.2,i.property.2⟩
        (digitVector D μ hrev a hpos hb raw s i) :=
  OccupiedBasis.read_basis _ (axes D μ hrev a hpos hb raw).ortho _ _

theorem read_sign (s : Bool) (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, x.θ.boundary.symmetry.sign
      ((axes D μ hrev a hpos hb raw).read s (basis _ i) (Front.reverse e.1,e.2)) =
      (-1 : ℂ) ^ (if s then 8 else 9 : ℕ) • (axes D μ hrev a hpos hb raw).read s (basis _ i) e := by
  let v := (axes D μ hrev a hpos hb raw).read s (basis _ i)
  have he : OccupiedAxisAction.sign x μ hrev v = scalar s • v := by
    unfold v
    rw [read_basis]
    exact OccupiedMultiplicity.eigenvalue x μ hrev a _ _ _ _
  filter_upwards [OccupiedAxisAction.sign_ae x μ hrev v, Lp.coeFn_smul (scalar s) v] with e hs hv
  rw [he] at hs
  exact hs.symm.trans hv

private theorem inverse_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (s : Bool) (l : ℕ) (m : Magnetic l) (v : (copies s l).E) :
    ∀ᵐ e ∂ν, (x.F.boost A).symm (W x μ hrev a s l m v e) =
      ∑ k : Magnetic l, spinEntry (restLift A hA) l m k • W x μ hrev a s l k v e := by
  let g := vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)
  let z (k : Magnetic l) := W x μ hrev a s l k v
  let u := rotation x μ g⁻¹ (z m)
  have hu : rotation x μ g u = z m := by
    change (rotation x μ g * rotation x μ g⁻¹) (z m) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  let w (k : Magnetic l) := spinEntry (restLift A hA) l m k
  have he : u = ∑ k, w k • z k := by
    refine (OccupiedMultiplicity.transforms x μ hrev a s l v g⁻¹ m).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    simp only [OccupiedMagnetic.descended_inv, Matrix.conjTranspose_apply, starRingEnd_apply,
      star_star, g, lift_descended]
    rfl
  filter_upwards [OccupiedAxisAction.rotation_boost_ae x μ A hA u,
    Lp.coeFn_finsetSum Finset.univ (fun k => w k • z k),
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (w k) (z k))] with e hr hsum hp
  change rotation x μ g u e = x.F.boost A (u e) at hr
  change (x.F.boost A).symm (z m e) = ∑ k, w k • z k e
  rw [hu] at hr
  rw [hr, LinearIsometryEquiv.symm_apply_apply, he, hsum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hp k

theorem read_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (s : Bool) (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, (x.F.boost A).symm ((axes D μ hrev a hpos hb raw).read s (basis _ i) e) =
      ∑ k : Magnetic i.val.2.2.1, spinEntry (restLift A hA) i.val.2.2.1 i.val.2.2.2 k •
        (axes D μ hrev a hpos hb raw).read s (basis _ (withMagnetic i k)) e := by
  rw [read_basis]
  filter_upwards [inverse_rotate μ hrev a A hA s i.val.2.2.1 ⟨i.val.2.2.2, i.property.2⟩
    (digitVector D μ hrev a hpos hb raw s i)] with e he
  refine he.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [read_basis]
  rfl

end QG.Scalar.Binding.OccupiedPhysicalAxes
