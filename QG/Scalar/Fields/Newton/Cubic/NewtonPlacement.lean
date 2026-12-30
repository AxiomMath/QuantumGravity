import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningFace
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterMargin

/-! The two identifications used at the opening and at the short wait. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c}

/-- The five factors between the ordinary cut and the regular map, in
the order in which the final identification applies them. -/
def newtonPlacement (F : Factors x) : Unitary x.H x.H :=
  (((F.emission.trans F.occupied).trans F.clockRotation.symm).trans F.binding).trans F.placement

/-- The low-square part of the support test in `sp:II:ends`. The physical frequency is in
units of the common Planck length. -/
def NewtonLowSquare (F : Factors x) (S : Sectors x.H) (J : ℝ) : Prop :=
  ∀ v, newtonPlacement F ((responseSquareObservable.spectral S).P (Iio ((J/2)/c.length^2)) v) =
    (responseSquareObservable.spectral S).P (Iio ((J/2)/c.length^2)) v

/-- The genuine scaled pulse with just the regular and particle maps
applied after the cut Weyl. -/
def newtonUnplaced (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (L : ℝ) (z : Label) : Unitary x.H x.H :=
  ((S.scaling L).trans (A.W S B (L • dilate L (amplitude c.hbar z)))).trans
    (F.regular.trans F.particle)

theorem newton_placement_difference {F : Factors x} (hF : Assigned x F) (v : x.H.E) :
    ‖x.J v - (F.regular.trans F.particle) v‖ = ‖newtonPlacement F v - v‖ := by
  rw [hF.2.1]
  change ‖(F.regular.trans F.particle) (newtonPlacement F v) - (F.regular.trans F.particle) v‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- On every fixed incident joint domain of the indicated order, replacing
the installed map by the pre-placement comparison costs the same inverse
power uniformly on a compact good family. -/
theorem newton_unplaced_error {F : Factors x} (hF : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (hLow : NewtonLowSquare F S J)
    (D : Set Label) (hD : IsCompact D)
    (hGood : Canonical.GoodFamily e ((fun z : Label => [(z, (0 : ℝ))]) '' D))
    (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∀ v y,
      Graph ((S.jointEnergy c.hbar 1).power (2*(p+1) : ℕ)) v y →
        ‖w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)) -
          newtonUnplaced F A S B L z v‖ ≤ (L^p)⁻¹ * ‖y‖ := by
  have hGap := newton_center_margin hF w e A S B hx hProtect D hGood
  have hFace := newtonOpening_compact_face w A S B hx D hD J (newtonPlacement F) hLow hGap p
  filter_upwards [hFace, eventually_gt_atTop (0 : ℝ)] with L hFace hL z hz v y hy
  have hc := (hFace z hz v y hy).1
  have hu := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
  rw [field_action x A S B hx w hu, x.J.symm_apply_apply] at hc
  rw [field_action x A S B hx w hu]
  exact (newton_placement_difference hF _).trans_le hc

/-- Specialization to the actual launch, with unit input in every joint graph. -/
theorem newton_unplaced_launch {F : Factors x} (hF : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (hLow : NewtonLowSquare F S J)
    (D : Set Label) (hD : IsCompact D)
    (hGood : Canonical.GoodFamily e ((fun z : Label => [(z, (0 : ℝ))]) '' D))
    (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ D,
      ‖launch w z L - newtonUnplaced F A S B L z S.vac‖ ≤ (L^p)⁻¹ := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hF
  filter_upwards [newton_unplaced_error hF w e A S B hx hProtect hLow D hD hGood p,
    eventually_gt_atTop (0 : ℝ)] with L h hL z hz
  simpa only [launch, S.scaling_vac hL, hVac, S.vac_norm, mul_one] using
    h z hz S.vac S.vac (relativeEntry_vacuum_joint_graph S c.hbar _)

end QG.Scalar.Fields
