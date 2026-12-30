import QG.Scalar.BlackHoles.Binding.Vacancies.Radius
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyThreshold
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyRotation

/-! The physical body floor on the original openings is uniform over
the system, world, factors and opening table. -/

noncomputable section

namespace QG.Scalar.Integration

open Filter Set ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical
open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel FillingAxes family_on_mesh)
open QG.Scalar.Microscopic.PhysicalLargeBodyOpening (Stored install)
open private spacing_le_level_gap from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening

set_option autoImplicit false

variable {τ C : ℝ}

/-- One dyad floor supplies positive original spacing and the actual large
axes, uniformly in every system whose clock floor is at least that dyad.
The partner is supplied on the same opening and physical price. -/
theorem eventually_registeredOpeningLargeAxes
    (hC : 22 ≤ C) (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (c : Constants) (x : Realized c) (w : Field x) (f : Factors x)
        (J : ℝ) (F : Barrier) (Y : Canonical.BH.System w f J F),
        N ≤ Y.clock.s.floor → ∀ (s : Canonical.BH.IdleLaw.Live Y)
          (P : Canonical.BH.IdleLaw.Opening Y s.val),
          Stored P QG.Scalar.Binding.radiusCalibration τ C →
          0 < spacing s.val ∧ Nonempty (QG.Scalar.Microscopic.PhysicalBodyAxes.LargeAxes P QG.Scalar.Binding.radiusCalibration τ C) := by
  obtain ⟨Mgeom, hGeomPos, hGeom⟩ :=
    QG.Scalar.Microscopic.PhysicalLargeBodyThreshold.geometry QG.Scalar.Binding.radiusCalibration hτ.1
      (hτ.2.trans (by norm_num)) hC
  obtain ⟨Mfill, hFill⟩ := eventually_atTop.mp
    (QG.Scalar.Microscopic.PhysicalFillingThreshold.eventually_room QG.Scalar.Binding.radiusCalibration (C := C/2) (by linarith))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPower : Tendsto (fun j : ℕ => r j ^ (9/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp hr
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hr.eventually_ge_atTop (4 : ℝ)).and (hPower.eventually_ge_atTop (max Mgeom Mfill)))
  refine eventually_atTop.mpr ⟨K, ?_⟩
  intro N hN c x w f J F Y hFloor s P T
  have hLive : Y.clock.s.floor ≤ s.val.1 := s.property.1.1
  obtain ⟨hScale, hThreshold⟩ := hK s.val.1 (hN.trans (hFloor.trans hLive))
  have hMass : (0.45 : ℝ) * r s.val.1 ≤ s.val.2.1 := s.property.2.1.1
  have hAboveOne : 1 < s.val.2.1 := by linarith only [hMass, hScale]
  have hLength : 0 < length₂ s.val := pow_pos (Real.log_pos hAboveOne) 2
  have hSpacing : 0 < spacing s.val :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (zero_lt_one.trans hAboveOne) hLength)
  have hGeomThreshold : Mgeom ≤ threshold s.val := (le_max_left _ _).trans hThreshold
  have hFillThreshold : Mfill ≤ threshold s.val := (le_max_right _ _).trans hThreshold
  let price (i : HighLevel s.val) := IdleLaw.mass s.val i.val
  let rank (i : HighLevel s.val) := dimension P.d i.val
  have hPrice (i : HighLevel s.val) : 0 < price i :=
    hGeomPos.trans (hGeomThreshold.trans_lt i.property)
  have hGap (i j : HighLevel s.val) (hne : i ≠ j) :
      spacing s.val ≤ |price i - price j| :=
    spacing_le_level_gap hSpacing.le (fun he => hne (Subtype.ext he))
  have hRoom (i : HighLevel s.val) := hFill (price i) (hFillThreshold.trans i.property.le)
  obtain ⟨v, hv, hs, hd⟩ := family_on_mesh QG.Scalar.Binding.radiusCalibration x price rank (τ := τ)
    (by linarith : 0 < C/2) hSpacing hPrice hGap hRoom
  let A : FillingAxes QG.Scalar.Binding.radiusCalibration P τ (C/2) := ⟨v, hv, hs, hd⟩
  exact ⟨hSpacing, install P A T (hGeom hGeomThreshold) (by linarith) (by linarith)⟩

/-- On the same uniform floor, the assigned factors assemble the vacuum,
the physical low modes, and the selected high axes into one body record. -/
theorem eventually_registeredOpeningBodies
    (hC : 22 ≤ C) (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (c : Constants) (x : Realized c) (w : Field x) (f : Factors x)
        (J : ℝ) (F : Barrier) (Y : Canonical.BH.System w f J F),
        N ≤ Y.clock.s.floor → Assigned x f → ∀ (s : Canonical.BH.IdleLaw.Live Y)
          (P : Canonical.BH.IdleLaw.Opening Y s.val),
          Stored P QG.Scalar.Binding.radiusCalibration τ C → 0 < spacing s.val ∧
            ∃ D : Canonical.BH.IdleLaw.Bodies QG.Scalar.Binding.radiusCalibration P, D.C = C ∧ D.τ = τ := by
  filter_upwards [eventually_registeredOpeningLargeAxes hC hτ] with N hN
  intro c x w f J F Y hFloor hf s P T
  obtain ⟨hSpacing, ⟨U⟩⟩ := hN c x w f J F Y hFloor s P T
  exact ⟨hSpacing, QG.Scalar.Microscopic.PhysicalLowBodyRotation.bodies P U hf ⟨by linarith, hτ⟩, rfl, rfl⟩

end QG.Scalar.Integration
