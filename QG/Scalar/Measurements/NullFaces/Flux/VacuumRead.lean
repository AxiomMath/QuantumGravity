import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceNullTrace
import QG.Scalar.Measurements.NullFaces.Flux.RimGerms

/-! The vacuum Volterra read in one specified observer gauge. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Interval Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {χ : Test} {shape : ℝ}

/-- Unextended trace on the affine vacuum chart. The odd read is taken
before the displacement. Both even entries use the same moved wave. -/
def vacuumRead (D : Diamond e b 0) (H : Harmonics) (h v : Source) : Profile :=
  fun j r => if j.type = .odd then oddProfile D H h.1 j r else
    (if j.type = .polar then tensorT (fun s => rawEven D H v j s 0) r
      else rawEven D H v j r 1) / Real.sqrt c.hbar

private theorem polarProfile_congr {z : Label} {D : Diamond e b z} {H : Harmonics}
    {v : Source} {j : ModeIndex} {f g : ℝ → ℝ} (h : polarProfile D H v j f)
    (hEq : ∀ r ∈ Ioc 0 D.rim, g (D.affine r) = f (D.affine r)) :
    polarProfile D H v j g := by
  obtain ⟨N,hN,hC,hF⟩ := h
  exact ⟨N,hN,hC,fun r hr => ⟨(hF r hr).1,(hEq r hr).trans (hF r hr).2⟩⟩

/-- Equality with the canonical even data for a specified common move,
including the unmodified scalar for degrees zero and one. -/
theorem vacuumRead_even (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ)
    (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → ∀ H : Harmonics,
        evenData D H false v (vacuumRead D H (A-R) v) := by
  intro D J R A hR hA ξ v hGauge H j ho
  have hv := P.vacuum_face hχ hz
  have aff (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.affine r = r :=
    (hv.incoming r (hv.rim ▸ Ioc_subset_Icc_self hr)).2.2.2.2
  by_cases hj : 2 ≤ j.degree
  · rw [ite_eq_left hj]
    obtain ⟨Y,hY,hY₀,_,hRaw⟩ := P.vacuum_rawEven_extension hχ hz hR hA hGauge H j hj
    apply polarProfile_congr (P.vacuum_polarRead_tensorT hχ hz H v j hj Y hY hY₀ hRaw)
    intro r hr
    have hInt : (∫ s in (0 : ℝ)..r, rawEven D H v j s 0) = ∫ s in (0 : ℝ)..r, Y s := by
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        (hRaw s ⟨hs.1, hs.2.trans hr.2⟩).1
    have hYeq : rawEven D H v j r 0 = Y r := (hRaw r hr).1
    change vacuumRead D H (A-R) v j (D.affine r) =
      (if j.type = .polar then tensorT Y (D.affine r) else rawEven D H v j (D.affine r) 1) /
        Real.sqrt c.hbar
    simp only [vacuumRead, ite_eq_right ho, aff r hr, tensorT, hYeq, hInt]
  · rw [ite_eq_right hj]
    have hp : j.type ≠ .polar := fun h => hj (j.high (by rw [h]; decide))
    intro y y' r hr
    change vacuumRead D H (A-R) v j (D.affine r) = rawEven D H v j r 1 / Real.sqrt c.hbar
    simp only [vacuumRead, ite_eq_right ho, ite_eq_right hp, aff r hr]

/-- The odd and scalar components have a common zero collar, uniformly
in the harmonic and in the choice of the displacement. -/
theorem vacuumRead_zero_collar (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ)
    (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ᶠ r in 𝓝 D.B, ∀ (ξ : Four → Four) (H : Harmonics) (j : ModeIndex), j.type ≠ .polar →
        vacuumRead D H (A-R) (movePoints D.g D.field (A-R) ξ) j r = 0 := by
  intro D J R A hJ hR hA
  have hv := P.vacuum_face hχ hz
  have hBR : D.B = D.rim := hv.affineLength.trans hv.rim.symm
  rw [hBR]
  obtain ⟨_,_,_,_,hZero⟩ := faceWard_vacuumGreenDifference_rim hJ hR hA
  filter_upwards [oddProfile_zero_near_rim (D := D) hZero,
    vacuum_scalar_zero_near_rim hJ hR hA hv.scalar] with r hOdd hScalar ξ H j hj
  simp only [vacuumRead, hOdd, ite_eq_right hj, hScalar, zero_div, ite_self]

end QG.Scalar.Measurements.Stations
