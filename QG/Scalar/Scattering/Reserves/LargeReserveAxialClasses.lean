import QG.Scalar.Scattering.Reserves.LargeReserveHilbertColumns
import QG.Scalar.Scattering.Reserves.LargeReserveCartesianSymmetry

/-! Membership of the large-count reserve columns in the physical joint axial and parity eigenspaces. -/

noncomputable section
open MeasureTheory Filter TopologicalSpace QG.ScalarModel QG.Scalar.Binding
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open Canonical.RadialDelay Canonical.LogMass Canonical.CellReserve
open BindingSourceBundle (InternalFibre OccupationFibre)
open BindingSourceRotation (spinMix)
open BindingInternalRotation (spatial representation representation_ae)
open private representation_occupation occupationMap from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private axialCircle_sq from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private character_cancel from QG.Scalar.Scattering.Reserves.AxialClassProjection
open private largeOccupation from QG.Scalar.Scattering.Reserves.LargeReserveHilbertColumns

local notation "legs[" m "]" => 2 + (m + 1)

variable {c : Constants} {M : UpperMesh}

/-- The installed forward reserve-wave convention of weight s gives
weight −s for the physical inverse-pull action. -/
theorem ae_largeReserveInternalColumn_mem_class (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, P ≠ 0 → eligible c M j P → ∀ right s odd k,
      largeReserveInternalColumn (c := c) C ϑ j m right s odd k P ∈
        (physicalAxialAction P).classSpace (-s) odd := by
  have hw (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_largeReserveInternalColumn_wave (c := c) C ϑ j m hfloor right s odd
  filter_upwards [ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hw right s)))]
    with P hP hn hm right s odd k
  let U := physicalAxialAction P
  let v := largeReserveInternalColumn (c := c) C ϑ j m right s odd k P
  let a₀ : OccupationFibre legs[m] := largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P)
  let w := reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m]
  have hv : v = lp.single 2 legs[m] a₀ := rfl
  have hW : ∀ᵐ q : Shell legs[m] ∂volume, ∀ σ : Spins (legs[m] + 1), v legs[m] σ q = w q σ := hP right s odd hm k
  apply (U.mem_classSpace (-s) odd v).mpr
  constructor
  · intro a
    let g := physicalAxial P a
    let R := spatial g
    let A := physicalRotationLorentz g
    let hA := physicalRotationLorentz_rest g
    let J := vacancyShellIsometry R.symm legs[m]
    have hR : (vacancyLorentzRotation A hA).val = R := physicalRotationLorentz_spatial g
    have hRF : R P = P := physicalAxial_fixes P a
    obtain ⟨he, hf⟩ := physicalAxial_transverse P hn a
    have hfwd (q : Shell legs[m]) :
        w (R ∘ q) = AxialAction.character s a • spinMix R (w q) := by
      have h := reserveHalfCartesianRealColumn_rotate (c := c) C ϑ j m hfloor right s odd k A hA
        (hR.symm ▸ hRF) hm (axialCircle a : ℂ).re (axialCircle a : ℂ).im
        (axialCircle_sq a) (hR.symm ▸ he) (hR.symm ▸ hf) q
      rw [axialCharacter_power]
      have hz : ((axialCircle a : ℂ).re : ℂ) + ((axialCircle a : ℂ).im : ℂ) * Complex.I =
          (axialCircle a : ℂ) := Complex.re_add_im _
      simpa only [hR, hz] using h
    change representation g v = AxialAction.character (-s) a • v
    apply lp.ext
    funext n
    by_cases hn' : n = legs[m]
    · subst n
      apply lp.ext
      funext σ
      apply Lp.ext
      have hJ := (vacancyShellIsometry_measurePreserving R.symm legs[m]).quasiMeasurePreserving
      filter_upwards [representation_ae g v legs[m] σ, hW, hJ.ae hW,
        Lp.coeFn_smul (AxialAction.character (-s) a) (v legs[m] σ)] with q hrot hq hj hsmul
      change representation g v legs[m] σ q =
        (AxialAction.character (-s) a • v legs[m] σ) q
      rw [hrot, hsmul]
      change spinMix R (fun τ => v legs[m] τ (J q)) σ = AxialAction.character (-s) a * v legs[m] σ q
      change ∀ τ, v legs[m] τ (J q) = w (J q) τ at hj
      simp_rw [hj, hq]
      have heq : R ∘ J q = q := funext (fun i => R.apply_symm_apply (q i))
      have hwq := hfwd (J q)
      rw [heq] at hwq
      rw [hwq]
      change _ = AxialAction.character (-s) a *
        (AxialAction.character s a * spinMix R (w (J q)) σ)
      rw [← mul_assoc, mul_comm (AxialAction.character (-s) a), character_cancel, one_mul]
    · rw [representation_occupation]
      change occupationMap g n (v n) = AxialAction.character (-s) a • v n
      rw [hv, lp.single_apply_ne 2 legs[m] a₀ hn', map_zero, smul_zero]
  · change internalScalarSign v = AxialAction.paritySign odd • v
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    change internalScalarSign v n σ = AxialAction.paritySign odd • v n σ
    rw [internalScalarSign_apply]
    by_cases hn' : n = legs[m]
    · subst n
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (RowSign.weight σ) (v legs[m] σ),
        Lp.coeFn_smul (AxialAction.paritySign odd) (v legs[m] σ), hW] with q h₁ h₂ hq
      rw [h₁, h₂]
      simpa only [Pi.smul_apply, smul_eq_mul, hq, AxialAction.paritySign, w] using
        reserveHalfCartesianRealColumn_parity (c := c) C ϑ j m hfloor right s odd k P hm q σ
    · rw [hv, lp.single_apply_ne 2 legs[m] a₀ hn']
      change RowSign.weight σ • (0 : BindingSourceFubini.Fibre n) =
        AxialAction.paritySign odd • (0 : BindingSourceFubini.Fibre n)
      rw [smul_zero, smul_zero]

end QG.Scalar.Scattering
