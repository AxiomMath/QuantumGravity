import QG.Scalar.Scattering.Reserves.PhysicalDirectionReserveColumns
import QG.Scalar.Scattering.Reserves.PhysicalDirectionPolar

/-! The two actual columns generate the normalized common reserve. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open RadialDelay CellReserve
open private fourReserveSpanProjection_apply from QG.Scalar.Scattering.Reserves.FourReserveSpan
open private largeReserveSpanProjection_apply from QG.Scalar.Scattering.Reserves.LargeReserveSpan

local notation "IH" => internalFibreHilbert

private theorem ae_fittedReserveClassInternalColumn_orthonormal {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let u (b : Bool) (k : ℕ) := fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
      (∀ b, Orthonormal ℂ (u b)) ∧ (∀ k l, ⟪u false k, u true l⟫_ℂ = 0) := by
  cases m with
  | none =>
    filter_upwards [ae_fourReserveInternalColumn_orthonormal c M ϑ j] with P hP he
    exact ⟨fun b => (hP he).1 b s odd, (hP he).2 s s odd odd⟩
  | some m =>
    filter_upwards [ae_largeReserveInternalColumn_orthonormal (c := c) C ϑ j m hfloor] with P hP he
    exact ⟨fun b => (hP he).1 b s odd, (hP he).2 s s odd odd⟩

private theorem fittedReserveClassSpanProjection_apply {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (P : Space3) (u : Bool → ℕ → InternalFibre)
    (hu : ∀ b k, u b k = fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P)
    (h : ∀ b, Orthonormal ℂ (u b)) (hcross : ∀ k l, ⟪u false k, u true l⟫_ℂ = 0)
    (v : InternalFibre) :
    fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P v =
      ∑' i : Bool × ℕ, ⟪u i.1 i.2, v⟫_ℂ • u i.1 i.2 := by
  have huEq (b : Bool) : u b = fun k => fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P :=
    funext (hu b)
  simp_rw [huEq] at h
  simp_rw [hu] at hcross ⊢
  cases m with
  | none => exact fourReserveSpanProjection_apply c M ϑ j s odd P h hcross v
  | some m => exact largeReserveSpanProjection_apply (c := c) C ϑ j m s odd P h hcross v

private theorem fittedReserveClassSpanProjection_column {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (P : Space3) (b : Bool) (k : ℕ) :
    let u := fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
    fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P u = u := by
  cases m with
  | none => exact fourReserveSpanProjection_column c M ϑ j s odd P b k
  | some m => exact largeReserveSpanProjection_column (c := c) C ϑ j m s odd P b k

theorem physicalDirectionNormalizedReserve_column {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (P : Space3) (b : Bool) (k : ℕ) :
    let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd
    let v := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
    physicalDirectionNormalize R P v = v := by
  dsimp only
  apply (physicalDirectionRotation P).injective
  rw [physicalDirectionNormalize_apply, normalizedFittedReserveClassInternalColumn,
    LinearIsometryEquiv.apply_symm_apply]
  exact fittedReserveClassSpanProjection_column C ϑ j m s odd P b k

private theorem normalizedColumn_inner {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (P : Space3) (b d : Bool) (k l : ℕ) :
    let u (b : Bool) (k : ℕ) := fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
    let v (b : Bool) (k : ℕ) := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
    ⟪v b k, v d l⟫_ℂ = ⟪u b k, u d l⟫_ℂ :=
  (physicalDirectionRotation P).symm.inner_map_map _ _

theorem ae_physicalDirectionNormalizedReserve_orthonormal {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let v (b : Bool) (k : ℕ) := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
      (∀ b, Orthonormal ℂ (v b)) ∧ (∀ k l, ⟪v false k, v true l⟫_ℂ = 0) := by
  filter_upwards [ae_fittedReserveClassInternalColumn_orthonormal (c := c) C ϑ j m s odd hfloor]
    with P hP he
  obtain ⟨h, hc⟩ := hP he
  refine ⟨fun b => orthonormal_iff_ite.mpr (fun k l => ?_), fun k l => ?_⟩
  · rw [normalizedColumn_inner]
    exact orthonormal_iff_ite.mp (h b) k l
  · rw [normalizedColumn_inner]
    exact hc k l

theorem ae_physicalDirectionNormalizedReserve_apply {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd
      let v (b : Bool) (k : ℕ) := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
      ∀ x : InternalFibre, physicalDirectionNormalize R P x =
        ∑' i : Bool × ℕ, ⟪v i.1 i.2, x⟫_ℂ • v i.1 i.2 := by
  filter_upwards [ae_fittedReserveClassInternalColumn_orthonormal (c := c) C ϑ j m s odd hfloor]
    with P hP he
  let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd
  let U := physicalDirectionRotation P
  let u (b : Bool) (k : ℕ) := fittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
  let v (b : Bool) (k : ℕ) := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
  obtain ⟨h, hc⟩ := hP he
  change ∀ x : InternalFibre, physicalDirectionNormalize R P x =
    ∑' i : Bool × ℕ, ⟪v i.1 i.2, x⟫_ℂ • v i.1 i.2
  intro x
  have hEq : physicalDirectionNormalize R P x = U.symm (R P (U x)) := by
    rw [physicalDirectionNormalize_eq_conj]
    rfl
  rw [hEq, fittedReserveClassSpanProjection_apply C ϑ j m s odd P u (fun _ _ => rfl) h hc]
  have hInner (i : Bool × ℕ) : ⟪u i.1 i.2, U x⟫_ℂ = ⟪v i.1 i.2, x⟫_ℂ := by
    rw [← U.symm.inner_map_map, U.symm_apply_apply]
    rfl
  change U.symm.toContinuousLinearEquiv (∑' i : Bool × ℕ, ⟪u i.1 i.2, U x⟫_ℂ • u i.1 i.2) = _
  rw [U.symm.toContinuousLinearEquiv.map_tsum]
  simp only [map_smul, hInner]
  rfl

private theorem normalizedReserve_commutes {R : Op IH} {v : Bool → ℕ → InternalFibre}
    (hApply : ∀ x : InternalFibre, R x = ∑' i : Bool × ℕ, ⟪v i.1 i.2, x⟫_ℂ • v i.1 i.2)
    (hFixed : ∀ b k, physicalDirectionMate (v b k) = v b k) :
    Function.Commute physicalDirectionMate R := by
  intro x
  rw [hApply x, hApply (physicalDirectionMate x)]
  change physicalDirectionMate.toContinuousLinearEquiv
    (∑' i : Bool × ℕ, ⟪v i.1 i.2, x⟫_ℂ • v i.1 i.2) = _
  rw [physicalDirectionMate.toContinuousLinearEquiv.map_tsum]
  congr 1
  funext i
  change physicalDirectionMate (⟪v i.1 i.2, x⟫_ℂ • v i.1 i.2) = _
  rw [map_smulₛₗ, hFixed]
  have h := physicalDirectionMate_inner (v i.1 i.2) x
  rw [hFixed] at h
  exact congrArg (fun z : ℂ => z • v i.1 i.2) h.symm

end QG.Scalar.Scattering
