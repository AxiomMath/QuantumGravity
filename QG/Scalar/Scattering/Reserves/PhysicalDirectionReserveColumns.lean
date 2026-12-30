import QG.Scalar.Scattering.Reserves.PhysicalDirectionReserveCartesian
import QG.Scalar.Scattering.Reserves.PhysicalDirectionNormalization
import QG.Scalar.Scattering.Reserves.FittedReserveClassTransport

/-! The actual four-particle and higher-count reserve columns, written in
standard directional coordinates on a common conull set for each count. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Canonical.LogMass QG.Canonical.CellReserve QG.Canonical.RadialDelay
open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation representation_ae spatial)
open BindingSourceRotation (spinMix)
open private spatial_mul spatial_inv representation_occupation from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private physicalAxialFrame_spatial from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile
open private fourOccupation from QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
open private largeOccupation from QG.Scalar.Scattering.Reserves.LargeReserveHilbertColumns

local notation "legs[" m "]" => 2 + (m + 1)

private theorem physicalDirectionFrame_transverse {P Q : Space3} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let g := physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹
    spatial g (reservePlaneE P) = reservePlaneE Q ∧ spatial g (reservePlaneF P) = reservePlaneF Q := by
  let g := physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹
  have hAxis (i : Axis) : spatial g (spatial (physicalDirectionFrame P) (axis i)) =
      spatial (physicalDirectionFrame Q) (axis i) := by
    dsimp only [g]
    rw [spatial_mul, spatial_inv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  constructor
  · exact ((congrArg (spatial g) (physicalAxialFrame_spatial P hP 1)).symm.trans (hAxis 1)).trans
      (physicalAxialFrame_spatial Q hQ 1)
  · exact ((congrArg (spatial g) (physicalAxialFrame_spatial P hP 2)).symm.trans (hAxis 2)).trans
      (physicalAxialFrame_spatial Q hQ 2)

private theorem reserveInternalColumn_direction_rotate (g : VacancySO3) (n : ℕ) (v w : InternalFibre)
    (a b : Shell n → Spins (n+1) → ℂ)
    (hV : ∀ t ≠ n, v t = 0) (hW : ∀ t ≠ n, w t = 0)
    (hA : ∀ᵐ q : Shell n ∂volume, ∀ σ, v n σ q = a q σ)
    (hB : ∀ᵐ q : Shell n ∂volume, ∀ σ, w n σ q = b q σ)
    (hRot : ∀ q, b (spatial g ∘ q) = spinMix (spatial g) (a q)) :
    representation g v = w := by
  apply lp.ext
  funext t
  by_cases ht : t = n
  · subst t
    apply lp.ext
    funext σ
    apply Lp.ext
    let R := spatial g
    let J := vacancyShellIsometry R.symm n
    have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [representation_ae g v n σ, hJ.ae hA, hB] with q h₁ h₂ h₃
    change representation g v n σ q = w n σ q
    rw [h₁, h₃]
    change spinMix R (fun τ => v n τ (J q)) σ = b q σ
    change ∀ τ, v n τ (J q) = a (J q) τ at h₂
    simp_rw [h₂]
    have heq : R ∘ J q = q := funext (fun i => R.apply_symm_apply (q i))
    calc
      _ = b (R ∘ J q) σ := (congrFun (hRot (J q)) σ).symm
      _ = b q σ := congrArg (fun p => b p σ) heq
  · rw [representation_occupation, hV t ht, hW t ht, map_zero]

private theorem fourReserveInternalColumn_direction_rotate (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {P Q : Space3}
    (hP : eligible c M j P) (hQ : eligible c M j Q) (hNorm : ‖P‖ = ‖Q‖)
    (hWaveP : ∀ᵐ q : Shell 3 ∂volume, ∀ σ,
      fourReserveInternalColumn c M ϑ j right s odd k P 3 σ q =
        fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q σ)
    (hWaveQ : ∀ᵐ q : Shell 3 ∂volume, ∀ σ,
      fourReserveInternalColumn c M ϑ j right s odd k Q 3 σ q =
        fourReserveCartesianRealColumn c M ϑ j right s odd k Q 3 q σ) :
    representation (physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹)
      (fourReserveInternalColumn c M ϑ j right s odd k P) =
      fourReserveInternalColumn c M ϑ j right s odd k Q := by
  let g := physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹
  let A := physicalRotationLorentz g
  let hA := physicalRotationLorentz_rest g
  have hR : (vacancyLorentzRotation A hA).val = spatial g := physicalRotationLorentz_spatial g
  have hPQ : spatial g P = Q := physicalDirectionFrame_transport hP.1 hQ.1 hNorm
  obtain ⟨he, hf⟩ := physicalDirectionFrame_transverse hP.1 hQ.1
  change spatial g (reservePlaneE P) = reservePlaneE Q at he
  change spatial g (reservePlaneF P) = reservePlaneF Q at hf
  have hE' : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneE P) = reservePlaneE (R P) := by
    dsimp only
    rwa [hR, hPQ]
  have hF' : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneF P) = reservePlaneF (R P) := by
    dsimp only
    rwa [hR, hPQ]
  refine reserveInternalColumn_direction_rotate g 3 _ _ _ _ ?_ ?_ hWaveP hWaveQ ?_
  · intro t ht
    exact lp.single_apply_ne 2 3 (fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)) ht
  · intro t ht
    exact lp.single_apply_ne 2 3 (fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k Q)) ht
  · intro q
    have hr := fourReserveCartesianRealColumn_direction_rotate c M ϑ j right s odd k A hA P hE' hF' q
    dsimp only at hr
    rwa [hR, hPQ] at hr

private theorem largeReserveInternalColumn_direction_rotate {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {P Q : Space3}
    (hP : eligible c M j P) (hQ : eligible c M j Q) (hNorm : ‖P‖ = ‖Q‖)
    (hWaveP : ∀ᵐ q : Shell legs[m] ∂volume, ∀ σ,
      largeReserveInternalColumn (c := c) C ϑ j m right s odd k P legs[m] σ q =
        reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q σ)
    (hWaveQ : ∀ᵐ q : Shell legs[m] ∂volume, ∀ σ,
      largeReserveInternalColumn (c := c) C ϑ j m right s odd k Q legs[m] σ q =
        reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k Q legs[m] q σ) :
    representation (physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹)
      (largeReserveInternalColumn (c := c) C ϑ j m right s odd k P) =
      largeReserveInternalColumn (c := c) C ϑ j m right s odd k Q := by
  let g := physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹
  let A := physicalRotationLorentz g
  let hA := physicalRotationLorentz_rest g
  have hR : (vacancyLorentzRotation A hA).val = spatial g := physicalRotationLorentz_spatial g
  have hPQ : spatial g P = Q := physicalDirectionFrame_transport hP.1 hQ.1 hNorm
  obtain ⟨he, hf⟩ := physicalDirectionFrame_transverse hP.1 hQ.1
  change spatial g (reservePlaneE P) = reservePlaneE Q at he
  change spatial g (reservePlaneF P) = reservePlaneF Q at hf
  have hE' : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneE P) = reservePlaneE (R P) := by
    dsimp only
    rwa [hR, hPQ]
  have hF' : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneF P) = reservePlaneF (R P) := by
    dsimp only
    rwa [hR, hPQ]
  refine reserveInternalColumn_direction_rotate g legs[m] _ _ _ _ ?_ ?_ hWaveP hWaveQ ?_
  · intro t ht
    exact lp.single_apply_ne 2 legs[m]
      (largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P)) ht
  · intro t ht
    exact lp.single_apply_ne 2 legs[m]
      (largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k Q)) ht
  · intro q
    have hr := reserveHalfCartesianRealColumn_direction_rotate (c := c) C ϑ j m right s odd k A hA P hE' hF' q
    dsimp only at hr
    rwa [hR, hPQ] at hr

/-- The actual reserve column associated to the fitted count selector. -/
def fittedReserveClassInternalColumn {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j : ℕ) (m : Option ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : InternalFibre :=
  match m with
  | none => fourReserveInternalColumn c M ϑ j right s odd k P
  | some m => largeReserveInternalColumn (c := c) C ϑ j m right s odd k P

/-- Express the phased physical column in the standard axial coordinates. -/
def normalizedFittedReserveClassInternalColumn {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j : ℕ) (m : Option ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : InternalFibre :=
  (physicalDirectionRotation P).symm (fittedReserveClassInternalColumn (c := c) C ϑ j m right s odd k P)

theorem stronglyMeasurable_normalizedFittedReserveClassInternalColumn {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) (j : ℕ) (m : Option ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    StronglyMeasurable (normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m right s odd k) := by
  have h : StronglyMeasurable (fittedReserveClassInternalColumn (c := c) C ϑ j m right s odd k) := by
    cases m with
    | none => exact fourReserveInternalColumn_stronglyMeasurable c M ϑ j right s odd k
    | some m => exact largeReserveInternalColumn_stronglyMeasurable (c := c) C ϑ j m right s odd k
  have hInv (P : Space3) : representation (physicalDirectionFrame P)⁻¹ =
      (physicalDirectionRotation P).symm := directionRepresentation_inv _
  change StronglyMeasurable (fun P : Space3 => (physicalDirectionRotation P).symm
    (fittedReserveClassInternalColumn (c := c) C ϑ j m right s odd k P))
  simp_rw [← hInv]
  exact stronglyMeasurable_directionRepresentation (fun P => (physicalDirectionFrame P)⁻¹)
    physicalDirectionFrame_measurable.inv _ h

private theorem exists_normalizedReserveColumn_direction_laws {c : Constants} {M : UpperMesh} (j : ℕ)
    (u : Bool → ℤ → Bool → ℕ → Space3 → InternalFibre) {D : Set Space3}
    (hD : ∀ᵐ P ∂volume, P ∈ D)
    (hRot : ∀ P ∈ D, ∀ Q ∈ D, eligible c M j P → eligible c M j Q → ‖P‖ = ‖Q‖ → ∀ right s odd k,
      representation (physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹) (u right s odd k P) =
        u right s odd k Q)
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      internalFibreMate (u right s odd k (-P)) = u right s odd k P)
    (hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      u right s odd k P ∈ (physicalAxialAction P).classSpace (-s) odd) :
    let v (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) :=
      (physicalDirectionRotation P).symm (u right s odd k P)
    ∃ E : Set Space3, MeasurableSet E ∧ E ⊆ {P | eligible c M j P} ∧
      (∀ᵐ P ∂volume, eligible c M j P → P ∈ E) ∧
      (∀ P ∈ E, ∀ right s odd k,
        physicalDirectionMate (v right s odd k P) = v right s odd k P ∧
        v right s odd k P ∈ standardDirectionAxialAction.classSpace (-s) odd) ∧
      ∀ P ∈ E, ∀ Q ∈ E, ‖P‖ = ‖Q‖ → ∀ right s odd k,
        v right s odd k P = v right s odd k Q := by
  let v (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) :=
    (physicalDirectionRotation P).symm (u right s odd k P)
  let E₀ := {P : Space3 | eligible c M j P}
  have hE₀ : MeasurableSet E₀ := measurableSet_eligible c M j
  have hDneg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hD
  have hGood : ∀ᵐ P : Space3 ∂(volume.restrict E₀),
      eligible c M j P ∧ P ∈ D ∧ -P ∈ D ∧
      (∀ right s odd k, internalFibreMate (u right s odd k (-P)) = u right s odd k P) ∧
      (∀ right s odd k, u right s odd k P ∈ (physicalAxialAction P).classSpace (-s) odd) := by
    apply (ae_restrict_iff' hE₀).mpr
    filter_upwards [hD, hDneg, hMate, hClass] with P hp hn hm hc he
    exact ⟨he, hp, hn, hm he, hc he⟩
  obtain ⟨E, hEfull, hE, hOn⟩ := hGood.exists_measurable_mem
  have hEq (P Q : Space3) (hp : P ∈ D) (hq : Q ∈ D) (hEP : eligible c M j P) (hEQ : eligible c M j Q)
      (hNorm : ‖P‖ = ‖Q‖) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
      v right s odd k P = v right s odd k Q := by
    apply (physicalDirectionRotation Q).injective
    have hr := hRot P hp Q hq hEP hEQ hNorm right s odd k
    rw [directionRepresentation_mul, directionRepresentation_inv] at hr
    change physicalDirectionRotation Q (v right s odd k P) = u right s odd k Q at hr
    exact hr.trans ((physicalDirectionRotation Q).apply_symm_apply _).symm
  refine ⟨E, hE, fun P hp => (hOn P hp).1, (ae_restrict_iff' hE₀).mp hEfull, ?_, ?_⟩
  · intro P hp right s odd k
    obtain ⟨he, hP, hNeg, hM, hC⟩ := hOn P hp
    have hNegE : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using he
    have hn := hEq P (-P) hP hNeg he hNegE (norm_neg P).symm right s odd k
    let w := v right s odd k P
    have hForward : physicalDirectionRotation P w = u right s odd k P :=
      (physicalDirectionRotation P).apply_symm_apply _
    have hBackward : physicalDirectionRotation (-P) w = u right s odd k (-P) := by
      change physicalDirectionRotation (-P) (v right s odd k P) = _
      rw [hn]
      exact (physicalDirectionRotation (-P)).apply_symm_apply _
    constructor
    · change physicalDirectionMate w = w
      apply (physicalDirectionRotation (-P)).injective
      have hm := congrArg internalFibreMate (hM right s odd k)
      rw [internalFibreMate_involutive] at hm
      rw [← physicalDirectionMate_transport he.1, hForward, hBackward]
      exact hm.symm
    · have hc : (physicalAxialAction P).classProjection (-s) odd (u right s odd k P) = u right s odd k P :=
        sub_eq_zero.mp (hC right s odd k)
      change standardDirectionAxialAction.classProjection (-s) odd w - w = 0
      apply sub_eq_zero.mpr
      apply (physicalDirectionRotation P).injective
      rw [← physicalDirection_classProjection_transport, hForward]
      exact hc
  · intro P hp Q hq hNorm right s odd k
    exact hEq P Q (hOn P hp).2.1 (hOn Q hq).2.1 (hOn P hp).1 (hOn Q hq).1 hNorm right s odd k

set_option maxHeartbeats 650000 in
/-- For either count selector, the normalized columns have the correct
fixed axial class and are fixed by the standard mate. They agree on
equal-radius points of one measurable conull subset of eligibility,
simultaneously for both lanes, all weights and parities, and every index. -/
theorem exists_normalizedFittedReserveClassInternalColumn_conull {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) (j : ℕ) (m : Option ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    let v := normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m
    ∃ E : Set Space3, MeasurableSet E ∧ E ⊆ {P | eligible c M j P} ∧
      (∀ᵐ P ∂volume, eligible c M j P → P ∈ E) ∧
      (∀ P ∈ E, ∀ right s odd k,
        physicalDirectionMate (v right s odd k P) = v right s odd k P ∧
        v right s odd k P ∈ standardDirectionAxialAction.classSpace (-s) odd) ∧
      ∀ P ∈ E, ∀ Q ∈ E, ‖P‖ = ‖Q‖ → ∀ right s odd k,
        v right s odd k P = v right s odd k Q := by
  cases m with
  | none =>
    let D : Set Space3 := {P | eligible c M j P → ∀ right s odd k,
      ∀ᵐ q : Shell 3 ∂volume, ∀ σ, fourReserveInternalColumn c M ϑ j right s odd k P 3 σ q =
        fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q σ}
    have hWave (right : Bool) (s : ℤ) (odd : Bool) := ae_fourReserveInternalColumn_wave c M ϑ j right s odd
    have hD : ∀ᵐ P ∂volume, P ∈ D := by
      filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ae_all_iff.mpr (hWave r s)] with P hP he r s odd k
      exact hP r s odd he k
    exact exists_normalizedReserveColumn_direction_laws j (fourReserveInternalColumn c M ϑ j) hD
      (fun P hP Q hQ heP heQ hNorm r s odd k =>
        fourReserveInternalColumn_direction_rotate c M ϑ j r s odd k heP heQ hNorm
          (hP heP r s odd k) (hQ heQ r s odd k))
      (ae_fourReserveInternalColumn_mate c M ϑ j)
      ((ae_fourReserveInternalColumn_mem_class c M ϑ j).mono fun _ h he => h he.1 he)
  | some m =>
    let D : Set Space3 := {P | eligible c M j P → ∀ right s odd k,
      ∀ᵐ q : Shell legs[m] ∂volume, ∀ σ, largeReserveInternalColumn (c := c) C ϑ j m right s odd k P legs[m] σ q =
        reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q σ}
    have hWave (right : Bool) (s : ℤ) (odd : Bool) := ae_largeReserveInternalColumn_wave (c := c) C ϑ j m hfloor right s odd
    have hD : ∀ᵐ P ∂volume, P ∈ D := by
      filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ae_all_iff.mpr (hWave r s)] with P hP he r s odd k
      exact hP r s odd he k
    exact exists_normalizedReserveColumn_direction_laws j (largeReserveInternalColumn (c := c) C ϑ j m) hD
      (fun P hP Q hQ heP heQ hNorm r s odd k =>
        largeReserveInternalColumn_direction_rotate C ϑ j m r s odd k heP heQ hNorm
          (hP heP r s odd k) (hQ heQ r s odd k))
      (ae_largeReserveInternalColumn_mate (c := c) C ϑ j m hfloor)
      ((ae_largeReserveInternalColumn_mem_class (c := c) C ϑ j m hfloor).mono fun _ h he => h he.1 he)

end QG.Scalar.Scattering
