import QG.Scalar.Integration.LocalTests.RegisteredTransferPort
import QG.Scalar.Integration.LocalTests.RegisteredNearbyAction
import QG.Scalar.Integration.LocalTests.RegisteredTransferPair

/-! The strict energy transfer of labelled ports survives the full count sum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (nearBand_measurable)
open Fields (wickVertexDyadic_numberSector_sum)

open private toShell from QG.Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem energySpread_inner_zero (c : Constants) {n : ℕ} {w : ℝ}
    (A : Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)))
    (hA : EnergySpread c w A) {s t : Set ℝ} (ht : MeasurableSet t)
    (hSep : ∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|)
    (u v : Lp ℂ 2 (volume : Measure (Position n)))
    (hu : ∀ᵐ z ∂volume, (𝓕 u : Lp ℂ 2 (volume : Measure (Position n))) z ≠ 0 →
      (freeTotal c.hbar (toShell z)).1 ∈ s)
    (hv : ∀ᵐ z ∂volume, (𝓕 v : Lp ℂ 2 (volume : Measure (Position n))) z ≠ 0 →
      (freeTotal c.hbar (toShell z)).1 ∈ t) : ⟪u,A v⟫_ℂ = 0 := by
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  rw [← F.inner_map_map u (A v), L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hA ht v hv] with z hz hOut
  change ⟪F u z, F (A v) z⟫_ℂ = 0
  by_cases hLeft : F u z = 0
  · rw [hLeft, inner_zero_left]
  · by_cases hRight : F (A v) z = 0
    · rw [hRight, inner_zero_right]
    · obtain ⟨y, hy, hw⟩ := hOut hRight
      exact (not_lt_of_ge (hSep _ (hz hLeft) y hy) hw).elim

/-- A common strict transfer width for the active patterns suffices for
the clipped band lift, uniformly over all spectator counts. -/
theorem nearLift_edge (c : Constants) (g : Bump) (j : ℕ) :
    ∃ m : ℕ, ∀ (D w : ℝ),
      (∀ p ≤ m, ∀ q, EnergySpread c w (nearbyMultiplier c g D (trialAnnularPattern p q))) →
      let E := (base c).F.energy
      let Q := E.P (Icc 0 (64 * (c.mass * r j)))
      ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
        (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → ∀ u v : completedHilbert.E,
        ⟪Q (E.P s u), nearbyLift c (nearBand_measurable c j) g D (Q (E.P t v))⟫_ℂ = 0 := by
  obtain ⟨m, hPort⟩ := nearPort_support c j
  refine ⟨m, ?_⟩
  intro D w hSpread
  dsimp only
  intro s t hs ht hSep u v
  let X := base c
  let E := X.F.energy
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  let a := Q (E.P s u)
  let b := Q (E.P t v)
  let hNear := nearBand_measurable c j
  let B : Op X.H := nearbyLift c hNear g D
  have hPattern (p q : ℕ) : ⟪a, nearbyPattern X hNear g D p q b⟫_ℂ = 0 := by
    simp only [nearbyPattern, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ContinuousLinearMap.adjoint_inner_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    let U := nearbyPort X hNear p q i a
    let V := nearbyPort X hNear p q i b
    let A := nearbyMultiplier c g D (trialAnnularPattern p q)
    change ⟪U,A V⟫_ℂ = 0
    have hU := hPort p q i hs u
    by_cases hp : p ≤ m
    · exact energySpread_inner_zero c A (hSpread p hp q) ht hSep U V
        (hU.mono fun _ hz hn => (hz hn).1) ((hPort p q i ht v).mono fun _ hz hn => (hz hn).1)
    · let F := Lp.fourierTransformₗᵢ (Position (p + q)) ℂ
      have hZero : F U = 0 := by
        apply Lp.ext
        filter_upwards [hU, Lp.coeFn_zero ℂ 2 (volume : Measure (Position (p + q)))] with z hz h0
        rw [h0]
        by_contra hn
        exact hp (hz hn).2
      rw [show U = 0 from F.injective (hZero.trans (map_zero F).symm), inner_zero_left]
  let L := (innerSL ℂ a).comp B
  have hCount (n : ℕ) : L (X.F.number.P {(n : ℝ)} b) = 0 := by
    have hCut : B (X.F.number.P {(n : ℝ)} b) =
        (∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, nearbyPattern X hNear g D z.1 z.2) b :=
      DFunLike.congr_fun (nearbyLift_cut c hNear g D n) b
    change ⟪a, B (X.F.number.P {(n : ℝ)} b)⟫_ℂ = 0
    rw [hCut, sum_apply, inner_sum]
    exact Finset.sum_eq_zero fun z _ => hPattern z.1 z.2
  have hSum : HasSum (fun n : ℕ => X.F.number.P {(n : ℝ)} b) b :=
    wickVertexDyadic_numberSector_sum completedSectors b
  exact (L.hasSum hSum).unique (hasSum_zero.congr_fun hCount)

end QG.Scalar.Integration.RegisteredNearby
