import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePositionSpread
import QG.Scalar.Integration.LocalTests.RegisteredTransferEdge
import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! Strict transfer of the square observable through the clipped opening test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical FourierTransform InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Scattering Fields Canonical.RadialDelay QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand nearBand_measurable)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private nearBand_count_le from QG.Scalar.Integration.LocalTests.RegisteredTransferPort
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private SquareFourierSpread openingSquareSymbol opening_norm_sq opening_norm_le_total
  square_nearbyMultiplier from QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePositionSpread

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem opening_square_symbol_eq (c : Constants) {n : ℕ} (z : Position n) {B : ℝ}
    (hCap : (freeTotal c.hbar (toShell z)).1 ≤ B) :
    openingSquareSymbol c B z = (relativeEntry_countSquareEnergy c.hbar).value n (toShell z) := by
  have h := (mul_le_mul_of_nonneg_left (opening_norm_le_total z) c.quantum.le).trans
    (by simpa only [freeTotal_time, Finset.mul_sum] using hCap)
  simp only [openingSquareSymbol, min_eq_left h, relativeEntry_countSquareEnergy, mul_pow,
    opening_norm_sq, Finset.mul_sum]

private theorem opening_square_port (c : Constants) (j : ℕ) :
    let X := base c
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let B := 64 * (c.mass * r j)
    let Q := X.F.energy.P (Icc 0 B)
    ∀ (p q : ℕ) (s : Spins (p + q)) {t : Set ℝ}, MeasurableSet t →
      ∀ v : completedHilbert.E, ∀ᵐ z ∂volume,
        (𝓕 (nearbyPort X (nearBand_measurable c j) p q s (Q (Sq.P t v))) :
          Lp ℂ 2 (volume : Measure (Position (p + q)))) z ≠ 0 →
        openingSquareSymbol c B z ∈ t ∧ p ≤ ⌈64 * r j ^ 4⌉₊ := by
  let X := base c
  let A := relativeEntry_countSquareEnergy c.hbar
  let Sq := A.spectral completedSectors
  let B := 64 * (c.mass * r j)
  let cap : Set ℝ := Icc 0 B
  let Q := X.F.energy.P cap
  dsimp only
  intro p q s t ht v
  let u := Q (Sq.P t v)
  have hSquare : ∀ᵐ k ∂volume, X.F.wave (p + q) (Sq.P t v) k =
      if A.value (p + q) k ∈ t then X.F.wave (p + q) v k else 0 :=
    A.spectral_event completedSectors t ht (p + q) v
  filter_upwards [nearbyPort_ae X (nearBand_measurable c j) p q s u,
    (toShell_preserving (p + q)).quasiMeasurePreserving.ae
      (energy_wave X (E := cap) measurableSet_Icc (p + q) (Sq.P t v)),
    (toShell_preserving (p + q)).quasiMeasurePreserving.ae hSquare] with z hz hQ hS
  intro hNonzero
  have hPattern : toShell z ∈ trialActivePattern (nearBand c j) (trialAnnularPattern p q) := by
    by_contra hNot
    apply hNonzero
    rw [hz, indicator_of_notMem hNot, mul_zero]
  change X.F.wave (p + q) u (toShell z) = _ at hQ
  have hClip : (freeTotal c.hbar (toShell z)).1 ∈ cap := by
    by_contra hNot
    apply hNonzero
    rw [hz, indicator_of_mem hPattern, hQ, ite_eq_right hNot, Pi.zero_apply, mul_zero]
  have hMem : A.value (p + q) (toShell z) ∈ t := by
    by_contra hNot
    apply hNonzero
    change X.F.wave (p + q) (Sq.P t v) (toShell z) = _ at hS
    rw [hz, indicator_of_mem hPattern, hQ, ite_eq_left hClip, hS, ite_eq_right hNot,
      Pi.zero_apply, mul_zero]
  exact ⟨(opening_square_symbol_eq c z hClip.2).symm ▸ hMem,
    nearBand_count_le c j (toShell z) hPattern hClip.2⟩

private theorem opening_square_inner_zero {n : ℕ} {e : Position n → ℝ} {w : ℝ}
    (A : Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)))
    (hA : SquareFourierSpread e w A) {s t : Set ℝ} (ht : MeasurableSet t)
    (hSep : ∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|)
    (u v : Lp ℂ 2 (volume : Measure (Position n)))
    (hu : ∀ᵐ z ∂volume, (𝓕 u : Lp ℂ 2 (volume : Measure (Position n))) z ≠ 0 → e z ∈ s)
    (hv : ∀ᵐ z ∂volume, (𝓕 v : Lp ℂ 2 (volume : Measure (Position n))) z ≠ 0 → e z ∈ t) :
    ⟪u,A v⟫_ℂ = 0 := by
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

/-- At any positive square-energy width the distance can be chosen so that
the actual position test, compressed by the standard free-energy cut,
has strict transfer for the full additive square observable. -/
theorem opening_square_position (c : Constants) (g : Bump) (j : ℕ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop,
      let E : Spectrum completedHilbert := (base c).F.energy
      let Q := E.P (Icc 0 (64 * (c.mass * r j)))
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      let T := Q * nearTest c g (fun _ => D) j * Q
      ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
        (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (Sq.P s).comp (T.comp (Sq.P t)) = 0 := by
  let X := base c
  let B := 64 * (c.mass * r j)
  let E : Spectrum completedHilbert := X.F.energy
  let Q := E.P (Icc 0 B)
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
  let m := ⌈64 * r j ^ 4⌉₊
  have hB : 0 < B := mul_pos (by norm_num) (mul_pos (mass_pos c) (by unfold r; positivity))
  filter_upwards [square_nearbyMultiplier c g m hB hw] with D hD
  dsimp only
  intro s t hs ht hSep
  let hNear := nearBand_measurable c j
  have hQ : Q.adjoint = Q := (E.symm _ measurableSet_Icc).adjoint_eq
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, Sq.P s (Q (nearTest c g (fun _ => D) j (Q (Sq.P t v))))⟫_ℂ = ⟪u,0⟫_ℂ
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    (Sq.symm s hs).adjoint_eq, ← ContinuousLinearMap.adjoint_inner_left, hQ]
  let K : Op X.H := nearbyLift c hNear g D
  let a : X.H.E := Q (Sq.P s u)
  let b : X.H.E := Q (Sq.P t v)
  change ⟪a, K b⟫_ℂ = 0
  have hPattern (p q : ℕ) : ⟪a, nearbyPattern X hNear g D p q b⟫_ℂ = 0 := by
    simp only [nearbyPattern, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ContinuousLinearMap.adjoint_inner_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    let U := nearbyPort X hNear p q i a
    let V := nearbyPort X hNear p q i b
    let A := nearbyMultiplier c g D (trialAnnularPattern p q)
    change ⟪U,A V⟫_ℂ = 0
    have hU := opening_square_port c j p q i hs u
    by_cases hp : p ≤ m
    · have hSpread : SquareFourierSpread (openingSquareSymbol c B) w A :=
        hD (p + q) (trialAnnularPattern p q) (by rwa [card_trialAnnularPattern])
      exact opening_square_inner_zero A hSpread ht hSep U V
        (hU.mono fun _ hz hn => (hz hn).1)
        ((opening_square_port c j p q i ht v).mono fun _ hz hn => (hz hn).1)
    · let F := Lp.fourierTransformₗᵢ (Position (p + q)) ℂ
      have hZero : F U = 0 := by
        apply Lp.ext
        filter_upwards [hU, Lp.coeFn_zero ℂ 2 (volume : Measure (Position (p + q)))] with z hz h0
        rw [h0]
        by_contra hn
        exact hp (hz hn).2
      rw [show U = 0 from F.injective (hZero.trans (map_zero F).symm), inner_zero_left]
  let L := (innerSL ℂ a).comp K
  have hCount (n : ℕ) : L (X.F.number.P {(n : ℝ)} b) = 0 := by
    have hCut : K (X.F.number.P {(n : ℝ)} b) =
        (∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, nearbyPattern X hNear g D z.1 z.2) b :=
      DFunLike.congr_fun (nearbyLift_cut c hNear g D n) b
    change ⟪a, K (X.F.number.P {(n : ℝ)} b)⟫_ℂ = 0
    rw [hCut, sum_apply, inner_sum]
    exact Finset.sum_eq_zero fun z _ => hPattern z.1 z.2
  have hSum : HasSum (fun n : ℕ => X.F.number.P {(n : ℝ)} b) b :=
    wickVertexDyadic_numberSector_sum completedSectors b
  exact (L.hasSum hSum).unique (hasSum_zero.congr_fun hCount)

end QG.Scalar.Dynamics.Einstein
