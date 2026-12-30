import QG.Scalar.Scattering.Reserves.MeasurableCellSplice
import QG.Scalar.Scattering.Reserves.ReturnedCellSplice

/-! Assemble the measurable returning splice on the conull set of good physical fibres. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open RadialDelay CellReserve
open BindingSourceBundle (InternalFibre)
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
open private measurable_adjoint_fixed from QG.Scalar.Scattering.Reserves.MeasurableCellSplice
open private partial_mul_initial from QG.Scalar.Scattering.Reserves.ReserveSplice

local instance : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable

private def cellSpliceOn (G : Set Space3) (D : G → ReserveSpliceData ℂ InternalFibre)
    (P : Space3) : Op internalFibreHilbert :=
  if h : P ∈ G then (D ⟨P, h⟩).splice else 0

private theorem measurable_cellSpliceOn [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {G : Set Space3} (hG : MeasurableSet G) (D : G → ReserveSpliceData ℂ InternalFibre)
    (hD : ReserveSpliceData.MeasurableData D) (v : InternalFibre) :
    Measurable (fun P => cellSpliceOn G D P v) := by
  have hm := (MeasurableEmbedding.subtype_coe hG).measurable_extend
    (ReserveSpliceData.measurable_splice_apply hD (measurable_const (a := v)))
    (measurable_const (a := (0 : InternalFibre)))
  have hEq : (fun P => cellSpliceOn G D P v) =
      Function.extend Subtype.val (fun a => (D a).splice v) (fun _ => 0) := by
    funext P
    by_cases hP : P ∈ G
    · rw [cellSpliceOn, dite_eq_left hP]
      exact (Function.Injective.extend_apply Subtype.val_injective (fun a : G => (D a).splice v) (fun _ : Space3 => (0 : InternalFibre)) (⟨P,hP⟩ : G)).symm
    · have hRange : P ∉ Set.range ((↑) : G → Space3) := by simpa using hP
      rw [cellSpliceOn, dite_eq_right hP, Function.extend_apply' _ _ _ hRange]
      rfl
  rw [hEq]
  exact hm

set_option maxHeartbeats 600000 in
/-- A measurable completion on a Borel set of good axial/parity fibres gives a
measurable returning completion on every eligible fibre up to a common null set.
The covariance premises concern the trial and free cuts and the prescribed
retained polar, and allow exceptional momenta for each identity. -/
theorem exists_measurable_returningPhysicalCellSplice [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] (c : Constants) (M : UpperMesh) (j : ℕ) (s : ℤ) (odd : Bool)
    {G : Set Space3} (hG : MeasurableSet G) (D : G → ReserveSpliceData ℂ InternalFibre)
    (hD : ReserveSpliceData.MeasurableData D)
    (X Z Q F : Space3 → Op internalFibreHilbert)
    (hCell : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      ∃ h : P ∈ G, (D ⟨P,h⟩).trial = X P ∧ (D ⟨P,h⟩).target = Z P ∧
        (D ⟨P,h⟩).retained = Q P ∧ (D ⟨P,h⟩).polar = F P)
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      conjugateInternal (X (-P)) = X P ∧ conjugateInternal (Z (-P)) = Z P ∧
      conjugateInternal (Q (-P)) = Q P ∧ conjugateInternal (F (-P)) = F P)
    (hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let C := (physicalAxialAction P).classProjection s odd
      C * X P = X P ∧ C * Z P = Z P) :
    ∃ L : Space3 → Op internalFibreHilbert,
      (∀ w : Space3 → InternalFibre, Measurable w → Measurable (fun P => L P (w P)) ∧
        Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let C := (physicalAxialAction P).classProjection s odd
        (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧
        L P * Q P = F P ∧ L P * C = L P ∧ C * L P = L P) := by
  let L₀ := cellSpliceOn G D
  let L := returnedCellSplice L₀
  have hL : ∀ v, Measurable (fun P => L P v) :=
    measurable_returnedCellSplice L₀ (measurable_cellSpliceOn hG D hD)
  refine ⟨L, fun w hw => ⟨measurable_operatorFamily_apply hL hw,
    measurable_operatorFamily_apply (measurable_adjoint_fixed hL) hw⟩,
    fun _ hP => returnedCellSplice_mate L₀ hP, ?_⟩
  have hNeg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hCell
  filter_upwards [hCell, hNeg, hMate, hClass] with P hP hNegP hM hC hE
  let C := (physicalAxialAction P).classProjection s odd
  obtain ⟨hG₀, hX₀, hZ₀, hQ₀, hF₀⟩ := hP hE
  have hNE : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using hE
  have hSpec (p : Space3) (hg : p ∈ G) (hx : (D ⟨p,hg⟩).trial = X p)
      (hz : (D ⟨p,hg⟩).target = Z p) (hq : (D ⟨p,hg⟩).retained = Q p)
      (hf : (D ⟨p,hg⟩).polar = F p) :
      (L₀ p).adjoint * L₀ p = X p ∧ L₀ p * (L₀ p).adjoint = Z p ∧ L₀ p * Q p = F p := by
    rw [show L₀ p = (D ⟨p,hg⟩).splice by simp only [L₀, cellSpliceOn, dite_eq_left hg],
      ← hx, ← hz, ← hq, ← hf]
    exact ⟨(D ⟨p,hg⟩).splice_initial, (D ⟨p,hg⟩).splice_final, (D ⟨p,hg⟩).splice_retained⟩
  have hLocal : (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧ L P * Q P = F P := by
    by_cases h : P ∈ upperReturnHalf
    · simpa only [L, returnedCellSplice, ite_eq_left h] using hSpec P hG₀ hX₀ hZ₀ hQ₀ hF₀
    · obtain ⟨hG₁, hX₁, hZ₁, hQ₁, hF₁⟩ := hNegP hNE
      obtain ⟨hi, hf, hp⟩ := hSpec (-P) hG₁ hX₁ hZ₁ hQ₁ hF₁
      obtain ⟨hMX, hMZ, hMQ, hMF⟩ := hM hE
      change conjugateInternal (X (-P)) = X P at hMX
      simp only [L, returnedCellSplice, ite_eq_right h]
      rw [conjugateInternal_adjoint, ← conjugateInternal_mul, ← conjugateInternal_mul,
        hi, hf, hMX, hMZ, ← hMQ, ← conjugateInternal_mul, hp, hMF]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hInitial, hFinal, hPolar⟩ := hLocal
  obtain ⟨hCX, hCZ⟩ := hC hE
  have hProjection := (physicalAxialAction P).classProjection_isStarProjection s odd
  have hXProjection : IsStarProjection (X P) := hX₀ ▸ (D ⟨P,hG₀⟩).trial_proj
  have hLX : L P * X P = L P := partial_mul_initial hXProjection hInitial
  have hZL : Z P * L P = L P := by rw [← hFinal, mul_assoc, hInitial, hLX]
  have hXC : X P * C = X P := by
    simpa only [star_mul, hProjection.isSelfAdjoint.star_eq, hXProjection.isSelfAdjoint.star_eq] using
      congrArg star hCX
  refine ⟨hInitial, hFinal, hPolar, ?_, ?_⟩
  · calc
      L P * C = (L P * X P) * C := by rw [hLX]
      _ = L P := by rw [mul_assoc, hXC, hLX]
  · calc
      C * L P = C * (Z P * L P) := by rw [hZL]
      _ = L P := by rw [← mul_assoc, hCZ, hZL]

end QG.Scalar.Scattering
