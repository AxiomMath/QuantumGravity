import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility

/-! Sharp radial compression commutes with the full projected shell construction. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

/-- The exact two-sided radial compression is compatible with normalized
Haar, scalar parity and momentum mate, including nonzero blocks. -/
theorem wickVertexDyadic_physicalSymmetry_compression {H : Hilbert} (S : Sectors H)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ShellObservable X) (B : ShellObservable Y) {p : Set X} {q : Set Y}
    (hp : MeasurableSet p) (hq : MeasurableSet q)
    (hP : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) → (A.value n k ∈ p ↔ A.value n l ∈ p))
    (hQ : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) → (B.value n k ∈ q ↔ B.value n l ∈ q))
    (T : Op H) :
    let P := (A.spectral S).P p
    let Q := (B.spectral S).P q
    P.comp ((wickVertexDyadic_physicalSymmetry S T).comp Q) =
      wickVertexDyadic_physicalSymmetry S (P.comp (T.comp Q)) := by
  intro P Q
  let V := wickVertexDyadic_physicalRotation S
  let Avg := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S)
  let L := ContinuousLinearMap.compL ℂ H.E H.E H.E P
  let R := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip Q
  let C := L.comp R
  have hComp (U : Op H) (v : H.E) : C U v = P (U (Q v)) := rfl
  obtain ⟨hRP, _, hSP, hMP⟩ := wickVertexDyadic_radialEvent_commutes S A hp hP
  obtain ⟨_, hRQ, hSQ, hMQ⟩ := wickVertexDyadic_radialEvent_commutes S B hq hQ
  have hAvg (U : Op H) : C (Avg U) = Avg (C U) := by
    ext v
    change P (∫ g, wickVertexDyadic_rotationOrbit V U (Q v) g ∂rotationHaar) =
      ∫ g, wickVertexDyadic_rotationOrbit V (C U) v g ∂rotationHaar
    have hInt := wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) U (Q v)
    have hApply :
        P (∫ g, wickVertexDyadic_rotationOrbit V U (Q v) g ∂rotationHaar) =
          ∫ g, P (wickVertexDyadic_rotationOrbit V U (Q v) g) ∂rotationHaar :=
      ((P.restrictScalars ℝ).integral_comp_comm hInt).symm
    rw [hApply]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      change P (V g (U ((V g).symm (Q v)))) = V g (C U ((V g).symm v))
      change ∀ g v, P (V g v) = V g (P v) at hRP
      change ∀ g v, (V g).symm (Q v) = Q ((V g).symm v) at hRQ
      rw [hRP, hRQ, hComp]
  have hSign (U : Op H) : C (wickVertexDyadic_signConjugate S U) =
      wickVertexDyadic_signConjugate S (C U) := by
    ext v
    change P (S.sign (U (S.sign (Q v)))) = S.sign (C U (S.sign v))
    rw [hSP, ← hSQ, hComp]
  have hMate (U : Op H) : C (wickVertexDyadic_mateConjugate S U) =
      wickVertexDyadic_mateConjugate S (C U) := by
    ext v
    change P (S.mate (U (S.mate (Q v)))) = S.mate (C U (S.mate v))
    rw [hMP, ← hMQ, hComp]
  change C (wickVertexDyadic_physicalSymmetry S T) = wickVertexDyadic_physicalSymmetry S (C T)
  let F (U : Op H) := (2⁻¹ : ℂ) • (Avg U + wickVertexDyadic_signConjugate S (Avg U))
  have hF : C (F T) = F (C T) := by
    unfold F
    rw [map_smul, map_add, hSign, hAvg]
  change C ((2⁻¹ : ℂ) • (F T - wickVertexDyadic_mateConjugate S (F T))) =
    (2⁻¹ : ℂ) • (F (C T) - wickVertexDyadic_mateConjugate S (F (C T)))
  rw [map_smul, map_sub, hMate, hF]

theorem wickVertexDyadic_projectedShell_energyCompression {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) {p q : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q) (T : Op H) :
    let E := (S.fock ħ).energy
    (E.P p).comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp (E.P q)) =
      wickVertexDyadic_projectedShell S ħ wE wSq ((E.P p).comp (T.comp (E.P q))) := by
  intro E
  have hRadial (J : Set ℝ) (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      (ShellObservable.charge ħ).value n k ∈ Prod.fst ⁻¹' J ↔
        (ShellObservable.charge ħ).value n l ∈ Prod.fst ⁻¹' J := by
    change (freeTotal ħ k).1 ∈ J ↔ (freeTotal ħ l).1 ∈ J
    simp only [freeTotal_time, h]
  have hSym := wickVertexDyadic_physicalSymmetry_compression S (ShellObservable.charge ħ)
    (ShellObservable.charge ħ) (measurable_fst hp) (measurable_fst hq) (hRadial p) (hRadial q) T
  change (E.P p).comp ((wickVertexDyadic_physicalSymmetry S T).comp (E.P q)) =
    wickVertexDyadic_physicalSymmetry S ((E.P p).comp (T.comp (E.P q))) at hSym
  unfold wickVertexDyadic_projectedShell
  rw [wickVertexDyadic_windowAverage_compression S ħ wE wSq _ hp hq, hSym]

end QG.Scalar.Fields
