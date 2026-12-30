import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.Delay.DelayPieceProjection
import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! Motion of the exact logarithmic momentum pieces. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition Canonical.RadialDelay QG.Scalar.Binding

open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private Diagonal sign_diagonal mate_diagonal rotation_diagonal
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

private theorem pieceSet_norms {c : Constants} {W : Windows} {n : ℕ} {a : ℤ}
    {p q : Shell n} (hnorm : ∀ i, ‖p i‖ = ‖q i‖) :
    p ∈ pieceSet c W n a ↔ q ∈ pieceSet c W n a := by
  have hE : energy c p = energy c q := by
    unfold energy
    simp only [Boson.freeTotal_time, hnorm]
  have hleg (i : Fin n) : legEnergy c (p i) = legEnergy c (q i) := by
    rw [legEnergy, legEnergy, hnorm]
  simp only [pieceSet, windowSet, mem_ofPred_eq, fastLegs, hE, hleg]

private def pieceScalar (c : Constants) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (m : ℕ) (k : Shell m) : ℂ :=
  if k ∈ delaySinglePieceSet c d n a m then 1 else 0

private theorem pieceScalar_norms {c : Constants} {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (m : ℕ) {p q : Shell m} (h : ∀ i, ‖p i‖ = ‖q i‖) :
    pieceScalar c d n a m p = pieceScalar c d n a m q := by
  by_cases hm : n = m
  · subst m
    simp only [pieceScalar, delaySinglePieceSet, dite_true, pieceSet_norms h]
  · simp [pieceScalar, delaySinglePieceSet, hm]

private theorem piece_diagonal {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (n : ℕ) (a : ℤ) :
    Diagonal x (Pna x d n a) (pieceScalar c d n a) := by
  intro m v
  filter_upwards [delayPna_wave x d n a v m] with k hk
  rw [hk]
  by_cases h : k ∈ delaySinglePieceSet c d n a m <;> simp [pieceScalar, Set.indicator, h]

/-- The canonical momentum piece is preserved by each physical radial motion. -/
theorem Pna_commute {c : Constants} (S : RadialMotion) (x : Realized c)
    {M : UpperMesh} (d : Design c M) (n : ℕ) (a : ℤ) (v : x.H.E) :
    Pna x d n a (S.act x v) = S.act x (Pna x d n a v) := by
  have hd := piece_diagonal x d n a
  cases S with
  | sign => exact sign_diagonal x hd v
  | mate =>
    apply mate_diagonal x hd _ v
    intro m k
    rw [pieceScalar_norms d n a m (p := -k) (q := k) (fun i => norm_neg _)]
    by_cases h : k ∈ delaySinglePieceSet c d n a m <;> simp [pieceScalar, h]
  | spatial y =>
    apply wave_extensionality x.F
    intro m
    filter_upwards [hd m (freeTranslation x (0,y) v), hd m v,
      wave_bounded x (charBB c.hbar (0,y)) m v,
      wave_bounded x (charBB c.hbar (0,y)) m (Pna x d n a v)]
      with k h₁ h₂ h₃ h₄
    change x.F.wave m (Pna x d n a (freeTranslation x (0,y) v)) k =
      x.F.wave m (freeTranslation x (0,y) (Pna x d n a v)) k
    rw [h₁, freeTranslation, h₃, h₄, h₂, smul_comm]
  | rotate A hA =>
    apply rotation_diagonal x hd A hA _ v
    intro m k
    exact pieceScalar_norms d n a m fun i =>
      (vacancyLorentzRotation A hA).val.symm.norm_map (k i)

end QG.Scalar.Scattering.RadialMotion
