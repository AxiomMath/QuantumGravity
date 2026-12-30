import QG.Scalar.Measurements.Stations.Optics.StationLowBox
import QG.Scalar.Measurements.Stations.Optics.StationLowProjection

/-! Coverage of the closed conformal cone by the signed low chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- A shifted rectangle of nonzero low pivots supplies one chart for the whole cone. -/
theorem StationProbeChart.lowRange {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b d t : ℝ} {P : SeedDiamondRawInputs e z τ b}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (ht : t ≤ 0) (hd : 0 < d)
    (he : Q (0,d) = (0,P.rim))
    {η σ δ : ℝ} (hη : η ≠ 0)
    {W : QuotientPoint → ℝ}
    (hw : ContDiffOn ℝ ∞ W {p : QuotientPoint | |p.1+σ| < δ ∧ |p.2| < δ})
    (hpos : ∀ p : QuotientPoint, |p.1+σ| < δ → |p.2| < δ → W p ≠ 0)
    (hread : ∀ p ∈ P.U ×ˢ P.S, |p.1+σ| < δ → |p.2| < δ → 0 ≤ p.2 →
      radialSliceDeriv P.fields.φ p ≠ 0 ∧ angularSliceDeriv P.fields.φ p ≠ 0 ∧
      (0 < p.2 → seedMasterDipolePivot P p = p.2^5 * η^2 * W p))
    (hsmall : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 →
      |(Q p).1 + σ| < δ ∧ (Q p).2 < δ) :
    ∃ L : SeedMasterLowChart P,
      ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I := by
  obtain ⟨K, hK, hZero, hTime, R, hRim, hRadius, hRadial, hImage⟩ :=
    h.lowProjection ht hd he hsmall
  let S : Set QuotientPoint := {p | |p.1 + σ| < δ ∧ |p.2| < δ}
  let O : Set QuotientPoint := (P.U ×ˢ P.S) ∩ S
  have hS : IsOpen S :=
    (isOpen_lt ((continuous_fst.add continuous_const).abs) continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hO : IsOpen O := (P.open_u.prod P.open_s).inter hS
  have hSmooth : ContDiffOn ℝ ∞ (fun p => η^2 * W p) O :=
    contDiffOn_const.mul (hw.mono inter_subset_right)
  have hFactor (p : QuotientPoint) (hp : p ∈ O) (hr : 0 < p.2) :
      seedMasterDipolePivot P p = p.2^5 * (η^2 * W p) :=
    ((hread p hp.1 hp.2.1 hp.2.2 hr.le).2.2 hr).trans (mul_assoc _ _ _)
  have hGood (p : QuotientPoint) (hp : p ∈ K ×ˢ Icc 0 R) :
      p ∈ O ∧ η^2 * W p ≠ 0 ∧
        radialSliceDeriv P.fields.φ p ≠ 0 ∧ angularSliceDeriv P.fields.φ p ≠ 0 := by
    obtain ⟨hu, hShift⟩ := hTime p.1 hp.1
    have hDom : p ∈ P.U ×ˢ P.S := ⟨hu, hRadial hp.2⟩
    have hAbs : |p.2| < δ := by
      rw [abs_of_nonneg hp.2.1]
      exact hp.2.2.trans_lt hRadius
    obtain ⟨hf, ha, _⟩ := hread p hDom hShift hAbs hp.2.1
    exact ⟨⟨hDom, hShift, hAbs⟩, mul_ne_zero (pow_ne_zero 2 hη) (hpos p hShift hAbs), hf, ha⟩
  obtain ⟨L, hL⟩ := stationLowBox P hK hZero hRim hO inter_subset_left hSmooth hFactor hGood
  exact ⟨L, fun p ht' hd' hr => hL (hImage p ht' hd' hr)⟩

end QG.Scalar.Measurements.Stations
