import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveSigned

/-! The two incident readings give the components of one Fourier coefficient. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

open private clockColumnCoeffOn_inner from QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair

set_option autoImplicit false

theorem flight_wave_read {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {q C : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) {l d : ℝ} (hl : 0 < l) (hd : l < d)
    {X : ℝ → ℝ} {u v χ : ℝ × ℝ → ℝ} (hCone : StationWaveCone 0 d D.B X u v)
    (hχ : StationWaveWindow 0 l d χ)
    {W : Label → ModeIndex → ℝ × ℝ → ℝ} (hW : StationWaveWard d 0 u v W)
    (hRead : StationWaveReading V (stationWaveFace d X W))
    {P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hc : ∀ p m, Continuous (P p m))
    (hPath : ∀ p m, m.type = .odd → ∀ s,
      ⇑(P p m s) =ᵐ[volume] fun r => stationWaveLoad χ (W p m) (s,r))
    {m : ModeIndex} (hm : m.type = .odd) (n : ℤ) (y : Lp ℂ 2 (volume : Measure ℝ))
    {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hAxis : ∀ s, (s,(0:ℝ)) ∉ tsupport w)
    (hF : Continuous (stationWavePolynomial l {n} (fun _ => y)))
    (hRep : ∀ s, ⇑(stationWavePolynomial l {n} (fun _ => y) s) =ᵐ[volume] fun r => w (s,r))
    {Y U Z A : ℝ × ℝ → ℝ} {k j : ℝ → ℝ}
    (hY : StationWaveAdvancedField 0 d (stationWavePotential id u v m) Y
      (stationWaveLoad χ (Complex.re ∘ w)))
    (hU : StationWaveBase 0 d (stationWavePotential id u v m) Y U k)
    (hk : StationWaveEdge D.B (k ∘ X))
    (hZ : StationWaveAdvancedField 0 d (stationWavePotential id u v m) Z
      (stationWaveLoad χ (Complex.im ∘ w)))
    (hA : StationWaveBase 0 d (stationWavePotential id u v m) Z A j)
    (hj : StationWaveEdge D.B (j ∘ X)) (p : Label) :
    let r := ⟪stationWaveCoeff hl (P p) (m,n),y⟫_ℂ
    2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B (k ∘ X)))).im = r.re ∧
    2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B (j ∘ X)))).im = r.im := by
  intro r
  have hField := hW p m hm
  have hTrace := hCone.trace hField
  have hPair := stationWaveProbeIntegral hl hd hχ hw hAxis hF hRep hY hZ hField
    (hc p m) (fun s _ => hPath p m hm s)
  have hCoeff :
      r = ∫ s in (0:ℝ)..l, ⟪stationWaveComplex (P p m s),
        stationWavePolynomial l {n} (fun _ => y) s⟫_ℂ := by
    calc
      r = ∫ s in (0:ℝ)..l, ⟪stationWaveComplex (P p m s),
          stationWavePolynomial (l-0) {n} (fun _ => y) s⟫_ℂ := by
        simpa only [r, stationWaveCoeff, stationWavePolynomial, Finset.sum_singleton,
          Function.comp_apply] using
          clockColumnCoeffOn_inner hl (stationWaveComplex.continuous.comp (hc p m)) n y
      _ = _ := by rw [sub_zero]
  rw [hCoeff]
  have hReal := hU.mixed hCone (hl.trans hd) hField
    (G := stationWaveFace d X W p m) (fun _ _ => rfl)
  have hImag := hA.mixed hCone (hl.trans hd) hField
    (G := stationWaveFace d X W p m) (fun _ _ => rfl)
  exact ⟨(hRead.edge p hm hTrace hk).trans (hReal.symm.trans hPair.1),
    (hRead.edge p hm hTrace hj).trans (hImag.symm.trans hPair.2)⟩

end QG.Scalar.Fields
