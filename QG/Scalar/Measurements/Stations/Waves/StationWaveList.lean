import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialRep
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveQuadratures

/-! From the individual harmonic solutions to the signed comparison in the frame. -/

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- A Dirichlet trace on each harmonic suffices. The coefficient list
can have repeated angular modes, with arbitrary complex radial vectors. -/
theorem stationWaveList {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) {a l L : ℝ} (ha : a < l) (hL : 0 < L)
    (T : Tangent) (K : StationWaveColumns)
    (P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hc : ∀ w m, Continuous (P w m))
    (hTest : ∀ (w : Label) (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)),
      (⟪stationWaveTest c T w,K i y⟫_ℂ).im +
        (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj y)⟫_ℂ).im =
      (⟪stationWaveCoeff ha (P w) i,y⟫_ℂ).re)
    (hMode : ∀ (m : ModeIndex) (w : ℝ × ℝ → ℂ), ContDiff ℝ ∞ w →
      (∀ s, (s,(0:ℝ)) ∉ tsupport w) → ∀ F : ℝ → Lp ℂ 2 (volume : Measure ℝ),
      Continuous F → (∀ s, ⇑(F s) =ᵐ[volume] fun x => w (s,x)) →
      ∃ (f g : ℝ → ℝ) (U : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
        StationWaveEdge D.B f ∧ StationWaveEdge D.B g ∧ ContinuousOn U (Icc a l) ∧
        (1+(m.degree:ℝ))^2 * (∫ s in a..l, ‖U s‖^2) ≤ L^2 * (∫ s in a..l, ‖F s‖^2) ∧
        (∫ s in (0:ℝ)..D.B, f s * deriv g s - deriv f s * g s) =
          (∫ s in a..l, (⟪U s,F s⟫_ℂ).im) ∧
        ∀ p : Label, let r := ∫ s in a..l, ⟪stationWaveComplex (P p m s),F s⟫_ℂ
          2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B f))).im = r.re ∧
          2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B g))).im = r.im) :
    StationWaveSigned (2*L) K := by
  apply stationWaveSignedLists ha hL stationWaveAnnular_dense
  intro S _ y hy F
  choose w hw hOff hRep using fun m => stationWavePolynomialRep (sub_pos.mpr ha)
    (stationWaveFrequencies S m) (fun n => y (m,n)) (fun n => hy (m,n))
  have hF (m : ModeIndex) : Continuous (F m) := by
    unfold F stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum _ fun n _ =>
      ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
  choose f g U hf hg hU hBound hSkew hRead using fun m =>
    hMode m (w m) (hw m) (hOff m) (F m) (hF m) (hRep m)
  obtain ⟨p,q,hp,hq,hLabels,hForm⟩ := stationWaveFinite V (S.image Prod.fst) f g
    (fun m _ => hf m) (fun m _ => hg m)
  refine ⟨U,fun m _ => ⟨hU m,hBound m⟩,?_⟩
  refine (stationWaveQuadratures ha T K P hTest S y hp hq ?_).trans (hForm.trans ?_)
  · intro v r
    dsimp only [r]
    rw [stationWavePolynomialPair ha _ (hc v),Complex.re_sum,Complex.im_sum,
      (hLabels v).1,(hLabels v).2]
    exact ⟨Finset.sum_congr rfl fun m _ => (hRead m v).1,
      Finset.sum_congr rfl fun m _ => (hRead m v).2⟩
  · exact congrArg (fun t : ℝ => 2*t) (Finset.sum_congr rfl fun m _ => hSkew m)

end QG.Scalar.Measurements.Stations
