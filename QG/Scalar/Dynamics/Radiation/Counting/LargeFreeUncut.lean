import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeLadder
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Scalar.Fields.Transfers.MovingAdditiveGraph
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The uncut additive charge graph. Only the differentiated label needs
the weight at frequency zero. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields QG.Scalar.Laboratory
open private returnLabelCut returnLabelCut_measurable returnLabelCut_weighted
  returnLabelCut_tendsto weightAmp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

variable {H : Hilbert} {h : ℝ} (hh : 0 < h) (S : Sectors H)

include hh

private theorem vertical_cut_limit {g : Amp} (hg : Amplitude g)
    (hg₁ : Amplitude (weightAmp (labelWeight 1) g)) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (Complex.I • g)))) {v z a : H.E}
    (hv : Graph ((S.fock h).energy.power 1) v z) (ha : Graph X.operator v a) :
    ∃ y : ℕ → H.E, Tendsto y atTop (𝓝 a) ∧ ∀ n, ∃ Y : Spectrum H,
      Stone Y (fun t => S.displacement (t • (Complex.I • (returnLabelCut n).indicator g))) ∧
      Graph Y.operator v (y n) := by
  obtain ⟨C,_,hField⟩ := free_vertical_graph_price S hh 0
  let f (n : ℕ) := (returnLabelCut n).indicator g
  let d (n : ℕ) := f n - g
  let W := weightAmp (labelWeight 1)
  have hf (n) : Amplitude (f n) := amplitude_indicator hg (returnLabelCut_measurable n)
  have hd (n) : Amplitude (d n) := amplitude_sub (hf n) hg
  have hW (n) : W (d n) = (returnLabelCut n).indicator (W g) - W g := by
    rw [show d n = (returnLabelCut n).indicator g - g from rfl]
    exact (weightAmp_sub _ _ _).trans (by rw [weightAmp_indicator])
  have hw (n) : Amplitude (W (d n)) := by
    rw [hW]
    exact amplitude_sub (amplitude_indicator hg₁ (returnLabelCut_measurable n)) hg₁
  have hLim : Tendsto (fun n => normAmp (W (d n))) atTop (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero.mp (returnLabelCut_tendsto hg₁)).congr
    intro n
    rw [← ampLp_norm (hw n), hW,
      ampLp_sub (amplitude_indicator hg₁ (returnLabelCut_measurable n)) hg₁]
  let A (n) := (oneDateLadder_exists S (hd n)).some
  have hField' (n) : ∃ y : H.E, Graph (A n).Y.operator v y ∧
      ‖y‖ ≤ C * normAmp (W (d n)) * ‖z‖ := by
    obtain ⟨y,p,hy,hp,hpN⟩ := hField (hd n) (hw n) (A n) (v := v) (z := z)
      (by simpa using hv)
    have he : y = p := (powerZero _ _ _).mp (by simpa only [Nat.cast_zero] using hp)
    exact ⟨y,hy,he.symm ▸ hpN⟩
  choose y hy hyN using hField'
  have hy₀ : Tendsto y atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) hyN ?_)
    simpa only [mul_zero,zero_mul] using (hLim.const_mul C).mul_const ‖z‖
  refine ⟨fun n => a + y n, by simpa only [add_zero] using hy₀.const_add a, fun n => ?_⟩
  let B := (oneDateLadder_exists S (hf n)).some
  have hB : Stone B.Y (fun t => S.displacement
      (t • (Complex.I • g + Complex.I • d n))) := by
    rw [show Complex.I • g + Complex.I • d n = Complex.I • f n by
      rw [← smul_add,show g + d n = f n by unfold d; abel]]
    exact B.vertical
  exact ⟨B.Y,B.vertical,ordinary_graph_add S (amplitude_smul _ hg) (amplitude_smul _ (hd n))
    hX (A n).vertical hB ha (hy n)⟩

/-- Pass through the physical additive multiplier using the ordinary
positive energy of the displacement and a first graph price for the
vertical charge insertion. No inverse weight on the displacement enters. -/
theorem uncapped_charge_displacement {w : Space3 → ℝ} (hw : Measurable w)
    {f : Amp} (hf : Amplitude f)
    (hfω : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hwf : Amplitude (weightAmp w f))
    (hwf₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))))
    {v z e l : H.E}
    (hz : Graph ((S.fock h).energy.power 1) v z)
    (he : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v e)
    (hl : Graph X.operator v l) :
    Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) (S.displacement f v)
      (S.displacement f (e + l + (pairAmp f (weightAmp w f)).re • v)) := by
  let g (n : ℕ) := (returnLabelCut n).indicator f
  have hg (n) : Amplitude (g n) := amplitude_indicator hf (returnLabelCut_measurable n)
  have hW (n) : Amplitude (weightAmp w (g n)) := by
    simp only [g,weightAmp_indicator]
    exact amplitude_indicator hwf (returnLabelCut_measurable n)
  have hW₁ (n) : Amplitude (weightAmp w (weightAmp (labelWeight 1) (g n))) := by
    simp only [g,weightAmp_indicator]
    exact amplitude_indicator hwf₁ (returnLabelCut_measurable n)
  have hComm : weightAmp (labelWeight 1) (weightAmp w f) =
      weightAmp w (weightAmp (labelWeight 1) f) := by
    funext k
    exact smul_comm _ _ _
  obtain ⟨y,hy,hyG⟩ := vertical_cut_limit hh S hwf (hComm.symm ▸ hwf₁) hX hz hl
  have hD (u) := S.displacement_tendsto hg hf (returnLabelCut_tendsto hf) u
  have hPair : Tendsto (fun n => pairAmp (g n) (weightAmp w (g n))) atTop
      (𝓝 (pairAmp f (weightAmp w f))) := by
    have hWG : Tendsto (fun n => ampLp (weightAmp w (g n))) atTop (𝓝 (ampLp (weightAmp w f))) := by
      simpa only [g,weightAmp_indicator] using returnLabelCut_tendsto hwf
    have hG : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f)) := returnLabelCut_tendsto hf
    simpa only [ampLp_inner (hg _) (hW _),ampLp_inner hf hwf] using hG.inner (𝕜 := ℂ) hWG
  have hP := (Complex.continuous_re.tendsto _).comp hPair
  have hY := unitary_tendsto_apply hD ((hy.const_add e).add (hP.smul (tendsto_const_nhds (x := v))))
  apply graphLimit (multClosed _ freqMeas) (hD v) hY
  refine Eventually.of_forall fun n => ?_
  obtain ⟨Y,hYn,hGraph⟩ := hyG n
  have hY' : Stone Y (fun t => S.displacement (t • (Complex.I • weightAmp w (g n)))) := by
    simpa only [g,weightAmp_indicator] using hYn
  exact sharpAdditiveObservable_graph_displacement hh S hw (hg n)
    (returnLabelCut_weighted hh hf hfω n) (hW n) (hW₁ n) hY' hz he hGraph

end QG.Scalar.Dynamics.Radiation
