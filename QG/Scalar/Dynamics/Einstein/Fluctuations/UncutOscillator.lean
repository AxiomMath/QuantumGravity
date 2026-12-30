import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeUncut
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-! The free-energy graph after displacement with an uncut infrared label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Fields
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_insertion)
open private returnLabelCut returnLabelCut_measurable returnLabelCut_weighted returnLabelCut_tendsto
  weightAmp_indicator smul_amp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-- On each cutoff, the inverse-power factor in the physical label weight
is bounded. The polynomial factor is the joint order-one label weight. -/
private theorem physical_cut_label_weight {f : Amp}
    (hf : Amplitude (weightAmp (jointLabelWeight 1) f)) (n : ℕ) :
    Amplitude (weightAmp (labelWeight 1) ((returnLabelCut n).indicator f)) := by
  let w : Space3 → ℝ := (returnLabelCut n).indicator (fun k => 1 + ‖k‖ ^ (-3/4 : ℝ))
  have hw : Measurable w := Measurable.indicator (by fun_prop) (returnLabelCut_measurable n)
  have hW (k : Space3) : |w k| ≤ 1 + (n : ℝ) := by
    by_cases hk : k ∈ returnLabelCut n
    · rw [show w k = 1 + ‖k‖ ^ (-3/4 : ℝ) from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl (show ‖k‖ ^ (-3/4 : ℝ) ≤ (n : ℝ) from hk)
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have he : weightAmp (labelWeight 1) ((returnLabelCut n).indicator f) =
      weightAmp w (weightAmp (jointLabelWeight 1) f) := by
    funext k i
    by_cases hk : k ∈ returnLabelCut n
    · simp only [w, weightAmp, labelWeight, jointLabelWeight, pow_one, indicator_of_mem hk,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    · simp [w, weightAmp, hk]
  rw [he]
  exact (closing_weighted_amplitude hf hw (by positivity : 0 ≤ 1 + (n : ℝ))
    (Eventually.of_forall fun k _ => hW k)).1

private theorem joint_stone_cut_limit {H : Hilbert} {h : ℝ} (hh : 0 < h) (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (jointLabelWeight 1) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • g))) {v z a : H.E}
    (hv : Graph ((S.jointEnergy h 1).power 1) v z) (ha : Graph X.operator v a) :
    ∃ y : ℕ → H.E, Tendsto y atTop (𝓝 a) ∧ ∀ n, ∃ Y : Spectrum H,
      Stone Y (fun t => S.displacement (t • (returnLabelCut n).indicator g)) ∧
      Graph Y.operator v (y n) := by
  obtain ⟨C, _, hInsertion⟩ := ordinary_linear_joint_insertion S hh 0
  let f (n : ℕ) := (returnLabelCut n).indicator g
  let d (n : ℕ) := f n - g
  let W := weightAmp (jointLabelWeight 1)
  have hf (n : ℕ) : Amplitude (f n) := amplitude_indicator hg (returnLabelCut_measurable n)
  have hd (n : ℕ) : Amplitude (d n) := amplitude_sub (hf n) hg
  have hW (n : ℕ) : W (d n) = (returnLabelCut n).indicator (W g) - W g := by
    dsimp only [W, d, f]
    rw [weightAmp_sub, weightAmp_indicator]
  have hw (n : ℕ) : Amplitude (W (d n)) := by
    rw [hW]
    exact amplitude_sub (amplitude_indicator hg₁ (returnLabelCut_measurable n)) hg₁
  have hLim : Tendsto (fun n => normAmp (W (d n))) atTop (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero.mp (returnLabelCut_tendsto hg₁)).congr
    intro n
    rw [← ampLp_norm (hw n), hW,
      ampLp_sub (amplitude_indicator hg₁ (returnLabelCut_measurable n)) hg₁]
  choose T hT using fun n => ordinaryStone_exists S (hd n)
  have hColumn (n : ℕ) : ∃ b, Graph (T n).operator v b ∧
      ‖b‖ ≤ C * normAmp (W (d n)) * ‖z‖ := by
    obtain ⟨b, hb, p, hp, hpN⟩ := hInsertion (hd n) (hw n) (hT n) (by simpa using hv)
    have hbp := (powerZero (S.jointEnergy h 1) b p).mp
      (by simpa only [Nat.cast_zero] using hp)
    exact ⟨b, hb, hbp.symm ▸ hpN⟩
  choose b hb hbN using hColumn
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) hbN ?_)
    simpa only [mul_zero, zero_mul] using (hLim.const_mul C).mul_const ‖z‖
  refine ⟨fun n => a + b n, by simpa only [add_zero] using hb₀.const_add a, fun n => ?_⟩
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S (hf n)
  have hSum : g + d n = f n := by dsimp [d]; abel
  have hYadd : Stone Y (fun t => S.displacement (t • (g + d n))) := by rwa [hSum]
  exact ⟨Y, hY, ordinary_graph_add S hg (hd n) hX (hT n) hYadd ha (hb n)⟩

/-- The exact free-energy graph under displacement extends from cutoff labels
by closedness. The differentiated label uses only the polynomial joint
weight, and the input belongs to the first joint energy graph. -/
theorem uncut_free_graph_displacement {H : Hilbert} {h : ℝ} (hh : 0 < h) (S : Sectors H)
    {f : Amp} (hf : Amplitude f)
    (hwf : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hwf₁ : Amplitude (weightAmp (jointLabelWeight 1) (Complex.I • weightAmp (fun k => h * ‖k‖) f)))
    {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => h * ‖k‖) f))))
    {v z e l : H.E} (hz : Graph ((S.jointEnergy h 1).power 1) v z)
    (he : Graph (S.fock h).energy.operator v e) (hl : Graph X.operator v l) :
    Graph (S.fock h).energy.operator (S.displacement f v)
      (S.displacement f (e + l + (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re • v)) := by
  let ω (k : Space3) := h * ‖k‖
  let u := weightAmp ω f
  let g (n : ℕ) := (returnLabelCut n).indicator f
  have hu : Amplitude u := hwf
  have hg (n : ℕ) : Amplitude (g n) := amplitude_indicator hf (returnLabelCut_measurable n)
  have hωg (n : ℕ) : weightAmp ω (g n) = (returnLabelCut n).indicator u :=
    weightAmp_indicator _ _ _
  have hW (n : ℕ) : Amplitude (weightAmp ω (g n)) := by
    rw [hωg]
    exact amplitude_indicator hwf (returnLabelCut_measurable n)
  have hu₁ : Amplitude (weightAmp (jointLabelWeight 1) u) := by
    have hComm : weightAmp (jointLabelWeight 1) (Complex.I • u) =
        Complex.I • weightAmp (jointLabelWeight 1) u := by
      funext k
      exact smul_comm (jointLabelWeight 1 k : ℂ) Complex.I (u k)
    change Amplitude (weightAmp (jointLabelWeight 1) (Complex.I • u)) at hwf₁
    rw [hComm] at hwf₁
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      amplitude_smul (-Complex.I) hwf₁
  have hW₁ (n : ℕ) : Amplitude (weightAmp ω (weightAmp (labelWeight 1) (g n))) := by
    have hComm : weightAmp ω (weightAmp (labelWeight 1) (g n)) =
        weightAmp (labelWeight 1) (weightAmp ω (g n)) := by
      funext k
      exact smul_comm _ _ _
    rw [hComm, hωg]
    exact physical_cut_label_weight hu₁ n
  obtain ⟨y, hy, hyG⟩ := joint_stone_cut_limit hh S (amplitude_smul Complex.I hwf) hwf₁ hX hz hl
  have hD (w : H.E) := S.displacement_tendsto hg hf (returnLabelCut_tendsto hf) w
  have hPair : Tendsto (fun n => pairAmp (g n) (weightAmp ω (g n))) atTop
      (𝓝 (pairAmp f u)) := by
    have hWG : Tendsto (fun n => ampLp (weightAmp ω (g n))) atTop (𝓝 (ampLp u)) := by
      simpa only [hωg] using returnLabelCut_tendsto hwf
    have hG : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f)) := returnLabelCut_tendsto hf
    simpa only [ampLp_inner (hg _) (hW _), ampLp_inner hf hu] using hG.inner (𝕜 := ℂ) hWG
  have hP := (Complex.continuous_re.tendsto _).comp hPair
  have hY := unitary_tendsto_apply hD ((hy.const_add e).add (hP.smul (tendsto_const_nhds (x := v))))
  apply graphLimit (multClosed _ freqMeas) (hD v) hY
  refine Eventually.of_forall fun n => ?_
  obtain ⟨Y, hYn, hGraph⟩ := hyG n
  have hY' : Stone Y (fun t => S.displacement (t • (Complex.I • weightAmp ω (g n)))) := by
    rwa [hωg, smul_amp_indicator]
  have hEnergy : Graph ((S.fock h).energy.power 1) v (e + v) :=
    (powerOne _ _ _).mpr he
  exact moving_free_graph_displacement hh S (hg n) (returnLabelCut_weighted hh hf hwf n)
    (hW n) (hW₁ n) hY' hEnergy he hGraph

end QG.Scalar.Dynamics.Einstein
