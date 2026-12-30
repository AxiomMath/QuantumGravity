import QG.Scalar.Fields.SplitStress.LabSplitWickDom
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

/-! Two quadratic Wick modes contracted along their common second leg. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private wick_log_bound from QG.Scalar.Fields.SplitStress.LabSplitWickDom
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def wickContractIntegrand (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ)
    (p : MomentumPair) (l : Space3) : ℂ :=
  labSplitWickMode c K h i s g e a (p.1, l) * TensorTests.screenCoordinate (t 2) l (s 2) *
    labSplitWickMode c K h j t g b (!a) (p.2, l)

/-- Contract the second leg of each mode through the physical screen with
opposite orientations and keep both first momenta. -/
def labSplitWickContract (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ) (p : MomentumPair) : ℂ :=
  ∫ l : Space3, wickContractIntegrand c K h i j s t e b a g p l

private theorem wickContractIntegrand_measurable (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ)
    (hs : Measurable fun k => K k s) (ht : Measurable fun k => K k t) (hg : Measurable g) :
    Measurable (fun q : MomentumPair × Space3 => wickContractIntegrand c K h i j s t e b a g q.1 q.2) :=
  (((labSplitWickMode_measurable c K h i s g e a hs hg).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    ((TensorTests.measurable_screenCoordinate (t 2) (s 2)).comp measurable_snd)).mul
  ((labSplitWickMode_measurable c K h j t g b (!a) ht hg).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private theorem wickContract_envelope_integrable (A : ℝ) :
    Integrable (fun l => A * shellMajorant 0 l ^ 2) volume := by
  have hs := shellMajorant_mem 0
  exact ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs).const_mul A

private theorem wickContract_majorant {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) :
    ∃ A ≥ (0 : ℝ), ∀ (h : Mat3), h.PosDef →
      (∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16) →
      ∀ (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ),
        (∀ k, ‖g k‖ ≤ labSplitFourierNormalization) → ∀ (p : MomentumPair) (l : Space3),
          let z := wickContractIntegrand c K h i j s t e b a g p l
          ‖z‖ ≤ A * shellMajorant 0 l ^ 2 ∧ (z ≠ 0 → ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) := by
  obtain ⟨B, hB, hMode⟩ := labSplitWickMode_price (c := c) hC hlog hzero
  refine ⟨2 * (6 * B)^2, by positivity, ?_⟩
  intro h hh hClose i j s t e b a g hg p l z
  by_cases hz : z = 0
  · refine ⟨?_, fun hn => (hn hz).elim⟩
    rw [hz, norm_zero]
    positivity
  obtain ⟨hz₁, hz₂⟩ :
      labSplitWickMode c K h i s g e a (p.1, l) * TensorTests.screenCoordinate (t 2) l (s 2) ≠ 0 ∧
      labSplitWickMode c K h j t g b (!a) (p.2, l) ≠ 0 := mul_ne_zero_iff.mp hz
  obtain ⟨⟨_, hk, _, _⟩, ⟨hl, hlCap, _, hl₁⟩⟩ :=
    hMode h hh hClose i s g hg e a p.1 l (mul_ne_zero_iff.mp hz₁).1
  obtain ⟨⟨_, hk', _, _⟩, ⟨_, _, _, hl₂⟩⟩ := hMode h hh hClose j t g hg b (!a) p.2 l hz₂
  refine ⟨?_, fun _ => ⟨hk, hk'⟩⟩
  have hLog := mul_le_mul_of_nonneg_left (wick_log_bound hl hlCap) hB
  have hPower : ‖l‖ ^ (-1 / 2 : ℝ) * ‖l‖ ^ (-1 / 2 : ℝ) = ‖l‖⁻¹ := by
    rw [← Real.rpow_add hl, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hInv : ‖l‖⁻¹ ≤ 2 * shellMajorant 0 l ^ 2 := by
    simp only [shellMajorant, pow_zero, div_one, ite_eq_left hlCap, one_div]
    calc
      ‖l‖⁻¹ = ‖l‖ * (‖l‖⁻¹)^2 := by field_simp [hl.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hlCap (sq_nonneg _)
  simp only [z, wickContractIntegrand, norm_mul]
  calc
    _ ≤ ‖labSplitWickMode c K h i s g e a (p.1, l)‖ *
        ‖labSplitWickMode c K h j t g b (!a) (p.2, l)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le_one (t 2) (s 2) l))
        (norm_nonneg _)
    _ ≤ (B * (6 * ‖l‖ ^ (-1 / 2 : ℝ))) * (B * (6 * ‖l‖ ^ (-1 / 2 : ℝ))) :=
      mul_le_mul (hl₁.trans hLog) (hl₂.trans hLog) (norm_nonneg _) (by positivity)
    _ = (6 * B)^2 * ‖l‖⁻¹ := by rw [← hPower]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hInv (sq_nonneg _)).trans_eq (by ring)

/-- For bounded measurable profiles the contraction is measurable, has
uniform absolute integral in the shared momentum and vanishes outside
the radius-two balls in the two open momenta. -/
theorem labSplitWickContract_bound {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (hK : ∀ s, Measurable fun k => K k s) :
    ∃ D ≥ (0 : ℝ), ∀ (h : Mat3), h.PosDef →
      (∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16) →
      ∀ (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ),
        Measurable g → (∀ k, ‖g k‖ ≤ labSplitFourierNormalization) →
        let F := labSplitWickContract c K h i j s t e b a g
        Measurable F ∧ ∀ p : MomentumPair,
          let U (l : Space3) := labSplitWickMode c K h i s g e a (p.1, l) *
            TensorTests.screenCoordinate (t 2) l (s 2) * labSplitWickMode c K h j t g b (!a) (p.2, l)
          Integrable U volume ∧ (∫ l, ‖U l‖) ≤ D ∧ ‖F p‖ ≤ D ∧
            (F p ≠ 0 → ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) := by
  obtain ⟨A, hA, hMajor⟩ := wickContract_majorant (c := c) hC hlog hzero
  let bound (l : Space3) := A * shellMajorant 0 l ^ 2
  refine ⟨∫ l, bound l, integral_nonneg (fun l => by dsimp only [bound]; positivity), ?_⟩
  intro h hh hClose i j s t e b a g hg hgBound F
  have hMeas := wickContractIntegrand_measurable c K h i j s t e b a g (hK s) (hK t) hg
  refine ⟨hMeas.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  intro p U
  have hU : Measurable U := by
    change Measurable (fun l => wickContractIntegrand c K h i j s t e b a g p l)
    have hSlice : Measurable (fun l : Space3 => (p, l)) := measurable_const.prodMk measurable_id
    have hComp := hMeas.comp hSlice
    simpa only [Function.comp_def] using hComp
  have hBound : ∀ᵐ l ∂volume, ‖U l‖ ≤ bound l :=
    ae_of_all _ fun l => (hMajor h hh hClose i j s t e b a g hgBound p l).1
  have hInt : Integrable bound volume := wickContract_envelope_integrable A
  have hUI : Integrable U volume := hInt.mono' hU.aestronglyMeasurable hBound
  have hPrice : (∫ l, ‖U l‖) ≤ ∫ l, bound l := integral_mono_ae hUI.norm hInt hBound
  refine ⟨hUI, hPrice, (norm_integral_le_integral_norm U).trans hPrice, ?_⟩
  intro hF
  by_contra hOff
  apply hF
  have hZero (l : Space3) : wickContractIntegrand c K h i j s t e b a g p l = 0 := by
    by_contra hn
    exact hOff ((hMajor h hh hClose i j s t e b a g hgBound p l).2 hn)
  simp only [F, labSplitWickContract, hZero, integral_zero]

/-- The finite probe contractions converge at each fixed open pair
to the contraction with the Fourier normalization profile. -/
theorem labSplitWickContract_tendsto {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (hK : ∀ s, Measurable fun k => K k s)
    (R : Smoothing) (h : Mat3) (hh : h.PosDef)
    (hClose : ∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (p : MomentumPair) :
    Tendsto (fun n => labSplitWickContract c K h i j s t e b a (labSplitProbeProfile R n) p) atTop
      (𝓝 (labSplitWickContract c K h i j s t e b a (fun _ => (labSplitFourierNormalization : ℂ)) p)) := by
  obtain ⟨A, _, hMajor⟩ := wickContract_majorant (c := c) hC hlog hzero
  have hM (n : ℕ) := wickContractIntegrand_measurable c K h i j s t e b a
    (labSplitProbeProfile R n) (hK s) (hK t) (labSplitProbeProfile_measurable R n)
  unfold labSplitWickContract
  refine tendsto_integral_of_dominated_convergence (fun l => A * shellMajorant 0 l ^ 2)
    (fun n => ((hM n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (wickContract_envelope_integrable A) (fun n => ae_of_all _ fun l => ?_)
    (ae_of_all _ fun l => ?_)
  · exact (hMajor h hh hClose i j s t e b a (labSplitProbeProfile R n)
      (fun k => labSplitFourierProfile_norm_le R (((n + 1 : ℝ)⁻¹) • k)) p l).1
  · exact ((labSplitWickMode_tendsto c K h i s R e a (p.1, l)).mul_const
      (TensorTests.screenCoordinate (t 2) l (s 2))).mul
      (labSplitWickMode_tendsto c K h j t R b (!a) (p.2, l))

end QG.Scalar.Fields
