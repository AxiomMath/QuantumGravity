import QG.Scalar.BlackHoles.Barriers.RadialWaves.LateMask
import QG.Canonical.BlackHoles.Relative
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates
import QG.Scalar.BlackHoles.Barriers.Apertures.LowCell
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Dominated convergence for the full angular and frequency integrals under the
late amplitude masks. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Topology

namespace QG.Scalar.Barriers

/-- The late mask multiplies the amplitude, so the occupation has its square. -/
def maskedOccupation (F : Barrier) (m : ModeIndex → ℝ → ℝ) (i : ModeIndex) (z : ℝ) : ℝ :=
  m i z ^ 2 * occupation F i z

def maskedPower (F : Barrier) (m : ModeIndex → ℝ → ℝ) : ℝ :=
  (integrated fun i z => z * maskedOccupation F m i z).toReal

def maskedEntropy (F : Barrier) (m : ModeIndex → ℝ → ℝ) : ℝ :=
  (integrated fun i z => boson (maskedOccupation F m i z)).toReal

private theorem tendsto_integrated_of_eventually_eq {T : Type*} {l : Filter T}
    [l.IsCountablyGenerated] {g : ModeIndex → ℝ → ℝ} {f : T → ModeIndex → ℝ → ℝ}
    (hfin : integrated g < ⊤)
    (hcont : ∀ n i, ContinuousOn (f n i) (Ioi 0))
    (hle : ∀ n i z, 0 < z → f n i z ≤ g i z)
    (heq : ∀ i z, 0 < z → ∀ᶠ n in l, f n i z = g i z) :
    Tendsto (fun n => (integrated (f n)).toReal) l (𝓝 (integrated g).toReal) := by
  let q (i : ModeIndex) := ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (g i z / (2 * Real.pi))
  let p (n : T) (i : ModeIndex) :=
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (f n i z / (2 * Real.pi))
  have hpoint (n : T) (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
      ENNReal.ofReal (f n i z / (2 * Real.pi)) ≤ ENNReal.ofReal (g i z / (2 * Real.pi)) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hle n i z hz) (by positivity))
  have hpq (n : T) (i : ModeIndex) : p n i ≤ q i :=
    setLIntegral_mono' measurableSet_Ioi (fun _ hz => hpoint n i hz)
  have hq (i : ModeIndex) : q i ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum i)
  have hp (n : T) (i : ModeIndex) : p n i ≠ ⊤ := ne_top_of_le_ne_top (hq i) (hpq n i)
  have hlim (i : ModeIndex) : Tendsto (fun n => (p n i).toReal) l (𝓝 (q i).toReal) := by
    apply (ENNReal.continuousAt_toReal (hq i)).tendsto.comp
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun z => ENNReal.ofReal (g i z / (2 * Real.pi))) ?_ ?_ (hq i) ?_
    · exact Eventually.of_forall fun n =>
        (((hcont n i).div_const _).aemeasurable measurableSet_Ioi).ennreal_ofReal
    · exact Eventually.of_forall fun n =>
        (ae_restrict_mem measurableSet_Ioi).mono fun _ hz => hpoint n i hz
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      apply tendsto_const_nhds.congr'
      exact (heq i z hz).mono fun _ h => congrArg (fun x => ENNReal.ofReal (x / (2 * Real.pi))) h.symm
  have hsum : Summable (fun i => (q i).toReal) :=
    (ENNReal.hasSum_toReal (f := q) hfin.ne).summable
  have hT := tendsto_tsum_of_dominated_convergence hsum hlim
    (Eventually.of_forall fun n i => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hq i) (hpq n i))
  rw [← ENNReal.tsum_toReal_eq hq] at hT
  refine hT.congr (fun n => ?_)
  exact (ENNReal.tsum_toReal_eq (hp n)).symm

/-- Smoothness, the range [0,1] and eventual exact transmission at each
positive frequency suffice for convergence of the two full normalized rates. -/
theorem tendsto_masked_rates {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (F : Barrier) (m : T → ModeIndex → ℝ → ℝ)
    (hcont : ∀ n i, ContinuousOn (m n i) (Ioi 0))
    (hunit : ∀ n i z, m n i z ∈ Icc 0 1)
    (hpass : ∀ i z, 0 < z → ∀ᶠ n in l, m n i z = 1) :
    Tendsto (fun n => maskedPower F (m n)) l (𝓝 (alpha F)) ∧
    Tendsto (fun n => maskedEntropy F (m n)) l (𝓝 (sigmaRate F)) := by
  have hNcont (n : T) (i : ModeIndex) : ContinuousOn (maskedOccupation F (m n) i) (Ioi 0) :=
    ((hcont n i).pow 2).mul (occupation_continuousOn F i)
  have hNle (n : T) (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
      maskedOccupation F (m n) i z ≤ occupation F i z := by
    obtain ⟨h0, h1⟩ := hunit n i z
    have hs : m n i z ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ h0 zero_le_one).mpr h1
    exact mul_le_of_le_one_left (occupation_pos F i hz).le hs
  have hNeq (i : ModeIndex) (z : ℝ) (hz : 0 < z) :
      ∀ᶠ n in l, maskedOccupation F (m n) i z = occupation F i z :=
    (hpass i z hz).mono fun _ h => by simp [maskedOccupation, h]
  have hbcont : Continuous boson := by
    unfold boson
    exact (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1 + x) by fun_prop)).sub
      Real.continuous_mul_log
  constructor
  · exact tendsto_integrated_of_eventually_eq (rates F).1.2
      (fun n i => continuousOn_id.mul (hNcont n i))
      (fun n i z hz => mul_le_mul_of_nonneg_left (hNle n i hz) hz.le)
      (fun i z hz => (hNeq i z hz).mono fun _ h => by rw [h])
  · refine tendsto_integrated_of_eventually_eq (rates F).2.2
      (fun n i => hbcont.comp_continuousOn (hNcont n i)) ?_
      (fun i z hz => (hNeq i z hz).mono fun _ h => by rw [h])
    intro n i z hz
    have hnonneg : 0 ≤ maskedOccupation F (m n) i z :=
      mul_nonneg (sq_nonneg _) (occupation_pos F i hz).le
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · rw [← hzero, show boson 0 = 0 by simp [boson]]
      exact (boson_pos (occupation_pos F i hz)).le
    · exact boson_monotone_pos hpos (occupation_pos F i hz) (hNle n i hz)

/-- The two rate limits hold along every supplied cofinal stage map. -/
theorem tendsto_lateMask_rates {T : Type*} {l : Filter T} (F : Barrier) {stage : T → ℕ}
    (hstage : Tendsto stage l atTop) :
    Tendsto (fun n => maskedPower F (lateMask (stage n))) l (𝓝 (alpha F)) ∧
    Tendsto (fun n => maskedEntropy F (lateMask (stage n))) l (𝓝 (sigmaRate F)) := by
  have hcont (n : ℕ) (i : ModeIndex) : ContinuousOn (lateMask n i) (Ioi 0) := by
    have hc := ((lateMask_positiveBand n i).1 0).continuous
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.comp hc).continuousOn
  have hpass (i : ModeIndex) (z : ℝ) (hz : 0 < z) : ∀ᶠ n : ℕ in atTop, lateMask n i z = 1 :=
    (lateMask_eventually_one i (a := z) (b := z) hz).mono fun _ h => h.2 z ⟨le_rfl, le_rfl⟩
  obtain ⟨hp, he⟩ := tendsto_masked_rates F lateMask hcont lateMask_bounds hpass
  exact ⟨hp.comp hstage, he.comp hstage⟩

/-- Canonical exhaustion suffices for both rates, using the masks of the
same profile that supplies material and relative response. -/
theorem tendsto_late_profile_rates {F : Barrier} {E : Exhaustion F}
    {p : ℝ → QG.Canonical.BH.Late.Profile F} (hp : QG.Canonical.BH.Late.exhausts E p) :
    Tendsto (fun R => maskedPower F (p R).mask) atTop (𝓝 (alpha F)) ∧
    Tendsto (fun R => maskedEntropy F (p R).mask) atTop (𝓝 (sigmaRate F)) := by
  refine tendsto_masked_rates F (fun R => (p R).mask) (fun R i => ?_)
    (fun R i z => ((p R).smooth i).2.2 z) (fun i _ hz => hp.passes i hz)
  have hc := (((p R).smooth i).1.1 0).continuous
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.comp hc).continuousOn

end QG.Scalar.Barriers
