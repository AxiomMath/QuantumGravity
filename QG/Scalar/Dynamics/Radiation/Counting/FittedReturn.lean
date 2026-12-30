import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! The physical fitted endpoint inherits the coefficient of the original
classical return, for arbitrary signed strengths and all fixed orders. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson QG.Scalar.Fields
open private normAmp_real_smul normAmp_ae_eq amplitude_of_ae_eq
  from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private endpoint_weighted_smul endpoint_weighted_sub
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y : ℕ → Amp} {r : Amp}

/-- The endpoint comparison is made before the dilation, at the level of
the classical trajectory. It does not mention a choice of return wave. -/
def FittedReturn (e : Canonical.Background x) (d : History) (b : ℕ → ℝ) (y : ℕ → Amp) : Prop :=
  (∀ n, SmoothEnergy (y n)) ∧
  ∀ m, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    let δ := y n - Canonical.follow e (scaled (b n) d)
    Amplitude (toAmp c δ) ∧ X m δ ∧ normAmp (toAmp c δ) + xNorm m δ ≤ b n ^ 2 * ε n

private theorem endpoint_limit_of_comparison {a : ℝ → Amp} {f : Amp}
    (w : Space3 → ℝ) (hb : Tendsto b atTop (𝓝[≠] 0))
    (h : L2Limit (𝓝[≠] (0 : ℝ)) (fun t => (t ^ 2)⁻¹ • weightedAmp (a t) w) f)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hFit : ∀ᶠ n in atTop, Amplitude (weightedAmp (y n - a (b n)) w) ∧
      normAmp (weightedAmp (y n - a (b n)) w) ≤ b n ^ 2 * ε n) :
    L2Limit atTop (fun n => weightedAmp ((b n ^ 2)⁻¹ • y n) w) f := by
  let v (n : ℕ) := (b n ^ 2)⁻¹ • weightedAmp (a (b n)) w
  let u (n : ℕ) := weightedAmp ((b n ^ 2)⁻¹ • y n) w
  have hD : ∀ᶠ n in atTop, Amplitude (u n - v n) ∧ normAmp (u n - v n) ≤ ε n := by
    filter_upwards [hb.eventually self_mem_nhdsWithin,hFit] with n hn ⟨ha,hN⟩
    have hne : b n ≠ 0 := hn
    have hEq : u n - v n = (b n ^ 2)⁻¹ • weightedAmp (y n - a (b n)) w := by
      rw [endpoint_weighted_sub, smul_sub, ← endpoint_weighted_smul]
    rw [hEq, normAmp_real_smul _ ha, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    refine ⟨line_valid ha _,(mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_⟩
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hne)]
  have hV : ∀ᶠ n in atTop, Amplitude (v n) := hb.eventually h.2.1
  refine ⟨h.1,?_,?_⟩
  · filter_upwards [hD,hV] with n hD hV
    simpa only [sub_add_cancel] using amplitude_add hD.1 hV
  · have hVn : Tendsto (fun n => normAmp (v n-f)) atTop (𝓝 0) := h.2.2.comp hb
    have hN := hε.add hVn
    rw [zero_add] at hN
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hN
    filter_upwards [hD,hV] with n hD hV
    change normAmp (u n-f) ≤ _
    rw [← sub_add_sub_cancel (u n) (v n) f]
    exact (normAmp_add_bound hD.1 (amplitude_sub hV h.1)).trans (add_le_add hD.2 le_rfl)

/-- Both normalizations use the very same return wave. The energy
convergence includes all polynomial weights, even when r vanishes. -/
theorem FittedReturn.limits (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (hb : Tendsto b atTop (𝓝[≠] 0)) :
    let u (n : ℕ) := (b n ^ 2)⁻¹ • y n
    L2Limit atTop (fun n => toAmp c (u n)) r ∧
    ∀ m, Tendsto (fun n => xNorm m (u n - toEnergy c r)) atTop (𝓝 0) := by
  intro u
  constructor
  · obtain ⟨ε,hε,hFit⟩ := h.2 0
    apply endpoint_limit_of_comparison _ hb (return_amplitude_l2 hr) hε
    filter_upwards [hFit] with n hn
    exact ⟨hn.1,(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hn.2.2⟩
  · intro m
    obtain ⟨ε,hε,hFit⟩ := h.2 m
    have hM := endpoint_limit_of_comparison (y := y)
      (fun k => bracket k ^ m) hb (return_weighted_l2 hr m) hε (by
        filter_upwards [hFit] with n hn
        exact ⟨hn.2.1,(le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hn.2.2⟩)
    simpa only [xNorm,xWeight,endpoint_weighted_sub,u] using hM.2.2

theorem FittedReturn.smooth (h : FittedReturn e d b y) (n : ℕ) :
    SmoothEnergy ((b n ^ 2)⁻¹ • y n) := by
  intro m
  rw [X, xWeight, endpoint_weighted_smul]
  exact line_valid (h.1 n m) _

theorem FittedReturn.energy (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (hb : Tendsto b atTop (𝓝[≠] 0)) :
    (∀ n, Amplitude ((b n ^ 2)⁻¹ • y n)) ∧
    Tendsto (fun n => normAmp ((b n ^ 2)⁻¹ • y n - toEnergy c r)) atTop (𝓝 0) := by
  exact ⟨fun n => by simpa only [X,xWeight_zero] using h.smooth n 0,
    by simpa only [xNorm,xWeight_zero] using (h.limits hr hb).2 0⟩

theorem FittedReturn.difference (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (m n : ℕ) : X m ((b n ^ 2)⁻¹ • y n - toEnergy c r) := by
  rw [X, xWeight, endpoint_weighted_sub]
  exact amplitude_sub (h.smooth n m) (hr.2.1 m)

private theorem endpoint_bound_of_l2 {g : ℕ → Amp} {a : Amp} (h : L2Limit atTop g a) :
    ∀ᶠ n in atTop, normAmp (g n) ≤ 1 + normAmp a := by
  filter_upwards [h.2.1,h.2.2.eventually (gt_mem_nhds zero_lt_one)] with n hn hN
  exact (show normAmp (g n) = normAmp (g n - a + a) by rw [sub_add_cancel]).trans_le
    ((normAmp_add_bound (amplitude_sub hn h.1) h.1).trans (add_le_add hN.le le_rfl))

/-- The two label bounds consumed by the restored displacement graph. -/
theorem FittedReturn.displacement (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (hb : Tendsto b atTop (𝓝[≠] 0)) (m : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop,
      let g := toAmp c ((b n ^ 2)⁻¹ • y n)
      Amplitude g ∧ X m (toEnergy c g) ∧ xNorm m (toEnergy c g) ≤ M ∧ normAmp g ≤ M := by
  let u (n : ℕ) := (b n ^ 2)⁻¹ • y n
  obtain ⟨hAmp,hY⟩ := h.limits hr hb
  have hm : L2Limit atTop (fun n => xWeight m (u n)) (xWeight m (toEnergy c r)) :=
    ⟨hr.2.1 m,Eventually.of_forall fun n => h.smooth n m,
      by simpa only [xNorm,xWeight,endpoint_weighted_sub,u] using hY m⟩
  let M := max (1+xNorm m (toEnergy c r)) (1+normAmp r)
  refine ⟨M, (add_nonneg zero_le_one (Real.sqrt_nonneg _)).trans (le_max_right _ _), ?_⟩
  filter_upwards [hAmp.2.1, endpoint_bound_of_l2 hAmp, endpoint_bound_of_l2 hm] with n hn hg hW
  have hEq : xWeight m (u n) =ᵐ[volume] xWeight m (toEnergy c (toAmp c (u n))) :=
    (toEnergy_toAmp c (u n)).symm.mono fun k hk => by simp only [xWeight, weightedAmp, hk]
  exact ⟨hn,amplitude_of_ae_eq (h.smooth n m) hEq, by
    rw [xNorm,← normAmp_ae_eq hEq]
    exact hW.trans (le_max_left _ _), hg.trans (le_max_right _ _)⟩

end QG.Scalar.Dynamics.Radiation
