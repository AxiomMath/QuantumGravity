import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreMomentsGraphs
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalMomentConvergence

/-! Transfer all mixed moments through rapid restoration of the actual exit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral Fields
open private real_integrable_of_graph continuous_chargeMonomial chargeMonomial_double
  from QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

/-- Rapid Hilbert-norm closeness suffices for each mixed moment when its
graph on the restored column grows polynomially. The doubled-degree moments
give the graph bounds on the comparison column. -/
theorem charge_momentConvergence_of_rapid_compare {H : Hilbert} (A : Spectral H Four)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {ψ φ : ℕ → H.E} {T : ℕ → Four → Four} {ν : Measure Four}
    (hT : ∀ n, Measurable (T n))
    (hclose : rapid atTop L (fun n => ‖φ n - ψ n‖))
    (hgraph : ∀ a : Index → ℕ, ∃ K ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ∃ z, Graph (A.mult fun p => (chargeMonomial a (T n p) : ℂ)) (ψ n) z ∧
        ‖z‖ ≤ K * (L n)^q)
    (href : ChargeMomentConvergence (fun n => (A.law (φ n)).map (T n)) ν) :
    ChargeMomentConvergence (fun n => (A.law (ψ n)).map (T n)) ν := by
  intro a
  let f := chargeMonomial a
  let g := chargeMonomial (fun i => 2 * a i)
  have hf : Continuous f := continuous_chargeMonomial a
  have hg : Continuous g := continuous_chargeMonomial _
  have hm (n : ℕ) : Measurable (fun p => (f (T n p) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp hf.measurable).comp (hT n)
  have hs (n : ℕ) : (fun p => ‖(f (T n p) : ℂ)‖ ^ 2) = g ∘ T n := by
    funext p
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (chargeMonomial_double a _).symm
  let M := ∫ p, g p ∂ν
  have h2 : Tendsto (fun n => ∫ p, g p ∂(A.law (φ n)).map (T n)) atTop (𝓝 M) :=
    (href (fun i => 2 * a i)).2.2
  have hRefGraph : ∀ᶠ n in atTop, ∃ y,
      Graph (A.mult fun p => (f (T n p) : ℂ)) (φ n) y ∧ ‖y‖ ≤ Real.sqrt (M+1) := by
    filter_upwards [(href (fun i => 2 * a i)).2.1,
      h2.eventually_lt_const (lt_add_one M)] with n hi hn
    have hcomp : Integrable (g ∘ T n) (A.law (φ n)) :=
      hi.comp_aemeasurable (hT n).aemeasurable
    obtain ⟨y,hy⟩ := graphExists.mp ((A.domain _ (hm n) _).mpr (hs n ▸ hcomp))
    refine ⟨y,hy,Real.le_sqrt_of_sq_le ?_⟩
    rw [graphNorm A (hm n) hy, hs n]
    change (∫ p, g (T n p) ∂A.law (φ n)) ≤ M+1
    rw [← integral_map (hT n).aemeasurable hg.aestronglyMeasurable]
    exact hn.le
  obtain ⟨K,hK,q,hq,hKevent⟩ := hgraph a
  refine ⟨(href a).1,hKevent.mono (fun n ⟨z,hz,_⟩ => ?_),?_⟩
  · exact (integrable_map_measure hf.aestronglyMeasurable (hT n).aemeasurable).mpr
      (real_integrable_of_graph A (hf.measurable.comp (hT n)) hz)
  let I (v : ℕ → H.E) (n : ℕ) := ∫ p, f p ∂(A.law (v n)).map (T n)
  let S := Real.sqrt (M+1)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨B,hB,hRapid⟩ := hclose (q+1) (by linarith)
  have hDecay : Tendsto (fun n => (B*(K+S)) * (L n)^(-(1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop zero_lt_one).comp hL).const_mul (B*(K+S))
  have hDiff : Tendsto (fun n => ‖I ψ n - I φ n‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hDecay
    filter_upwards [hKevent,hRefGraph,hRapid,hL.eventually_ge_atTop 1]
      with n ⟨z,hz,hzB⟩ ⟨y,hy,hyB⟩ hn hLn
    have hLp := zero_lt_one.trans_le hLn
    have hRate : ‖ψ n - φ n‖ ≤ B * (L n)^(-(q+1)) := by
      rw [norm_sub_rev]
      simpa only [abs_of_nonneg (norm_nonneg (φ n - ψ n)),
        abs_of_nonneg (Real.rpow_nonneg hLp.le _)] using hn
    have hSum : ‖z‖ + ‖y‖ ≤ (K+S) * (L n)^q := by
      rw [add_mul]
      exact add_le_add hzB (hyB.trans
        (le_mul_of_one_le_right hS (Real.one_le_rpow hLn hq)))
    simp only [I, integral_map (hT n).aemeasurable hf.aestronglyMeasurable, Real.norm_eq_abs]
    calc
      _ ≤ ‖ψ n - φ n‖ * (‖z‖ + ‖y‖) :=
        real_spectral_integral_sub_bound A (hf.measurable.comp (hT n)) hz hy
      _ ≤ (B * (L n)^(-(q+1))) * ((K+S) * (L n)^q) :=
        mul_le_mul hRate hSum (by positivity) (by positivity)
      _ = (B*(K+S)) * (L n)^(-(1:ℝ)) := by
        calc
          _ = (B*(K+S)) * ((L n)^(-(q+1)) * (L n)^q) := by ring
          _ = _ := by rw [← Real.rpow_add hLp, show -(q+1)+q = -1 by ring]
  have hLim : Tendsto (I φ) atTop (𝓝 (∫ p, f p ∂ν)) := (href a).2.2
  have h0 : Tendsto (fun n => I ψ n - I φ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hDiff
  change Tendsto (I ψ) atTop (𝓝 (∫ p, f p ∂ν))
  simpa only [sub_add_cancel,zero_add] using h0.add hLim

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

open private spectral_law_unit_phase from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalMomentConvergence

/-- Preserve the limiting law's mixed moments under rapid restoration of the
physical vacuum exit, with the same nonlinear centre and an arbitrary unit phase. -/
theorem largePhysicalRestore_moments_of_vacuum (w : Field x) {d : History}
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hVac : ExitVacuumPrices w d L b)
    {r : Amp} {C : ℕ → Four}
    (hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    {φ : ℕ → x.H.E} {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ = 1)
    (hclose : rapid atTop L (fun n => ‖φ n - α n • exitRun w d (L n) (b n) x.o‖))
    {ν : Measure Four}
    (href : ChargeMomentConvergence (fun n => (x.C.charge.law (φ n)).map
      (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
      (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν := by
  let T (n : ℕ) (p : Four) : Four := (b n ^ 2)⁻¹ • (p - C n)
  have hT (n : ℕ) : Measurable (T n) := by dsimp [T]; fun_prop
  let v (n : ℕ) := exitRun w d (L n) (b n) x.o
  have hGraph (a : Index → ℕ) : ∃ K ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ∃ z, Graph (x.C.charge.mult fun p => (chargeMonomial a (T n p) : ℂ)) (α n • v n) z ∧
        ‖z‖ ≤ K * (L n)^q := by
    obtain ⟨K,hK,q,hq,hBounds⟩ :=
      largePhysicalRestore_moment_radial_of_vacuum w hsmall hs hVac hCentre (∑ i, a i)
    refine ⟨K,hK,q,hq,hBounds.mono fun n ⟨z,hz,hzN⟩ => ?_⟩
    obtain ⟨y,hy,hyN⟩ := charge_monomial_graph_of_radial x.C.charge (hT n) a hz
    refine ⟨α n • y, graphMem.mpr ((x.C.charge.mult _).graph.smul_mem _ (graphMem.mp hy)),?_⟩
    rw [norm_smul,hα,one_mul]
    exact hyN.trans hzN
  have hMoments := charge_momentConvergence_of_rapid_compare x.C.charge hsmall.1
    hT hclose hGraph href
  simpa only [(fun n => spectral_law_unit_phase x.C.charge (v n) (hα n)), v, exitLaw] using
    hMoments

theorem largePhysicalRestore_moments (w : Field x) {d : History}
    (hd : closing c d) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hShift : PhysicalShift w)
    (hOrder : ∀ m ≥ (0 : ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ m m)
    {r : Amp} {C : ℕ → Four}
    (hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    {φ : ℕ → x.H.E} {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ = 1)
    (hclose : rapid atTop L (fun n => ‖φ n - α n • exitRun w d (L n) (b n) x.o‖))
    {ν : Measure Four}
    (href : ChargeMomentConvergence (fun n => (x.C.charge.law (φ n)).map
      (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
      (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν :=
  largePhysicalRestore_moments_of_vacuum w hsmall hs (hShift.vacuum hd hsmall hOrder) hCentre hα hclose href

end QG.Scalar.Dynamics.Radiation
