import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Dynamics.Einstein.MovingFrames.LowSmall

/-! Transfer of signed centre comparisons to the fitted response phase. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The fitted scalar phase is the sum of the label pairings at the marked centres. -/
def fittedResponsePhase (c : Constants) (s : TestsAtMarks) (Y : ℕ → History → ℝ → Phase)
    (n : ℕ) (r : ℝ) : ℝ :=
  (s.map fun a => ellPhase c a.2 (Y n a.1 r)).sum

private theorem ellPhase_iteratedDeriv (c : Constants) (z : Label) {f : ℝ → Phase} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) {k : ℕ} (hk : k ≤ 2) :
    iteratedDeriv k (fun q => ellPhase c z (f q)) r = ellPhase c z (iteratedDeriv k f r) := by
  change iteratedDeriv k (ellPhase c z ∘ f) r = _
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (ellPhase c z).iteratedFDeriv_comp_left hf (by exact_mod_cast hk),
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

private theorem ellPhase_scaled_history_jet (e : Canonical.Background x) (a : History × Label)
    {k : ℕ} (hk : k ≤ 2) :
    ellPhase c a.2 (iteratedDeriv k (fun r => coordinates 0 (Canonical.follow e (scaled r a.1))) 0) =
      iteratedDeriv k (fun r => ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled r a.1))) 0 := by
  obtain ⟨ε, hε, _, hFamily, _⟩ := scaled_history_smooth e a.1
  have hBall : Metric.ball (0 : ℝ) ε ∈ 𝓝 0 := Metric.ball_mem_nhds _ hε
  have hSmooth : ContDiffAt ℝ 2 (fun r => coordinates 0 (Canonical.follow e (scaled r a.1))) 0 :=
    ((hFamily.2 0).contDiffAt hBall).of_le (by simp)
  rw [← ellPhase_iteratedDeriv c a.2 hSmooth hk]
  have hEq : (fun r => ellPhase c a.2 (coordinates 0 (Canonical.follow e (scaled r a.1)))) =ᶠ[𝓝 0]
      fun r => ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled r a.1)) := by
    filter_upwards [hBall] with r hr
    exact ellPhase_coordinates c a.2 (hFamily.1 r hr 0)
  exact (hEq.iteratedDeriv k).eq_of_nhds

private theorem response_phase_jets_at (e : Canonical.Background x) (s : TestsAtMarks)
    (Y : ℕ → History → ℝ → Phase) (u : ℕ → ℝ)
    (hCentre : ∀ a ∈ s, (∀ᶠ n in atTop, ContDiffAt ℝ 2 (Y n a.1) (u n)) ∧
      ∀ k : ℕ, k ≤ 2 → Tendsto (fun n => iteratedDeriv k (Y n a.1) (u n)) atTop
        (𝓝 (iteratedDeriv k (fun r => coordinates 0 (Canonical.follow e (scaled r a.1))) 0))) :
    (∀ᶠ n in atTop, ContDiffAt ℝ 2 (fittedResponsePhase c s Y n) (u n)) ∧
      ∀ k : ℕ, k ≤ 2 → Tendsto (fun n => iteratedDeriv k (fittedResponsePhase c s Y n) (u n)) atTop
        (𝓝 (iteratedDeriv k (classicalResponsePhase e s) 0)) := by
  induction s with
  | nil =>
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const, fun k _ => ?_⟩
    change Tendsto (fun n => iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) (u n)) atTop
      (𝓝 (iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) 0))
    simpa only [iteratedDeriv_fun_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | cons a s ih =>
    obtain ⟨haSmooth, haJet⟩ := hCentre a (List.mem_cons_self ..)
    obtain ⟨hsSmooth, hsJet⟩ := ih (fun z hz => hCentre z (List.mem_cons_of_mem _ hz))
    let f (n : ℕ) (r : ℝ) := ellPhase c a.2 (Y n a.1 r)
    let F (r : ℝ) := ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled r a.1))
    have hfSmooth : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (f n) (u n) :=
      haSmooth.mono fun n hn => (ellPhase c a.2).contDiff.contDiffAt.comp (u n) hn
    refine ⟨(hfSmooth.and hsSmooth).mono (fun _ h => h.1.add h.2), fun k hk => ?_⟩
    have hK : (k : ℕ∞ω) ≤ 2 := by exact_mod_cast hk
    have hfJet : Tendsto (fun n => iteratedDeriv k (f n) (u n)) atTop
        (𝓝 (iteratedDeriv k F 0)) := by
      rw [← ellPhase_scaled_history_jet e a hk]
      apply ((ellPhase c a.2).continuous.continuousAt.tendsto.comp (haJet k hk)).congr'
      exact haSmooth.mono fun n hn => (ellPhase_iteratedDeriv c a.2 hn hk).symm
    change Tendsto (fun n => iteratedDeriv k (fun r => f n r + fittedResponsePhase c s Y n r) (u n))
      atTop (𝓝 (iteratedDeriv k (fun r => F r + classicalResponsePhase e s r) 0))
    rw [iteratedDeriv_fun_add ((scaled_history_ell_contDiffAt e a.1 a.2).of_le (by simp))
      ((classicalResponsePhase_contDiffAt e s).of_le (by simp))]
    apply (hfJet.add (hsJet k hk)).congr'
    filter_upwards [hfSmooth, hsSmooth] with n hf hs
    exact (iteratedDeriv_fun_add (hf.of_le hK) (hs.of_le hK)).symm

/-- Convergence of the first three centre jets along every moving point of the signed segment
passes to the fitted scalar phase. -/
theorem response_phase_from_centres (e : Canonical.Background x) (s : TestsAtMarks)
    {Y : ℕ → History → ℝ → Phase} {b : ℕ → ℝ}
    (hCentre : ∀ a ∈ s, ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc (0 : ℝ) 1) →
      (∀ᶠ n in atTop, ContDiffAt ℝ 2 (Y n a.1) (b n * t n)) ∧
      ∀ k : ℕ, k ≤ 2 → Tendsto (fun n => iteratedDeriv k (Y n a.1) (b n * t n)) atTop
        (𝓝 (iteratedDeriv k (fun r => coordinates 0 (Canonical.follow e (scaled r a.1))) 0))) :
    ResponsePhaseJets e s (fittedResponsePhase c s Y) b := by
  intro t ht
  obtain ⟨hSmooth, hJet⟩ := response_phase_jets_at e s Y (fun n => b n * t n)
    (fun a ha => hCentre a ha t ht)
  refine ⟨hSmooth, ?_, ?_, hJet 2 le_rfl⟩
  · simpa only [iteratedDeriv_zero, classicalResponsePhase_zero] using hJet 0 (by norm_num)
  · simpa only [iteratedDeriv_one] using hJet 1 (by norm_num)

/-- The quadratic coefficient comparison for each centre passes to the marked sum. -/
theorem response_phase_quadratic_from_centres (e : Canonical.Background x) (s : TestsAtMarks)
    {Y : ℕ → History → ℝ → Phase} {b : ℕ → ℝ}
    (hCentre : ∀ a ∈ s,
      let E := fun r => coordinates 0 (Canonical.follow e (scaled r a.1))
      Tendsto (fun n => ((b n) ^ 2)⁻¹ • (Y n a.1 (b n) - b n • deriv E 0)) atTop
        (𝓝 ((1 / 2 : ℝ) • iteratedDeriv 2 E 0))) :
    Tendsto (fun n => (fittedResponsePhase c s Y n (b n) - b n * deriv (classicalResponsePhase e s) 0) /
      (b n) ^ 2) atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) := by
  induction s with
  | nil =>
    change Tendsto (fun n => (0 - b n * deriv (fun _ : ℝ => (0 : ℝ)) 0) / (b n) ^ 2)
      atTop (𝓝 (iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) 0 / 2))
    simpa only [deriv_const, iteratedDeriv_fun_const_zero, mul_zero, sub_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | cons a s ih =>
    let E (r : ℝ) := coordinates 0 (Canonical.follow e (scaled r a.1))
    let F (r : ℝ) := ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled r a.1))
    have hFirst : ellPhase c a.2 (deriv E 0) = deriv F 0 := by
      simpa only [iteratedDeriv_one] using ellPhase_scaled_history_jet e a (k := 1) (by norm_num)
    have hSecond : ellPhase c a.2 (iteratedDeriv 2 E 0) = iteratedDeriv 2 F 0 :=
      ellPhase_scaled_history_jet e a le_rfl
    have hLocal : Tendsto (fun n => (ellPhase c a.2 (Y n a.1 (b n)) - b n * deriv F 0) /
        (b n) ^ 2) atTop (𝓝 (iteratedDeriv 2 F 0 / 2)) := by
      have hVector : Tendsto (fun n => ((b n) ^ 2)⁻¹ • (Y n a.1 (b n) - b n • deriv E 0))
          atTop (𝓝 ((1 / 2 : ℝ) • iteratedDeriv 2 E 0)) := hCentre a (List.mem_cons_self ..)
      have h := (ellPhase c a.2).continuous.continuousAt.tendsto.comp hVector
      simpa only [Function.comp_def, map_smul, map_sub, smul_eq_mul, hFirst, hSecond,
        div_eq_mul_inv, one_mul, mul_comm] using h
    have hRest := ih (fun z hz => hCentre z (List.mem_cons_of_mem _ hz))
    have hF := scaled_history_ell_contDiffAt e a.1 a.2
    have hS := classicalResponsePhase_contDiffAt e s
    change Tendsto (fun n => (ellPhase c a.2 (Y n a.1 (b n)) + fittedResponsePhase c s Y n (b n) -
      b n * deriv (fun r => F r + classicalResponsePhase e s r) 0) / (b n) ^ 2) atTop
      (𝓝 (iteratedDeriv 2 (fun r => F r + classicalResponsePhase e s r) 0 / 2))
    rw [deriv_fun_add (hF.differentiableAt (by simp)) (hS.differentiableAt (by simp)),
      iteratedDeriv_fun_add (hF.of_le (by simp)) (hS.of_le (by simp)), add_div]
    exact (hLocal.add hRest).congr fun _ => by ring

end QG.Scalar.Fields
