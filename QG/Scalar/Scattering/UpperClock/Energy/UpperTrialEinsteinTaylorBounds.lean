import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns

/-! Uniform estimates for the literal factorial-normalized Taylor truncations. -/

noncomputable section
open Filter
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Scattering

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The truncation includes the coefficient at the cutoff degree. -/
def trialTaylorCutoff (f : E → F) (N : ℕ) (z : E) : F :=
  ∑ n ∈ Finset.range (N + 1), (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => z)

private theorem trialTaylorCoeff_eq {f : E → F} {p : FormalMultilinearSeries ℝ E F} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (n : ℕ) (z : E) :
    (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => z) = p n (fun _ => z) := by
  rw [← hf.factorial_smul z n, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]

/-- A single smaller analytic radius bounds every truncation. The order
of vanishing may be imposed only on the direction where the bound is used. -/
theorem trialTaylorCutoff_uniform {f : E → F} (hf : AnalyticAt ℝ f 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (z : E) (k N : ℕ), ‖z‖ ≤ r / 2 →
      (∀ n < k, iteratedFDeriv ℝ n f 0 (fun _ => z) = 0) →
      ‖trialTaylorCutoff f N z‖ ≤ 2 * C * (‖z‖ / r) ^ k := by
  obtain ⟨p, R, hR⟩ := hf
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr' : 0 < r := by exact_mod_cast hr₀
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr'
  obtain ⟨C, hC, hCoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr' (hrR.trans_le hR.r_le)
  refine ⟨r, C, hr, hC, ?_⟩
  intro z k N hz hzero
  let t := ‖z‖ / (r : ℝ)
  have ht₀ : 0 ≤ t := div_nonneg (norm_nonneg _) hr.le
  have ht : t ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith)
  have hterm (n : ℕ) : ‖p n (fun _ => z)‖ ≤ C * t ^ n := calc
    _ ≤ ‖p n‖ * ‖z‖ ^ n := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        ((p n).le_opNorm (fun _ => z))
    _ ≤ (C / (r : ℝ) ^ n) * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (hCoeff n) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by dsimp [t]; rw [div_pow]; ring
  have hsum (m : ℕ) : ‖∑ n ∈ Finset.range m, p (n + k) (fun _ => z)‖ ≤ 2 * C * t ^ k := calc
    _ ≤ ∑ n ∈ Finset.range m, ‖p (n + k) (fun _ => z)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range m, (C * t ^ k) * (1 / 2 : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ C * t ^ (n + k) := hterm _
        _ = (C * t ^ k) * t ^ n := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (show 0 ≤ C * t ^ k by positivity)
      linarith
  have hlow (n : ℕ) (hn : n < k) : p n (fun _ => z) = 0 := by
    rw [← trialTaylorCoeff_eq hR, hzero n hn, smul_zero]
  simp only [trialTaylorCutoff, trialTaylorCoeff_eq hR]
  by_cases hNk : k ≤ N + 1
  · rw [← Nat.add_sub_of_le hNk, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun n hn => hlow n (Finset.mem_range.1 hn)), zero_add]
    have he : (∑ i ∈ Finset.range (N + 1 - k), p (k + i) (fun _ => z)) =
      ∑ i ∈ Finset.range (N + 1 - k), p (i + k) (fun _ => z) := by
        exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm k i]
    rw [he]
    exact hsum (N + 1 - k)
  · rw [Finset.sum_eq_zero fun n hn => hlow n (by have := Finset.mem_range.1 hn; omega), norm_zero]
    positivity

end Taylor

section TaylorDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem trialTaylorCoeff_hasFDerivAt {f : E → F} (hf : AnalyticAt ℝ f 0)
    (n : ℕ) (z : E) :
    HasFDerivAt (fun u => ((n + 1).factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ (n + 1) f 0 (fun _ => u))
      ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (fderiv ℝ f) 0 (fun _ => z)) z := by
  let L : E →L[ℝ] (Fin (n + 1) → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  let A := iteratedFDeriv ℝ (n + 1) f 0
  have hd := (((A.hasFDerivAt (L z)).comp z L.hasFDerivAt).const_smul
    (((n + 1).factorial : ℝ)⁻¹))
  change HasFDerivAt (fun u => ((n + 1).factorial : ℝ)⁻¹ • A (fun _ => u)) _ z at hd
  convert hd using 1
  ext v
  change (n.factorial : ℝ)⁻¹ • (iteratedFDeriv ℝ n (fderiv ℝ f) 0 (fun _ => z)) v =
    ((n + 1).factorial : ℝ)⁻¹ • A.linearDeriv (fun _ => z) (fun _ => v)
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  let u : Fin (n + 1) → E := Function.update (fun _ => z) (Fin.last n) v
  have hA (i : Fin (n + 1)) : A (Function.update (fun _ => z) i v) = A u := by
    have he : (Function.update (fun _ => z) i v : Fin (n + 1) → E) ∘ Equiv.swap i (Fin.last n) = u := by
      funext l
      have heq : Equiv.swap i (Fin.last n) l = i ↔ l = Fin.last n := by
        constructor
        · intro hl
          exact (Equiv.swap i (Fin.last n)).injective (hl.trans (Equiv.swap_apply_right _ _).symm)
        · rintro rfl
          exact Equiv.swap_apply_right _ _
      simp [Function.comp_apply, Function.update_apply, heq, u]
    exact (hf.contDiffAt.iteratedFDeriv_comp_perm _ _).symm.trans (congrArg A he)
  have hu : A u = (iteratedFDeriv ℝ n (fderiv ℝ f) 0 (fun _ => z)) v := by
    change iteratedFDeriv ℝ (n + 1) f 0 u = _
    rw [iteratedFDeriv_succ_apply_right]
    dsimp only [u]
    rw [Fin.init_update_last, Function.update_self]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hA i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hu, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- The derivative of the literal inclusive cutoff drops one degree. -/
theorem trialTaylorCutoff_fderiv_succ {f : E → F} (hf : AnalyticAt ℝ f 0) (N : ℕ) (z : E) :
    fderiv ℝ (trialTaylorCutoff f (N + 1)) z = trialTaylorCutoff (fderiv ℝ f) N z := by
  have he : trialTaylorCutoff f (N + 1) = fun u =>
      (∑ n ∈ Finset.range (N + 1), ((n + 1).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (n + 1) f 0 (fun _ => u)) + f 0 := by
    funext u
    rw [trialTaylorCutoff, Finset.sum_range_succ']
    simp
  rw [he]
  have hd := HasFDerivAt.fun_sum (u := Finset.range (N + 1))
    (fun n _ => trialTaylorCoeff_hasFDerivAt hf n z)
  exact (hd.add_const (f 0)).fderiv

omit [CompleteSpace F] in
/-- The actual cutoff is a finite analytic polynomial. -/
theorem trialTaylorCutoff_analytic (f : E → F) (N : ℕ) (z : E) :
    AnalyticAt ℝ (trialTaylorCutoff f N) z := by
  unfold trialTaylorCutoff
  apply Finset.analyticAt_fun_sum
  intro n _
  let L : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  exact (((iteratedFDeriv ℝ n f 0).analyticAt (x := L z)).comp
    (f := (L : E → Fin n → E)) (L.analyticAt z)).const_smul

theorem trialTaylorCutoff_postcomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (hf : AnalyticAt ℝ f 0) (L : F →L[ℝ] G) {g : E → G}
    (hg : g =ᶠ[𝓝 0] L ∘ f) (N : ℕ) (z : E) :
    trialTaylorCutoff g N z = L (trialTaylorCutoff f N z) := by
  rw [trialTaylorCutoff, trialTaylorCutoff, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [(hg.iteratedFDeriv ℝ n).eq_of_nhds, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  exact (map_smul L _ _).symm

end TaylorDeriv

open ScalarModel

/-- The evaluated finite Wick coefficient list is the scalar Taylor cutoff
of the same remainder. -/
theorem trialEinsteinTaylorTerms_cutoff (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) (N : ℕ) (v : TrialColumnSpace) :
    ((trialEinsteinTaylorTerms c S W N).map fun p =>
      (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => v)).sum).sum =
    ((trialTaylorCutoff (trialEinsteinRemainder c S W) N v : ℝ) : ℂ) := by
  rw [trialEinsteinTaylorTerms_polarization, trialTaylorCutoff, Complex.ofReal_sum, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_eq_mul, div_eq_inv_mul]

end QG.Scalar.Scattering
