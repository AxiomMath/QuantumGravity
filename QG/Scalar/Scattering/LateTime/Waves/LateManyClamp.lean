import QG.Scalar.Scattering.LateTime.Waves.LateTreeMany
import QG.Scalar.Scattering.LateTime.Waves.LateManyWave
import QG.Scalar.Scattering.LateTime.Waves.LateTreeOperations
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Localize each positive phase coefficient to the same fixed
energy window, using the energy of the sum on the plateau. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {n m : ℕ} {E D L : ℝ}

/-- Total free energy is Lipschitz on the full Cartesian shell. -/
theorem late_many_energy (c : Constants) (q r : Shell m) :
    |(freeTotal c.hbar q).1 - (freeTotal c.hbar r).1| ≤ m*c.hbar*‖q-r‖ := by
  rw [Boson.freeTotal_time,Boson.freeTotal_time,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |c.hbar*‖q j‖ - c.hbar*‖r j‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, c.hbar*‖q-r‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub,abs_mul,abs_of_pos c.quantum]
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
        (norm_le_pi_norm (q-r) j)) c.quantum.le
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

private theorem late_many_clamp (c : Constants) (m : ℕ) (hE : 0 < E) :
    ∃ K ≥ (0 : ℝ), ∃ χ : Shell m → ℝ, (∀ q, χ q ∈ Icc 0 1) ∧
      (∀ q, (freeTotal c.hbar q).1 ≤ E/2 → χ q = 1) ∧
      (∀ q, χ q ≠ 0 → (freeTotal c.hbar q).1 ≤ E) ∧
      ∀ q r, |χ q-χ r| ≤ K*‖q-r‖ := by
  let F (q : Shell m) := (E-(freeTotal c.hbar q).1)/(E/2)
  let χ (q : Shell m) := min (max (F q) 0) 1
  refine ⟨m*c.hbar/(E/2),by positivity [c.quantum],χ,fun _ =>
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_,?_,?_⟩
  · intro q hq
    have hf : 1 ≤ F q := (one_le_div (half_pos hE)).mpr (by linarith)
    exact min_eq_right (hf.trans (le_max_left _ _))
  · intro q hq
    by_contra! h
    have hf : F q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by positivity)
    exact hq ((congrArg (min · 1) (max_eq_right hf)).trans (min_eq_left zero_le_one))
  intro q r
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show F q-F r = ((freeTotal c.hbar r).1-(freeTotal c.hbar q).1)/(E/2) by
    unfold F; ring,abs_div,abs_of_pos (half_pos hE),div_mul_eq_mul_div,abs_sub_comm]
  exact div_le_div_of_nonneg_right (late_many_energy c q r) (half_pos hE).le

theorem late_many_l2 (t : ℝ) {f : SignedPhasePartition m → Sector m} (hL : 0 ≤ L)
    (hf : ∀ p, LateManyProfile c E D L (f p)) :
    FastTreeL2 (signedPhaseSector c t f) := by
  intro i
  apply memLp_finsetSum
  intro p _
  have hl : LipschitzWith ⟨L,hL⟩ (fun k => f p k i) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [dist_eq_norm,dist_eq_norm]
    exact (hf p).lip q r i
  have hm : MemLp (fun k => f p k i) 2 volume :=
    hl.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Shell m) 1) fun k hk =>
        not_ne_iff.mp fun hn => hk (mem_closedBall_zero_iff.mpr ((hf p).support k i hn).1))
  exact hm.congr_norm ((signedPhaseFactor_measurable c p t).aestronglyMeasurable.mul
    hm.aestronglyMeasurable) (Eventually.of_forall fun k => by
      rw [norm_mul,signedPhaseFactor_norm,one_mul])

set_option maxHeartbeats 750000 in
theorem late_many_input (c : Constants) (m : ℕ) (hE : 0 < E) :
    ∃ K ≥ (0 : ℝ), ∀ {n : ℕ} {a b δ η D : ℝ} {u : ℝ → Sector m},
    LateTreeFlight n a b δ η u D → 2 ≤ n → n < m → 0 < a → 0 ≤ η →
    ∀ t, 1 ≤ |t| * η^6 →
      (∀ᵐ k ∂volume, E/2 < (freeTotal c.hbar k).1 → u t k = 0) →
      ∃ f : SignedPhasePartition m → Sector m,
        (∀ p, LateManyProfile c E D (K*D) (f p)) ∧
        (∀ p, ¬ FieldMany p → f p = 0) ∧ (∀ p k i, f p k i ≠ 0 → ∀ j, δ ≤ ‖k j‖) ∧
        ∃ e : Sector m, LateTreeBox e δ (D*η) ∧ FastTreeL2 e ∧
          u t =ᵐ[volume] signedPhaseSector c t f + e := by
  obtain ⟨K,hK,χ,hχ,h₁,h₂,h₃⟩ := late_many_clamp c m hE
  refine ⟨1+K,by positivity,?_⟩
  intro n a b δ η D u h hn hm ha hη t ht hcap
  have hD := h.nonneg
  obtain ⟨g,hg,hg₀,hv⟩ := h.many c hn hm ha hη
  obtain ⟨v,hb,hv'⟩ := hv t ht
  let f (p : SignedPhasePartition m) : Sector m := fun k i => χ k • g p k i
  have hf (p) : LateManyProfile c E D ((1+K)*D) (f p) := by
    refine ⟨?_,?_,?_⟩
    · intro k i
      dsimp only [f]
      rw [norm_smul,Real.norm_of_nonneg (hχ k).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ k).2).trans ((hg p).size k i)
    · intro k i hi
      have hne : g p k i ≠ 0 := fun hz => hi (by simp [f,hz])
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ((hg p).support k i hne j).2,
        h₂ k (fun hz => hi (by simp [f,hz]))⟩
    intro q r i
    have heq : f p q i - f p r i =
        χ q • (g p q i-g p r i) + (χ q-χ r) • g p r i := by
      simp only [f,smul_sub,sub_smul]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hχ q).1,Real.norm_eq_abs]
    exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hχ q).2).trans
      ((hg p).lip q r i)) (mul_le_mul (h₃ q r) ((hg p).size r i) (norm_nonneg _)
      (by positivity))).trans_eq (by ring)
  let w := signedPhaseSector c t f
  have hw := late_many_l2 t (by positivity : 0 ≤ (1+K)*D) hf
  let e : Sector m := fun k i => χ k • v k i
  have he : u t =ᵐ[volume] w + e := by
    filter_upwards [hv',hcap] with k hk hs
    have hχu : u t k = χ k • (u t k) := by
      rcases le_or_gt (freeTotal c.hbar k).1 (E/2) with hle | hgt
      · rw [h₁ _ hle,one_smul]
      rw [hs hgt,smul_zero]
    refine hχu.trans ?_
    rw [hk,Pi.add_apply,Pi.add_apply,smul_add]
    funext i
    simp only [w,e,f,signedPhaseSector,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _)
  refine ⟨f,hf,fun p hp => by funext q i; simp [f,hg₀ p hp],fun p k i hi j =>
    ((hg p).support k i (fun hz => hi (by simp [f,hz])) j).1,e,⟨?_,?_⟩,?_,he⟩
  · intro k i
    dsimp only [e]
    rw [norm_smul,Real.norm_of_nonneg (hχ k).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ k).2).trans (hb.size k i)
  · intro k i hi
    exact hb.support k i (fun hz => hi (by simp [e,hz]))
  intro i
  refine ((h.l2 t i).sub (hw i)).ae_eq ?_
  filter_upwards [he] with k hk
  simp only [Pi.sub_apply,hk,Pi.add_apply,add_sub_cancel_left,w]

end QG.Scalar.Scattering
