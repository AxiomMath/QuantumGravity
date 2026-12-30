import QG.Scalar.Scattering.Shifts.SoftShiftPointwise

/-! Uniform domination of both divided sections through angular alignment. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

variable {c : Constants} {ι : Type*} {d : Filter ι} {a : ι → ℝ}
    {U : Set (Shell 2)} {F : Set (Sector 2)} {u : ι → Sector 2}
    {P : Set (Shell 3)} {B D : ℝ}

private theorem softShiftSample_bound (ha : Tendsto a d (𝓝[>] 0)) (hF : SmoothPackets c F U)
    (hu : ∀ᶠ n in d, u n ∈ F) (t : ι → ℝ) {M : ℝ}
    (hM : ∀ v ∈ F, ∀ j p, ‖v p j‖ ≤ M) {k : ι → Shell 3} {k₀ : Shell 3}
    (hk : Tendsto k d (𝓝 k₀)) (hP : total (firstTwo k₀) ∈ futureCone) (hL : k₀ 2 ≠ 0) :
    ∀ᶠ n in d, let K := softShiftShell (a n) (firstTwo (k n)) (k n 2)
      ∀ i j, ‖softShiftSample c (a n) (t n) (u n) K i j‖ ≤ 1 + M := by
  obtain ⟨hp,hl⟩ := softShift_coords hk
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h := hardShift_soft_sample ha hp hl hP hL hF hu t i j
  filter_upwards [hu,h.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with n hn hz
  have hw := softShift_phase_le c (a n) (t n) (firstTwo (k n) i) (k n 2)
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hz ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hM _ hn _ _)

set_option maxHeartbeats 1200000 in
/-- Only the phase-free TT bound is used at angular alignment. The
compactness argument takes the signed times and the packet labels
along the filter as the momenta vary. -/
theorem hardShift_soft_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hD : 0 < D)
    (ha : Tendsto a d (𝓝[>] 0)) (hF : SmoothPackets c F U)
    (hu : ∀ᶠ n in d, u n ∈ F) (t : ι → ℝ)
    (hP : IsCompact P) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hleg : ∀ k ∈ P, δ ≤ ‖k 2‖) (hcone : ∀ k ∈ P, total (firstTwo k) ∈ futureCone)
    (henergy : ∀ k ∈ P, (total k).1 ≤ C) :
    ∃ A ≥ (0:ℝ), ∀ᶠ n in d, ∀ k ∈ P, ∀ j,
      ‖softShiftImage c B D (a n) (t n) (u n) k j‖ ≤ A ∧
      ‖softShiftProfile c (a n) (t n) (u n) k j‖ ≤ A := by
  obtain ⟨M₀,h₀⟩ := hF.2 0
  let M := max 0 M₀
  have hm : 0 ≤ M := le_max_left _ _
  have hM : ∀ v ∈ F, ∀ j p, ‖v p j‖ ≤ M := by
    intro v hv j p
    simpa only [norm_iteratedFDeriv_zero] using (h₀ _ hv j p).trans (le_max_right 0 _)
  let W := |c.vertex| / (2 * δ)
  have hw : 0 ≤ W := by unfold W; positivity
  let A := W * (8 * C * (1 + M))
  refine ⟨A,by unfold A; positivity,?_⟩
  let f (z : ι × Shell 3) := ∀ j,
    ‖softShiftImage c B D (a z.1) (t z.1) (u z.1) z.2 j‖ ≤ A ∧
    ‖softShiftProfile c (a z.1) (t z.1) (u z.1) z.2 j‖ ≤ A
  suffices h : ∀ᶠ z in d ×ˢ 𝓝ˢ P, z.2 ∈ P → f z from
    h.curry.mono fun n hn k hk => hn.self_of_nhdsSet k hk hk
  refine hP.mem_prod_nhdsSet_of_forall ?_
  intro k hk
  let l := d ×ˢ 𝓝 k
  have hfst : Tendsto Prod.fst l d := tendsto_fst
  have hsnd : Tendsto Prod.snd l (𝓝 k) := tendsto_snd
  have hL : k 2 ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le (hleg k hk)).ne'
  have heq := softShiftImage_eq c hB hsmall hD (ha.comp hfst) hsnd (hcone _ hk) hL
  have hz := softShiftSample_bound (ha.comp hfst) hF (hfst.eventually hu)
    (t ∘ Prod.fst) hM hsnd (hcone _ hk) hL
  have hpos : ∀ᶠ z in l, 0 < a z.1 := (ha.comp hfst).eventually self_mem_nhdsWithin
  have hsmall' := hfst.eventually ((ha.mono_right nhdsWithin_le_nhds).eventually_le_const
    (by norm_num : (0:ℝ) < 1))
  filter_upwards [heq,hz,hpos,hsmall',hfst.eventually hu] with z hI hZ hₐ h₁ hU hmem j
  dsimp only [Function.comp_apply] at hI hZ
  let p := firstTwo z.2
  let q := z.2 2
  let x := a z.1
  let y := (Fin.snoc p (x ^ 5 • q) : Shell 3)
  have hx : 0 < x := hₐ
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le (hleg _ hmem)).ne'
  have htot : (total p).1 + ‖q‖ ≤ C := by
    have he : (Fin.snoc p q : Shell 3) = z.2 := by funext i; fin_cases i <;> rfl
    have hb := henergy _ hmem
    rw [← he,total_shell_snoc] at hb
    exact hb
  have h₂ : (total p).1 ≤ C := (le_add_of_nonneg_right (norm_nonneg q)).trans htot
  have h₃ : energy y ≤ C := by
    rw [energy,total_shell_snoc,Prod.fst_add,nullVec,norm_smul,
      Real.norm_of_nonneg (pow_pos hx 5).le]
    exact (add_le_add le_rfl
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.le h₁))).trans htot
  have hW : ‖((-c.vertex / (2 * ‖q‖) : ℝ) : ℂ)‖ ≤ W := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2 * ‖q‖)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (hleg _ hmem) (by norm_num))
  constructor
  · rw [hI.2,norm_mul]
    refine mul_le_mul hW ((norm_sum_le _ _).trans ?_) (norm_nonneg _) hw
    calc
      _ ≤ ∑ _i : Fin 2, 2 * C * (1 + M) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hₐ]
        have ht := hardShiftSoft_le (x • y) i hI.1.1 hI.1.2.2.1 (j 2)
        have hy : energy (x • y) = x * energy y := congrArg Prod.fst (total_smul _ hx.le _)
        rw [hy,← mul_assoc,mul_comm 2 x,mul_assoc] at ht
        have hdiv : |soft (x • y) i (j 2)| / x ≤ 2 * C := by
          rw [div_le_iff₀ hx,mul_comm]
          exact ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h₃ (by norm_num)) hx.le)
        exact mul_le_mul hdiv (hZ i _) (norm_nonneg _) (by positivity)
      _ ≤ 8 * C * (1 + M) := by
        rw [Fin.sum_univ_two,← two_mul,← mul_assoc,← mul_assoc]
        gcongr
        norm_num
  · rw [softShiftProfile,norm_mul,norm_mul, mul_assoc]
    refine mul_le_mul hW ?_ (by positivity) hw
    refine mul_le_mul ?_ ((hM _ hU _ _).trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _) (by positivity)
    have hh (s) := (norm_softTrace_le c x s p hq (j 2)).trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    exact (norm_sub_le _ _).trans ((add_le_add (hh none) (hh (some (t z.1)))).trans_eq (by ring))

end QG.Scalar.Scattering
