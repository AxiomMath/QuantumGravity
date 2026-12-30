import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest
import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.SoftLimits.Packets.Windows

/-! Uniform vanishing of both marked terms on dilated compact hard shells. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem markFraction_smul (a : ℝ) (ha : 0 < a) (p : Shell 2) (q : Shell 3)
    (j : Fin 3) :
    -minkowski (total (a • p)) (nullVec ((a • q) j)) / invariantMass (total (a • p)) ^ 2 =
      -minkowski (total p) (nullVec (q j)) / invariantMass (total p) ^ 2 := by
  have hnull : nullVec ((a • q) j) = a • nullVec (q j) := by
    simp only [Pi.smul_apply, nullVec, Prod.smul_mk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha.le, smul_eq_mul]
  have hbilinear (v w : Four) : minkowski (a • v) (a • w) = a ^ 2 * minkowski v w := by
    simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [total_smul a ha.le, invariantMass_smul a ha.le, hnull, hbilinear, ← mul_neg, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

/-- A single positive dilation threshold excludes every marked contribution on
conserving pairs from the independently permuted compact hard sets. -/
theorem marked_hard (A : CollisionData) (c : Constants) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p : Shell 2, ∀ q : Shell 3,
      (∃ σ : Equiv.Perm (Fin 2), p ∘ σ ∈ P) → (∃ τ : Equiv.Perm (Fin 3), q ∘ τ ∈ Q) →
      total p = total q → ∀ full i j, marked A c full (a • p) (a • q) i j = 0 := by
  classical
  obtain ⟨hP, _, δ, hδ, hmass, _, hvirtuality⟩ := h
  have hcontinuous : Continuous (fun p : Shell 2 => invariantMass (total p)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hP.bddAbove_image hcontinuous.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let B := δ / (2 * M ^ 2)
  have hB : 0 < B := div_pos hδ (mul_pos (by norm_num) (sq_pos_of_pos hM))
  have ht₀ : ∀ᶠ a in 𝓝 (0 : ℝ), a * M / c.mass < 1 / 2 :=
    (show Continuous (fun a : ℝ => a * M / c.mass) by
      fun_prop).continuousAt.eventually_lt continuousAt_const (by norm_num)
  have henv₀ : ∀ᶠ a in 𝓝 (0 : ℝ), envelope c (a * M) < B :=
    ((continuous_envelope c).comp (continuous_id.mul continuous_const)).continuousAt.eventually_lt
      continuousAt_const (by simpa [envelope] using hB)
  filter_upwards [eventually_mem_nhdsWithin, ht₀.filter_mono nhdsWithin_le_nhds,
    henv₀.filter_mono nhdsWithin_le_nhds] with a ha ht₀ henv₀
  intro p q hp hq hconserve full i j
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨τ, hτ⟩ := hq
  have ha_pos : 0 < a := ha
  have hconserve' : total (p ∘ σ) = total (q ∘ τ) := by
    simpa only [total_perm] using hconserve
  have hsigned : (∑ k, signedLegs (p ∘ σ) (q ∘ τ) k) = 0 := by
    rw [signedLegs_sum_eq, hconserve', sub_self]
  let m := invariantMass (total p)
  have hmδ : δ ≤ m := by
    have hle : δ ≤ invariantMass (total (p ∘ σ)) := (hmass (p ∘ σ) hσ).2
    simpa only [total_perm] using hle
  have hm : 0 < m := hδ.trans_le hmδ
  have hmM : m ≤ M := by
    have hle : invariantMass (total (p ∘ σ)) ≤ M₀ := hM₀ ⟨p ∘ σ, hσ, rfl⟩
    simpa only [total_perm] using hle.trans (le_max_right 1 M₀)
  let u : FiveShell := ⟨(p ∘ σ, q ∘ τ), hconserve', by simpa only [total_perm] using hm⟩
  let m' := invariantMass (total (a • p))
  have hm' : m' = a * m := by
    change invariantMass (total (a • p)) = a * m
    rw [total_smul a ha_pos.le, invariantMass_smul a ha_pos.le]
  have hm'pos : 0 < m' := hm' ▸ mul_pos ha_pos hm
  have hm'M : m' ≤ a * M := hm' ▸ mul_le_mul_of_nonneg_left hmM ha_pos.le
  have ht : m' / c.mass ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hm'pos (planck_pos c),
      (div_le_div_of_nonneg_right hm'M (planck_pos c).le).trans_lt ht₀⟩
  have ht4 : (m' / c.mass) ^ 4 < B :=
    (pow_le_pow_left₀ ht.1.le (div_le_div_of_nonneg_right hm'M (planck_pos c).le) 4).trans_lt
      ((le_max_left _ _).trans_lt henv₀)
  have hz4 : (c.vertex * m') ^ 4 < B :=
    (pow_le_pow_left₀ (mul_nonneg (vertex_pos c).le hm'pos.le)
      (mul_le_mul_of_nonneg_left hm'M (vertex_pos c).le) 4).trans_lt
      ((le_max_right _ _).trans_lt henv₀)
  let ρ (l : Fin 3) := -minkowski (total (a • p)) (nullVec ((a • q) l)) / m' ^ 2
  have hρ (l : Fin 3) : B ≤ ρ l := by
    let k := τ.symm l
    obtain ⟨b, hb⟩ := exists_ne k
    have hne : (Sum.inr k : PairIndex 2 3) ≠ Sum.inr b := fun he => hb (Sum.inr.inj he).symm
    have hinternal : outgoing k b ∈ internal (PairIndex 2 3) := by
      simp [outgoing, internal, Finset.card_pair hne, PairIndex]
    have hvirtual := hvirtuality (p ∘ σ) hσ (q ∘ τ) hτ hsigned _ hinternal
    have hv : δ / M ^ 2 ≤ virtuality u k b := by
      simp only [virtuality, mass, u, total_perm]
      exact div_le_div₀ (abs_nonneg _) hvirtual (sq_pos_of_pos hm)
        (pow_le_pow_left₀ hm.le hmM 2)
    have hrho := hv.trans (virtuality_le u k b hb.symm)
    have he : ρ l = rho u k := by
      simp only [ρ, m', markFraction_smul a ha_pos, rho, mass, u, total_perm,
        Function.comp_apply, k, Equiv.apply_symm_apply]
    rw [he]
    calc
      B = (δ / M ^ 2) / 2 := by
        dsimp only [B]
        rw [div_div, mul_comm (M ^ 2)]
      _ ≤ rho u k := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hratio (l : Fin 3) : A.ratio (m' / c.mass) (ρ l) = 0 := by
    by_contra hn
    have hmem := (A.windows.2.2.2 _ ht).1 (subset_tsupport _ hn)
    exact (not_lt_of_ge hmem.2) (ht4.trans_le (hρ l))
  have hχ (l : Fin 3) : A.χ ((c.vertex * m') ^ 4 / ρ l) = 0 :=
    A.step.2.1 _ ((div_le_iff₀ (hB.trans_le (hρ l))).mpr (by
      rw [one_mul]
      exact hz4.le.trans (hρ l)))
  dsimp only [m', ρ] at hratio hχ
  have horiginal (l : Fin 3) (u v : Axis) : originalMark A c (a • p) (a • q) l u v = 0 := by
    simp only [originalMark, hratio, mul_zero, zero_div]
  have hwindow (l : Fin 3) : markedWindow A c (a • p) (a • q) l = 0 := by
    simp only [markedWindow, hχ, mul_zero, zero_mul]
  unfold marked
  apply Finset.sum_eq_zero
  intro l _
  cases j l with
  | inr sc => rfl
  | inl uv =>
    rcases uv with ⟨u, v⟩
    simp only [horiginal, hwindow, Complex.ofReal_zero, zero_mul, zero_div, ite_self]

end QG.Scalar.Scattering
