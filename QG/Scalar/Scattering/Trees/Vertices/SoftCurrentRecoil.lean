import QG.Scalar.Scattering.Trees.Vertices.SoftCurrentBounds
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSignedTT

/-! Uniform pole extraction after recoil. Only the true signed gap is
divided out. The nominal TT contraction is valid through alignment. -/

noncomputable section
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Finset
open private softPartner_ne from QG.Scalar.Scattering.Trees.Vertices.SoftCurrentResidue

private theorem softGap_dist (p q : Four) (l : Space3) (hl : ‖l‖ = 1) :
    |(p.1 - ⟪p.2,l⟫_ℝ) - (q.1 - ⟪q.2,l⟫_ℝ)| ≤ 2 * dist p q := by
  rw [sub_sub_sub_comm, ← inner_sub_left, dist_eq_norm, two_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (norm_fst_le (p-q)) ?_
  exact (abs_real_inner_le_norm (p.2-q.2) l).trans (by rw [hl,mul_one]; exact norm_snd_le (p-q))

private theorem softGap_price {d g B D L C : ℝ} {N S : ℂ} (hd : d ≠ 0)
    (hg : |d - g| ≤ 2 * D) (hL : |d⁻¹| ≤ L)
    (hN : ‖N - g * S‖ ≤ B * D) (hS : ‖S‖ ≤ C) :
    ‖(d⁻¹ : ℝ) * N - S‖ ≤ (B + 2 * C) * (L * D) := by
  have he : (d⁻¹ : ℝ) * N - S = (d⁻¹ : ℝ) * ((N - g * S) - (d - g : ℝ) * S) := by
    push_cast
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hLp : 0 ≤ L := (abs_nonneg _).trans hL
  refine (mul_le_mul hL (norm_sub_le _ _) (norm_nonneg _) hLp).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (add_le_add hN
    (mul_le_mul hg hS (norm_nonneg _) ((abs_nonneg _).trans hg))) hLp).trans_eq (by ring)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1300000 in
/-- The conserved five-leg action, multiplied by the true soft energy.
The error costs one power of the maximal inverse angular gap times
the joint recoil in momenta and polarizations, plus the regular term. -/
theorem softCurrent_recoil (c : Constants) (e : ι ↪ κ) (b : κ)
    (he : univ.map e = univ.erase b) (hcard : Fintype.card κ = 5)
    {K : Set ((κ → Four) × (κ → Mode))} (hK : IsCompact K)
    (hreg : ∀ y ∈ K, ∀ A : Finset ι, A.card = 2 → squareMass (y.1 ∘ e) A ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ y ∈ K, ∀ z ∈ K, ∀ q : Space3, q ≠ 0 →
      (∑ a, y.1 a) = 0 → (∀ a, minkowski (y.1 a) (y.1 a) = 0) →
      (∀ a, CovariantScreen (y.1 a) (y.2 a).1) →
      (∀ A : Finset κ, A.card = 2 → squareMass y.1 A ≠ 0) → y.1 b = -nullVec q →
      (∑ a, z.1 (e a)) = 0 → (∀ a, minkowski (z.1 a) (z.1 a) = 0) →
      (∀ a, CovariantScreen (z.1 a) (z.2 a).1) → z.1 b = 0 →
      ∀ i j : Axis, z.2 b = basisMode (unitDirection q) (.inl (i,j)) →
      ∀ L ≥ (0 : ℝ), (∀ a, |((y.1 (e a)).1 - ⟪(y.1 (e a)).2,unitDirection q⟫_ℝ)⁻¹| ≤ L) →
        ‖(‖q‖ : ℂ) * tree c y.1 y.2 -
          ((c.vertex / 2 * ∑ a, Tsoft (z.1 (e a)) (unitDirection q) i j : ℝ) : ℂ) *
            tree c (z.1 ∘ e) (z.2 ∘ e)‖ ≤ C * (‖q‖ + L * dist y z) := by
  obtain ⟨B,hB,hbound⟩ := softCurrent_bounds c e b hK hreg
  let M := c.vertex * (2 * B) * B
  have hv := vertex_pos c
  have hM : 0 ≤ M := by unfold M; positivity
  have h₄ : Fintype.card ι = 4 := by
    have hc := congrArg card he
    rw [card_map,card_univ,card_erase_of_mem (mem_univ b),card_univ,hcard] at hc
    exact hc
  refine ⟨B + 2 * (B + 2 * M),by positivity,?_⟩
  intro y hy z hz q hq htot hn hs hsq hmark htot' hn' hs' hzero i j htt L hL hgap
  let l := unitDirection q
  let d (p : Four) := p.1 - ⟪p.2,l⟫_ℝ
  let N (a : ι) := softCurrentResidue c e b a y.1 y.2
  let H := tree c (z.1 ∘ e) (z.2 ∘ e)
  let S (a : ι) := ((c.vertex : ℂ) * (Tsoft (z.1 (e a)) l i j : ℝ)) * H
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hl : ‖l‖ = 1 := by
    rw [show l = ‖q‖⁻¹ • q from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hq']
  have hfree (a) : wardEuler c (z.1 ∘ e) (jetSeed (z.2 ∘ e)) {a} = 0 :=
    seedEuler_null c _ _ a (hn' (e a)) (hs' (e a)).1 (hs' (e a)).2.1 (hs' (e a)).2.2
  have hline (a : ι) :
      ‖((d (y.1 (e a)))⁻¹ : ℝ) * N a - S a‖ ≤ (B + 2*M) * (L * dist y z) := by
    obtain ⟨hTT,hprice⟩ := softSignedTT (z.1 (e a)) (hn' _) l hl i j
    have hden : d (y.1 (e a)) ≠ 0 := by
      have hne := softPartner_ne he a
      have hsq' := hsq _ (card_pair hne)
      rw [softSignedSquare _ hne (hn _) q hmark] at hsq'
      exact right_ne_zero_of_mul hsq'
    have hd : |d (y.1 (e a)) - d (z.1 (e a))| ≤ 2 * dist y z := by
      apply (softGap_dist _ _ l hl).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [dist_eq_norm,dist_eq_norm]
      exact (norm_le_pi_norm (y-z).1 (e a)).trans (norm_fst_le (y-z))
    apply softGap_price (C := M) hden hd (hgap a)
    · have heq : softCurrentResidue c e b a z.1 z.2 = d (z.1 (e a)) * S a := by
        rw [softCurrent_symbol c e b he a z.1 z.2 h₄ htot' hn' hs' (hreg z hz) hzero l i j htt,
          hTT]
        simp only [Complex.ofReal_mul,S,H,d]
        ring
      rw [← heq]
      exact (hbound y hy).2 a |>.2.2 z hz
    · obtain ⟨hk,hJ,_⟩ := (hbound z hz).2 a
      have hH : ‖H‖ ≤ B := by
        unfold H
        rw [← (softFour_current c (z.1 ∘ e) (z.2 ∘ e) a h₄ htot'
          (fun t => (hs' (e t)).1) hfree (hreg z hz)).1]
        exact hJ
      simp only [S, M, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hprice.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hv.le)
        hH (norm_nonneg _) (by positivity)
  let E (a : ι) := ((d (y.1 (e a)))⁻¹ : ℝ) * N a - S a
  have heq : (‖q‖ : ℂ) * tree c y.1 y.2 -
      ((c.vertex / 2 * ∑ a, Tsoft (z.1 (e a)) l i j : ℝ) : ℂ) * H =
      (‖q‖ : ℂ) * softCurrentContact c e b y.1 y.2 + (2 : ℂ)⁻¹ * ∑ a, E a := by
    rw [softCurrent_expansion c e b he y.1 y.2 hcard htot hn hs hsq q hmark,
      mul_add,add_sub_assoc]
    congr 1
    rw [Complex.ofReal_mul,Complex.ofReal_sum, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib,
      mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [E, N, S, d, l, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Complex.ofReal_mul]
    rw [mul_inv, mul_inv]
    have hq₀ : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hq'
    field_simp
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg q),norm_mul,norm_inv,
    Complex.norm_ofNat]
  have hsum : ‖∑ a, E a‖ ≤ 4 * ((B + 2*M) * (L * dist y z)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => hline a).trans_eq ?_)
    simp [h₄]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hbound y hy).1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans ?_
  nlinarith only [mul_nonneg hB (mul_nonneg hL (dist_nonneg (x := y) (y := z))),
    mul_nonneg (show 0 ≤ B + 2*M by positivity) (norm_nonneg q)]

end QG.Scalar.Scattering
