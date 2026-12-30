import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell
import QG.Scalar.Scattering.Trees.Vertices.FourScalarScale
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Uniform quartic scalar kernel error on fixed conserving hard supports. -/

noncomputable section
open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₄" => PairIndex 2 2

private theorem conserving_pair_total {p q : Shell 2}
    (h : ∑ l, signedLegs p q l = 0) : total q = total p := by
  simp only [signedLegs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Finset.sum_neg_distrib] at h
  change total p + -total q = 0 at h
  exact (sub_eq_zero.mp h).symm

private theorem future_of_positive_pair_mass (p : Shell 2)
    (hm : 0 < invariantMass (total p)) : total p ∈ futureCone := by
  have h := Real.sqrt_pos.mp hm
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have he : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  exact (sq_lt_sq₀ (norm_nonneg _) he).mp (by nlinarith only [h])

private theorem future_smul {p : Four} (hp : p ∈ futureCone) {a : ℝ} (ha : 0 < a) :
    a • p ∈ futureCone := by
  change ‖a • p.2‖ < a * p.1
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_lt_mul_of_pos_left hp ha

theorem pairCos_hard_dilate {p q : Shell 2} (hP : total p ∈ futureCone)
    (hcon : total q = total p) (i j : Spins 2) {a : ℝ} (ha : 0 < a) :
    pairCos (a • p) (a • q) i j = pairCos p q i j := by
  rcases pair_has_restAngle p hP with ⟨u, hu⟩
  rcases pair_has_restAngle q (hcon ▸ hP) with ⟨v, hv⟩
  let P := total p
  have hp : p = boostedRestPair P u := hu
  have hq : q = boostedRestPair P v := hv.trans (congrArg (fun T => boostedRestPair T v) hcon)
  rw [hp, hq, ← boostedRestPair_smul ha P hP, ← boostedRestPair_smul ha P hP,
    pairCos_boostedRestPair _ (future_smul hP ha), pairCos_boostedRestPair _ hP]

theorem scalar_hard_controls (c : Constants) {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ L H δ : ℝ, 0 < L ∧ 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ p ∈ P, ∀ q ∈ Q, (∑ l, signedLegs p q l) = 0 →
        let ξ := c.G * invariantMass (total p)^2 / c.hbar
        let r := (1-pairCos p q (fun _ => sc) (fun _ => sc))/2
        total p ∈ futureCone ∧ ξ ∈ Icc L H ∧ r ∈ Ioo (0 : ℝ) 1 ∧ δ ≤ r * (1-r) := by
  obtain ⟨hP, _, e, he, hp, _, hcut⟩ := h
  have hcont : Continuous (fun p : Shell 2 => invariantMass (total p)) := by
    unfold invariantMass total nullVec minkowski
    fun_prop
  obtain ⟨B, hB⟩ := hP.bddAbove_image hcont.continuousOn
  let M := max B 1
  let L := c.G * e^2 / c.hbar
  let H := c.G * M^2 / c.hbar
  let δ := min 1 ((e/M^2)^2)
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hL : 0 < L := div_pos (mul_pos c.gravity (sq_pos_of_pos he)) c.quantum
  have hH : 0 < H := div_pos (mul_pos c.gravity (sq_pos_of_pos hM)) c.quantum
  have hδ : 0 < δ := lt_min one_pos (sq_pos_of_pos (div_pos he (sq_pos_of_pos hM)))
  refine ⟨L, H, δ, hL, hH, hδ, min_le_left _ _, ?_⟩
  intro p hp' q hq hzero ξ r
  let T := total p
  let m := invariantMass T
  have hme : e ≤ m := (hp p hp').2
  have hm := he.trans_le hme
  have hmM : m ≤ M := (hB (mem_image_of_mem _ hp')).trans (le_max_left _ _)
  have hT : T ∈ futureCone := future_of_positive_pair_mass p hm
  have hc := conserving_pair_total hzero
  rcases pair_has_restAngle p hT with ⟨u, hu⟩
  rcases pair_has_restAngle q (hc ▸ hT) with ⟨v, hv⟩
  let k := signedLegs p q
  let k₀ := signedLegs (opposite m u.val) (opposite m v.val)
  have hku : p = boostedRestPair T u := hu
  have hkv : q = boostedRestPair T v := hv.trans (congrArg (fun S => boostedRestPair S v) hc)
  have hk : k = fun l => (pairBoost T hT).L (k₀ l) := by
    change signedLegs p q = _
    rw [hku, hkv]
    exact signedLegs_boostedRestPair T hT u v
  have hmasses (A : Finset I₄) : squareMass k A = squareMass k₀ A := by
    rw [hk, squareMass_lorentz]
  have hcos : pairCos p q (fun _ => sc) (fun _ => sc) = ⟪u.val,v.val⟫_ℝ := by
    rw [hku, hkv, pairCos_boostedRestPair T hT]
    simp [lead]
  have hr : r = (1 - ⟪u.val,v.val⟫_ℝ)/2 := by simp only [r, hcos]
  have hun (z : Angle) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hcos₀ : |⟪u.val,v.val⟫_ℝ| ≤ 1 := by
    simpa only [hun, mul_one] using abs_real_inner_le_norm u.val v.val
  have hr₀ : 0 ≤ r := by rw [hr]; linarith [(abs_le.mp hcos₀).2]
  have hr₁ : r ≤ 1 := by rw [hr]; linarith [(abs_le.mp hcos₀).1]
  obtain ⟨_, hT₁, hT₂⟩ := rest_scalar_transfers m hm u v
  change squareMass k₀ {Sum.inl 0, Sum.inr 0} = _ at hT₁
  change squareMass k₀ {Sum.inl 1, Sum.inr 0} = _ at hT₂
  rw [← hr] at hT₁ hT₂
  have hrlo := hcut p hp' q hq hzero {Sum.inl 0, Sum.inr 0} (by decide)
  have h1rlo := hcut p hp' q hq hzero {Sum.inl 1, Sum.inr 0} (by decide)
  change e ≤ |squareMass k {Sum.inl 0, Sum.inr 0}| at hrlo
  change e ≤ |squareMass k {Sum.inl 1, Sum.inr 0}| at h1rlo
  rw [hmasses, hT₁, abs_of_nonneg (mul_nonneg (sq_nonneg m) hr₀)] at hrlo
  rw [hmasses, hT₂, abs_of_nonneg (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hr₁))] at h1rlo
  have hM₂ : m^2 ≤ M^2 := pow_le_pow_left₀ hm.le hmM 2
  have hℓr : e / M^2 ≤ r := (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    ((hrlo.trans (mul_le_mul_of_nonneg_right hM₂ hr₀)).trans_eq (mul_comm _ _))
  have hℓy : e / M^2 ≤ 1-r := (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    ((h1rlo.trans (mul_le_mul_of_nonneg_right hM₂ (sub_nonneg.mpr hr₁))).trans_eq (mul_comm _ _))
  have hpos := div_pos he (sq_pos_of_pos hM)
  have hξ : ξ ∈ Icc L H := by
    dsimp only [ξ,L,H]
    exact ⟨div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hme 2) c.gravity.le) c.quantum.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM₂ c.gravity.le) c.quantum.le⟩
  refine ⟨hT, hξ, ⟨hpos.trans_le hℓr, sub_pos.mp (hpos.trans_le hℓy)⟩, ?_⟩
  exact (min_le_right _ _).trans (by rw [pow_two]; exact mul_le_mul hℓr hℓy hpos.le hr₀)


theorem scalar_pairKernel_hard (A : CollisionData) (c : Constants)
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q,
      (∑ l, signedLegs p q l) = 0 → ∀ adjusted i j, allScalar i → allScalar j →
      ‖pairKernel A c adjusted (a • p) (a • q) i j -
        treeEntry c (a • p) (a • q) i j / 2‖ ≤ C * a^4 * (1 + |Real.log a|)^ (2 : ℕ) := by
  obtain ⟨L, H, δ, hL, hH, hδ, hδ₁, hcontrol⟩ := scalar_hard_controls c h
  obtain ⟨C, hC, hloop⟩ := norm_scalar_loop_uniform A hδ hδ₁ hL
  obtain ⟨e, he, hwin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (scalar_plateau_uniform A hδ)
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (div_pos he hH))] with a ha
  intro p hp q hq hz adjusted i j hi hj
  have hcon := conserving_pair_total hz
  have hi' : i = fun _ => sc := funext hi
  have hj' : j = fun _ => sc := funext hj
  subst i j
  obtain ⟨hP, hξ, hr, hf⟩ := hcontrol p hp q hq hz
  let ξ := c.G * invariantMass (total p)^2 / c.hbar
  let r := (1 - pairCos p q (fun _ => sc) (fun _ => sc))/2
  have hξ' : c.G * invariantMass (total (a • p)) ^ 2 / c.hbar = a^2*ξ := by
    rw [total_smul a ha.1.le, invariantMass_smul a ha.1.le]
    dsimp only [ξ]
    ring
  have hr' : (1-pairCos (a • p) (a • q) (fun _ => sc) (fun _ => sc))/2 = r := by
    rw [pairCos_hard_dilate hP hcon _ _ ha.1]
  have hsmall : a^2 * ξ ∈ Ioc (0 : ℝ) e := by
    refine ⟨mul_pos (sq_pos_of_pos ha.1) (hL.trans_le hξ.1), ?_⟩
    have h₁ := ha.2.trans (min_le_left _ _)
    have h₂ := (le_div_iff₀ hH).mp (ha.2.trans (min_le_right _ _))
    have h₃ : a^2 * ξ ≤ a * H := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (hL.trans_le hξ.1).le h₁).trans hξ.2) ha.1.le
    exact h₃.trans h₂
  have hPa : total (a • p) ∈ futureCone := by
    rw [total_smul a ha.1.le]
    exact future_smul hP ha.1
  have hcona : total (a • q) = total (a • p) := by
    rw [total_smul a ha.1.le, total_smul a ha.1.le, hcon]
  have htree := treeEntry_scalar_hard_shell c (a • p) (a • q) _ _ hi hj hPa hcona (hr' ▸ hr)
  have hker := pairKernel_scalar_plateau A c adjusted (a • p) (a • q) _ _ hi hj (hr' ▸ hr) (by
    rw [hξ', hr']
    exact hwin hsmall r hr hf)
  dsimp only at htree hker
  rw [htree, hker, hξ', hr', Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real,
    Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (hloop a ha.1 ξ hξ r hr hf)

end QG.Scalar.Scattering
