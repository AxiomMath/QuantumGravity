import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
import QG.Scalar.Scattering.Collision.Angular.IntegrableTree

/-! Uniform hard-interior bounds for the nonscalar quartic kernel. -/

noncomputable section
open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem pairHard_total {p q : Shell 2} (hz : ∑ l, signedLegs p q l = 0) :
    total q = total p := by
  rw [signedLegs_sum_eq, sub_eq_zero] at hz
  exact hz.symm

private theorem pairHard_angle {p q : Shell 2} (hP : total p ∈ futureCone)
    (hcon : total q = total p) (i j : Spins 2) :
    let b := pairCos p q (fun _ => sc) (fun _ => sc)
    pairCos p q i j = b ∨ pairCos p q i j = -b := by
  rcases pair_has_restAngle p hP with ⟨u, hu⟩
  rcases pair_has_restAngle q (hcon ▸ hP) with ⟨v, hv⟩
  have hv' : q = boostedRestPair (total p) v :=
    hv.trans (congrArg (fun z => boostedRestPair z v) hcon)
  dsimp only
  rw [hu, hv', pairCos_boostedRestPair _ hP, pairCos_boostedRestPair _ hP]
  have hs : lead (fun _ => sc) = 0 := by simp [lead]
  rw [hs]
  by_cases hi : lead i = 0 <;> by_cases hj : lead j = 0 <;> simp [hi, hj]

private theorem pairHard_angle_controls {p q : Shell 2} (hP : total p ∈ futureCone)
    (hcon : total q = total p) {δ : ℝ}
    (hsc : (1 - pairCos p q (fun _ => sc) (fun _ => sc)) / 2 ∈ Ioo (0 : ℝ) 1)
    (hd : δ ≤ ((1 - pairCos p q (fun _ => sc) (fun _ => sc)) / 2) *
      (1 - (1 - pairCos p q (fun _ => sc) (fun _ => sc)) / 2)) (i j : Spins 2) :
    let r := (1 - pairCos p q i j) / 2
    r ∈ Ioo (0 : ℝ) 1 ∧ δ ≤ r * (1-r) := by
  let r₀ := (1 - pairCos p q (fun _ => sc) (fun _ => sc)) / 2
  dsimp only
  rcases pairHard_angle hP hcon i j with hb | hb
  · rw [hb]
    exact ⟨hsc, hd⟩
  rw [hb, show (1 - -pairCos p q (fun _ => sc) (fun _ => sc)) / 2 = 1-r₀ by
    dsimp only [r₀]; ring]
  have h₁ : 0 < 1-r₀ := sub_pos.mpr hsc.2
  have hr₀ : 0 < r₀ := hsc.1
  have h₂ : 1-r₀ < 1 := by linarith only [hr₀]
  exact ⟨⟨h₁, h₂⟩, hd.trans_eq (by change r₀ * (1-r₀) = _; ring)⟩

/-- The nonscalar kernel reduces to its tree coefficient times the charge
ratio on the hard angular plateau. -/
theorem pairKernel_nonscalar_plateau (A : CollisionData) (c : Constants) (adjusted : Bool)
    (p q : Shell 2) (i j : Spins 2) (hn : ¬ (allScalar i ∧ allScalar j))
    (hp : let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
          let r := (1 - pairCos p q i j) / 2
          let d := r * (1-r)
          let w := ξ * Real.sqrt (1-d)
          w ≤ A.edge ∧ A.zeta (w / A.edge) = 1 ∧
            edgeQ A.χ w (d / (1-d) ^ (3/2 : ℝ)) = 1) :
    let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
    let b := pairCos p q i j
    let r := (1-b) / 2
    let d := r * (1-r)
    let y := hStar * (ξ * Real.sqrt (1-d))
    let correction := if adjusted ∧ mixedPair i ∧ mixedPair j then A.adjust ξ * A.bump b else 0
    pairKernel A c adjusted p q i j =
      treeEntry c p q i j / 2 * ((A.u y/y + correction : ℝ) : ℂ) := by
  dsimp only at hp ⊢
  obtain ⟨he, hζ, hQ⟩ := hp
  unfold pairKernel
  dsimp only
  rw [ite_eq_right hn, ite_eq_left he, hζ, hQ]
  simp

set_option maxRecDepth 4000 in
/-- The tree entries are bounded uniformly over spin labels on the fixed
compact conserving hard support. -/
theorem pairHard_tree_bound (c : Constants) {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ P, ∀ q ∈ Q, (∑ l, signedLegs p q l) = 0 →
      ∀ i j, ‖treeEntry c p q i j / 2‖ ≤ B := by
  classical
  let K := (P ×ˢ Q) ∩ mismatch ⁻¹' {0}
  have hc : IsCompact K := (h.1.prod h.2.1).inter_right
    (isClosed_singleton.preimage continuous_mismatch)
  have hk : K ⊆ treeRegular 2 2 := hard_subset_treeRegular h
  have hspin (s : Spins 2 × Spins 2) : ∃ B : ℝ, ∀ z ∈ K,
      ‖treeEntry c z.1 z.2 s.1 s.2 / 2‖ ≤ B := by
    have ht : ContinuousOn (fun z : Shell 2 × Shell 2 =>
        treeEntry c z.1 z.2 s.1 s.2 / 2) K :=
      ((treeEntry_continuousOn c s.1 s.2).mono hk).div_const 2
    obtain ⟨B, hB⟩ := hc.bddAbove_image ht.norm
    exact ⟨B, fun z hz => hB (mem_image_of_mem _ hz)⟩
  choose B hB using hspin
  let C := ∑ s : Spins 2 × Spins 2, max (B s) 0
  refine ⟨C, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro p hp q hq hz i j
  have hz' : mismatch (p,q) = 0 := by
    change total p - total q = 0
    rw [← signedLegs_sum_eq]
    exact hz
  have hk' : (p,q) ∈ K := ⟨⟨hp,hq⟩, hz'⟩
  have hmem : (i,j) ∈ (Finset.univ : Finset (Spins 2 × Spins 2)) := Finset.mem_univ _
  calc
    _ ≤ B (i,j) := hB (i,j) (p,q) hk'
    _ ≤ max (B (i,j)) 0 := le_max_left _ _
    _ ≤ C := Finset.single_le_sum (s := Finset.univ)
      (f := fun s : Spins 2 × Spins 2 => max (B s) 0)
      (fun s _ => le_max_right (B s) 0) hmem

private theorem pairHard_charge_scale (A : CollisionData) {B L H : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hH : 0 < H)
    (hcharge : ∀ᶠ y in 𝓝[>] (0 : ℝ), |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc L H,
      |A.u (a^2*t) / (a^2*t) - 1| ≤ C * a^2 * (1 + |Real.log a|) := by
  obtain ⟨e, he, hc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hcharge
  let M := max |Real.log L| |Real.log H|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨B * H * (2+M), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (div_pos he hH))] with a ha t ht
  have ht₀ := hL.trans_le ht.1
  have hscale : a^2*t ≤ a*H := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left ht₀.le (ha.2.trans (min_le_left _ _))).trans ht.2) ha.1.le
  have haH := (le_div_iff₀ hH).mp (ha.2.trans (min_le_right _ _))
  have hsmall : a^2*t ∈ Ioc (0 : ℝ) e :=
    ⟨mul_pos (sq_pos_of_pos ha.1) ht₀, hscale.trans haH⟩
  have hlogt : |Real.log t| ≤ M := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hL ht.1)),
      (Real.log_le_log ht₀ ht.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hlog : 1+|Real.log (a^2*t)| ≤ (2+M)*(1+|Real.log a|) := by
    rw [Real.log_mul (sq_pos_of_pos ha.1).ne' ht₀.ne', Real.log_pow]
    have h₀ := abs_add_le (((2 : ℕ) : ℝ) * Real.log a) (Real.log t)
    rw [abs_mul, show |((2 : ℕ) : ℝ)| = 2 by norm_num] at h₀
    nlinarith only [h₀, hlogt, mul_nonneg hM (abs_nonneg (Real.log a))]
  calc
    _ ≤ B * (a^2 * t) * (1 + |Real.log (a^2*t)|) := hc hsmall
    _ ≤ B * (a^2 * H) * ((2+M)*(1+|Real.log a|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a)) hB)
        hlog (by positivity) (by positivity)
    _ = _ := by ring

/-- The two- and four-tensor entries have the same uniform pointwise
logarithmic remainder once the charge ratio has its canonical rate. -/
theorem nonscalar_pairKernel_hard (A : CollisionData) (c : Constants)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q,
      (∑ l, signedLegs p q l) = 0 → ∀ i j, ¬ (allScalar i ∧ allScalar j) →
      ‖pairKernel A c false (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ ≤
        C * a^4 * (1 + |Real.log a|) := by
  obtain ⟨L, H, δ, hL, hH, hδ, _, hcontrol⟩ := scalar_hard_controls c h
  obtain ⟨B, hB, hcharge⟩ := hcharge
  obtain ⟨T, hT, htree⟩ := pairHard_tree_bound c h
  obtain ⟨e, he, hwin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (scalar_plateau_uniform A hδ)
  have hstar : 0 < hStar := by unfold hStar; positivity
  obtain ⟨D, hD, hlog⟩ := pairHard_charge_scale A hB
    (show 0 < hStar * L / 2 by positivity) (show 0 < hStar * H by positivity) hcharge
  refine ⟨T * D, mul_nonneg hT hD, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (div_pos he hH)), hlog] with a ha halog
  intro p hp q hq hz i j hn
  let ξ := c.G * invariantMass (total p)^2 / c.hbar
  let r := (1 - pairCos p q i j) / 2
  let d := r * (1-r)
  let t := hStar * (ξ * Real.sqrt (1-d))
  have hcon := pairHard_total hz
  obtain ⟨hP, hξ, hsc, hds⟩ := hcontrol p hp q hq hz
  obtain ⟨hr, hd⟩ := pairHard_angle_controls hP hcon hsc hds i j
  have hd₀ : 0 < d := hδ.trans_le hd
  have hd₁ : d ≤ 1/4 := by dsimp only [d]; nlinarith only [sq_nonneg (r-1/2)]
  have hξ₀ : 0 < ξ := hL.trans_le hξ.1
  have hs₀ : 1/2 ≤ Real.sqrt (1-d) := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [hd₁])).2
    nlinarith only [hd₁]
  have hs₁ : Real.sqrt (1-d) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hd₀]⟩
  have ht : t ∈ Icc (hStar*L/2) (hStar*H) := by
    constructor
    · change hStar*L/2 ≤ hStar * (ξ * Real.sqrt (1-d))
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hstar.le
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul hξ.1 hs₀ (by norm_num) hξ₀.le
    · exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right hξ₀.le hs₁).trans hξ.2) hstar.le
  have hξ' : c.G * invariantMass (total (a • p))^2 / c.hbar = a^2*ξ := by
    rw [total_smul a ha.1.le, invariantMass_smul a ha.1.le]
    dsimp only [ξ]
    ring
  have hr' : (1 - pairCos (a • p) (a • q) i j) / 2 = r := by
    rw [pairCos_hard_dilate hP hcon _ _ ha.1]
  have hy' : hStar * (c.G * invariantMass (total (a • p))^2 / c.hbar *
      Real.sqrt (1 - ((1 - pairCos (a • p) (a • q) i j) / 2) *
        (1 - (1 - pairCos (a • p) (a • q) i j) / 2))) = a^2*t := by
    rw [hξ', hr']
    dsimp only [t,d]
    ring
  have hsmall : a^2*ξ ∈ Ioc (0 : ℝ) e := by
    refine ⟨mul_pos (sq_pos_of_pos ha.1) hξ₀, ?_⟩
    have h₁ := ha.2.trans (min_le_left _ _)
    have h₂ := (le_div_iff₀ hH).mp (ha.2.trans (min_le_right _ _))
    have h₃ : a^2 * ξ ≤ a * H := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hξ₀.le h₁).trans hξ.2) ha.1.le
    exact h₃.trans h₂
  have hker := pairKernel_nonscalar_plateau A c false (a • p) (a • q) i j hn (by
    dsimp only
    rw [hξ', hr']
    exact hwin hsmall r hr hd)
  dsimp only at hker
  rw [hy'] at hker
  simp only [Bool.false_eq_true, false_and, ite_false, add_zero] at hker
  let Z := treeEntry c (a • p) (a • q) i j / 2
  rw [hker]
  change ‖Z * ((A.u (a^2*t) / (a^2*t) : ℝ) : ℂ) - Z‖ ≤ _
  have heq : Z * ((A.u (a^2*t) / (a^2*t) : ℝ) : ℂ) - Z =
      Z * ((A.u (a^2*t) / (a^2*t) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hZ : ‖Z‖ ≤ a^2*T := by
    unfold Z
    rw [treeEntry_dilate c a ha.1, norm_div, norm_smul, Real.norm_of_nonneg (sq_nonneg a),
      mul_div_assoc, ← norm_div]
    exact mul_le_mul_of_nonneg_left (htree p hp q hq hz i j) (sq_nonneg a)
  calc
    _ ≤ (a^2*T) * (D*a^2*(1 + |Real.log a|)) :=
      mul_le_mul hZ (halog t ht) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Every spin entry has the same small-dilation exponent as the scalar
one-loop remainder. -/
theorem pairKernel_hard (A : CollisionData) (c : Constants)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q,
      (∑ l, signedLegs p q l) = 0 → ∀ i j,
      ‖pairKernel A c false (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ ≤
        C * a^4 * (1 + |Real.log a|)^ (2 : ℕ) := by
  obtain ⟨B, hB, hs⟩ := scalar_pairKernel_hard A c h
  obtain ⟨D, hD, hn⟩ := nonscalar_pairKernel_hard A c hcharge h
  refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
  filter_upwards [hs, hn] with a hsa hna p hp q hq hz i j
  by_cases hall : allScalar i ∧ allScalar j
  · exact (hsa p hp q hq hz false i j hall.1 hall.2).trans
      (by gcongr; exact le_max_left _ _)
  have hlog : 1+|Real.log a| ≤ (1+|Real.log a|)^2 := by
    nlinarith only [abs_nonneg (Real.log a), sq_nonneg |Real.log a|]
  exact (hna p hp q hq hz i j hall).trans (by gcongr; exact le_max_right _ _)

end QG.Scalar.Scattering
