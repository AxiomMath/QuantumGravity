import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingOrderedCollar
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPartialTails
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingSeedNormalization
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardBand

/-! The rapid collar estimate for the literal centered scalar carrier. -/

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open Set Filter MeasureTheory Metric
open scoped BigOperators ENNReal Topology InnerProductSpace ContDiff

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical QG.Scalar.Binding
open private orderedProfile profile_compact unitBump unitBump_smooth from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
open private orderedLeg factors radial_scaled radial_of_ordered from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingOrderedCollar
open private cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine

private theorem continuous_energy (c : Constants) : Continuous (Body.energy (n := 8) c) := by
  unfold Body.energy frequency
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l).norm

private theorem continuous_cis : Continuous cis :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem ordered_integrable (c : Constants) (b : Radius) {m δ s : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (i : Fin 8) (π : Equiv.Perm (Fin 8)) (x : Space3) (q : Shell 7) :
    Integrable (orderedLeg c b m δ s i π x q) := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hmap : Continuous (fun k : Space3 => (k,q)) := continuous_id.prodMk continuous_const
  have hp : Continuous ((splice i) ∘ (fun k : Space3 => (k,q))) :=
    (splice_continuous i).comp hmap
  have hleg : Continuous (legBump c m δ) := by
    unfold legBump
    apply unitBump_smooth.continuous.comp
    unfold frequency
    fun_prop
  have hpair : Continuous (fun kl : Space3 × Space3 => pairMomentumBump c δ kl.1 kl.2) := by
    unfold pairMomentumBump
    exact unitBump_smooth.continuous.comp (by fun_prop)
  have hi (l : Fin 8) : Continuous (fun k : Space3 => s⁻¹ • splice i (k,q) l) :=
    ((continuous_apply l).comp hp).const_smul (s⁻¹ : ℝ)
  have hfactor : Continuous (fun kl : Space3 × Space3 => factors c m δ kl.1 kl.2) := by
    unfold factors
    exact ((hleg.comp continuous_fst).mul (hleg.comp continuous_snd)).mul hpair
  have hprof : Continuous (fun k : Space3 => orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π)) := by
    unfold orderedProfile
    apply continuous_finsetProd
    intro a _
    let j : Fin 8 := π (Fin.castAdd 4 a)
    let l : Fin 8 := π (Fin.natAdd 4 a)
    let xy (k : Space3) := (s⁻¹ • splice i (k,q) j, s⁻¹ • splice i (k,q) l)
    have hxy : Continuous xy := (hi j).prodMk (hi l)
    change Continuous ((fun kl : Space3 × Space3 => factors c m δ kl.1 kl.2) ∘ xy)
    exact hfactor.comp hxy
  have hlinear : Continuous (fun k : Space3 => c.length * ⟪k,x⟫_ℝ) :=
    continuous_const.mul ((continuous_id : Continuous (id : Space3 → Space3)).inner continuous_const)
  have hquad : Continuous (fun k : Space3 => b.b * Body.energy c (splice i (k,q)) ^ 2 / 2) :=
    (continuous_const.mul (((continuous_energy c).comp hp).pow 2)).div_const 2
  have hphase : Continuous (fun k : Space3 =>
      cis (c.length * ⟪k,x⟫_ℝ + b.b * Body.energy c (splice i (k,q)) ^ 2 / 2)) := by
    exact continuous_cis.comp (hlinear.add hquad)
  have hcont : Continuous (orderedLeg c b m δ s i π x q) :=
    hphase.mul (Complex.continuous_ofReal.comp hprof)
  apply hcont.integrable_of_hasCompactSupport
  let R := s * (m / 8 + δ) / c.length
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) R) fun k hk => ?_
  have hz : orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π) = 0 := by
    by_contra hn
    apply hk
    have h := radial_scaled hs (by
      simpa only [Pi.smul_apply, splice_same] using (radial_of_ordered hδ hn i).le)
    rw [mem_closedBall, dist_zero_right]
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm ‖k‖ c.length, ← frequency]
    linarith only [(abs_le.mp h).2]
  simp [orderedLeg, hz]

private theorem partial_eq_sum (c : Constants) (b : Radius) {m δ s α : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (i : Fin 8) (x : Space3) (q : Shell 7) :
    partialWave c i (ReferenceShell.coefficient c b (fun k => α * profile c m δ (s⁻¹ • k))) x q =
      (α : ℂ) * ∑ π : Equiv.Perm (Fin 8), ∫ k, orderedLeg c b m δ s i π x q k := by
  rw [partialWave, ← integral_finsetSum _ (fun π _ => ordered_integrable c b hδ hs i π x q),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  simp only [ReferenceShell.coefficient, profile, orderedLeg, cis_add, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

private theorem scale_small {τ : ℝ} (hτ : τ < 1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ m : ℝ in atTop, m ^ (-1+τ) / m ≤ ζ := by
  have ht := tendsto_rpow_neg_atTop (show 0 < 1-τ by linarith)
  have hh := ht.eventually (gt_mem_nhds hζ)
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with m hm h1
  have hm' : m ^ (-1+τ) < ζ := by
    rwa [show -1 + τ = -(1 - τ) by ring]
  exact (div_le_self (Real.rpow_nonneg (by positivity) _) h1).trans hm'.le

private theorem width_lower {m s τ : ℝ} (hm : 1 ≤ m) (hs : 1/2 ≤ s) (hτ : 0 < τ) :
    m⁻¹ / 2 ≤ s * m ^ (-1+τ) := by
  have hh : m⁻¹ ≤ m ^ (-1+τ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  have hp : 0 ≤ m ^ (-1+τ) := Real.rpow_nonneg (by positivity) _
  linarith only [mul_le_mul_of_nonneg_right hs hp, hh]

private theorem renormalize_bound {m s τ : ℝ} (hm : 1 ≤ m) (hs : 1/2 ≤ s) (hτ : 0 < τ)
    (n : ℕ) (x : Space3) :
    1 / ((s * m ^ (-1+τ)) ^ 9 * (s * m ^ (-1+τ) * (m+‖x‖)) ^ n) ≤
      2 ^ (9+n) * m ^ (9 - τ * n) * (1+‖m⁻¹ • x‖) ^ (-(n : ℝ)) := by
  have hm₀ : 0 < m := by positivity
  let w := s * m ^ (-1+τ)
  let W := 1 + ‖m⁻¹ • x‖
  have hW : 0 < W := by dsimp [W]; positivity
  have hw : 0 < w := mul_pos (by linarith) (Real.rpow_pos_of_pos hm₀ _)
  have hX : m + ‖x‖ = m * W := by
    simp only [W, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le)]
    field_simp
  have hL : (m ^ τ / 2) * W ≤ w * (m + ‖x‖) := by
    rw [hX, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hW.le
    have he : m ^ (-1+τ) * m = m ^ τ := by
      calc
        _ = m ^ (-1+τ) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hm₀]
          congr 1
          ring
    dsimp only [w]
    rw [mul_assoc, he, ← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hm₀.le _)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ m⁻¹ / 2) (width_lower hm hs hτ) 9
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (m ^ τ / 2) * W) hL n
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (pow_nonneg hw.le _)
  refine (one_div_le_one_div_of_le (by positivity : 0 < (m⁻¹ / 2) ^ 9 *
    ((m ^ τ / 2) * W) ^ n) h₃).trans_eq ?_
  change 1 / ((m⁻¹ / 2)^9 * ((m ^ τ / 2) * W)^n) =
    2^(9+n) * m^(9-τ*n) * W^(-(n : ℝ))
  rw [pow_add, mul_pow, div_pow, div_pow, inv_pow, ← Real.rpow_mul_natCast hm₀.le,
    Real.rpow_sub hm₀, Real.rpow_neg hW.le, Real.rpow_natCast, Real.rpow_ofNat]
  field_simp

/-- The collar property holds uniformly for every eventual choice of
the centered, unit-normalized packet. Width is exactly `m ^ (-1 + τ)`. -/
theorem localized_centered (c : Constants) (b : Radius) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    {s α : ℝ → ℝ}
    (hdata : ∀ᶠ m in atTop, 0 < s m ∧ s m ≤ 2 ∧ 0 ≤ α m ∧
      |s m - 1| ≤ 16 * m ^ (-1+τ) / m ∧
      (∫ k : Shell 8, (α m * profile c m (m ^ (-1+τ)) ((s m)⁻¹ • k)) ^ 2) = 1) :
    ReferenceShell.Localized c b (fun m k => α m * profile c m (m ^ (-1+τ)) ((s m)⁻¹ • k)) := by
  let g := fun m k => α m * profile c m (m ^ (-1+τ)) ((s m)⁻¹ • k)
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨A, hA, hnormal⟩ := centered_normalization_polynomial c
  have hgeom : ∀ᶠ m in atTop, 1 ≤ m ∧ 0 < m ^ (-1+τ) ∧ m ^ (-1+τ) < m/8 ∧
      s m ∈ Icc (1/2 : ℝ) 2 ∧ 0 ≤ α m ∧ |s m - 1| ≤ 16 * m ^ (-1+τ) / m ∧
      (∫ k : Shell 8, (g m k) ^ 2) = 1 := by
    filter_upwards [hdata, eventually_ge_atTop (1 : ℝ), scale_small hτ₁ (by norm_num : (0 : ℝ) < 1/32)]
      with m hm h1 hsmall
    have h₀ : 0 < m := by positivity
    have hδ := Real.rpow_pos_of_pos h₀ (-1+τ)
    have hδ' : m ^ (-1+τ) < m/8 := by linarith [(div_le_iff₀ h₀).mp hsmall]
    have hclose := hm.2.2.2.1
    have hs : 1/2 ≤ s m := by
      rw [mul_div_assoc] at hclose
      linarith only [(abs_le.mp hclose).1, (abs_le.mp hclose).2, hsmall]
    exact ⟨h1, hδ, hδ', ⟨hs,hm.2.1⟩, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  have hspos {t : ℝ} (h : t ∈ Icc (1/2 : ℝ) 2) : 0 < t := (by norm_num : (0 : ℝ) < 1/2).trans_le h.1
  change ReferenceShell.Localized c b g
  apply localized_of_partial_wave_bounds (K := 9) (B := c.length⁻¹) hτ
  · filter_upwards [hgeom] with m ⟨_,hδ,hd,hs,_,_,hn⟩
    exact (position_integral_profile c b hδ hd (hspos hs)).trans hn
  · filter_upwards [hgeom] with m ⟨_,hδ,hd,hs,_,_,_⟩
    have hg : Continuous (g m) := (contDiff_const.mul ((profile_smooth c hδ hd).comp
      (contDiff_id.const_smul ((s m)⁻¹ : ℝ)))).continuous
    have hgc : HasCompactSupport (g m) := ((profile_compact c hδ).comp_smul (inv_ne_zero (hspos hs).ne')).mul_left
    have hphase : Continuous (fun k : Shell 8 => cis (b.b * Body.energy c k ^ 2 / 2)) :=
      continuous_cis.comp ((continuous_const.mul ((continuous_energy c).pow 2)).div_const 2)
    exact ⟨hphase.mul (Complex.continuous_ofReal.comp hg), (hgc.comp_left Complex.ofReal_zero).mul_left⟩
  · filter_upwards [hgeom] with m ⟨h1,hδ,hd,hs,_,_,_⟩ i x q hq
    apply integral_eq_zero_of_ae
    filter_upwards with k
    have hp : profile c m (m ^ (-1+τ)) ((s m)⁻¹ • splice i (k,q)) = 0 := by
      by_contra hn
      apply hq
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
      intro l
      have hh := radial_scaled (hspos hs) (by
        simpa only [Pi.smul_apply, splice_succAbove] using
          ((profile_support hδ hn).1 (i.succAbove l)).le)
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm ‖q l‖ c.length, ← frequency]
      have haux := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ m/8 + m^(-1+τ) by positivity)
      linarith only [(abs_le.mp hh).2, haux, hd, h1]
    simp [ReferenceShell.coefficient, g, hp]
  · intro η hη n hn
    obtain ⟨ζ,hζ,C,hC,hord⟩ := ordered_collar_bound c b hη n
    let D : ℝ := (Fintype.card (Equiv.Perm (Fin 8)) : ℝ) * (A * C / c.length^3)
    refine ⟨D * 2^(9+n), by dsimp [D]; positivity, ?_⟩
    filter_upwards [hgeom, scale_small hτ₁ hζ] with m ⟨h1,hδ,hd,hs,hα,hsc,hnorm⟩ hsmall i x q hout
    let w := s m * m ^ (-1+τ)
    let L := w * (m + ‖x‖)
    have hw : 0 < w := mul_pos (hspos hs) hδ
    have hL : 0 < L := mul_pos hw (by positivity)
    have halpha : α m ≤ A / w^12 := hnormal hδ hd (hspos hs) hα hnorm
    rw [partial_eq_sum c b hδ (hspos hs), norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
    refine (mul_le_mul (le_refl _) (norm_sum_le _ _) (by positivity) hα).trans ?_
    have ho := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 8))))
      (fun π _ => hord (by positivity : 0 < m) hδ hsmall hs hsc i π x q hout)
    refine (mul_le_mul_of_nonneg_left ho hα).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right halpha (by positivity)).trans ?_
    calc
      _ = D * (1 / (w ^ 9 * L ^ n)) := by
        change A / w ^ 12 * (_ * (C * (w / c.length) ^ 3 / L ^ n)) = _
        dsimp only [D]
        field_simp
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (renormalize_bound h1 hs.1 hτ n x)
          (show 0 ≤ D by dsimp [D]; positivity)
        exact hh.trans_eq (by ring)

end QG.Scalar.Records.SmoothOutgoingHard
