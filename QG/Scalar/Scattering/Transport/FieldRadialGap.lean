import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.LateTime.Waves.FieldGap
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-! The signed split gap is nondecreasing in log mass at fixed spatial momentum. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

private def blockTotal {n : ℕ} (q : Shell n) (s : Finset (Fin n)) : Four :=
  ∑ i ∈ s, nullVec (q i)

private theorem blockTotal_cone {n : ℕ} (q : Shell n) (s : Finset (Fin n)) :
    ‖(blockTotal q s).2‖ ≤ (blockTotal q s).1 := by
  simp only [blockTotal, Prod.snd_sum, Prod.fst_sum, nullVec]
  exact norm_sum_le _ _

private theorem radial_block_square (ϑ : Cutoff) {n : ℕ} (q : Shell n)
    (s : Finset (Fin n)) (P : Space3) (y : ℝ) :
    ‖∑ i ∈ s, shellAt q (massAt ϑ y) (momentumAt ϑ P y) i‖ ^ 2 =
      ((momentumAt ϑ P y).1 * (blockTotal q s).1 + ⟪P, (blockTotal q s).2⟫_ℝ) ^ 2 -
        ((momentumAt ϑ P y).1 ^ 2 - ‖P‖ ^ 2) *
          ((blockTotal q s).1 ^ 2 - ‖(blockTotal q s).2‖ ^ 2) := by
  let R := momentumAt ϑ P y
  let m := massAt ϑ y
  let a := blockTotal q s
  let B := pairBoost R (momentumAt_future ϑ P y)
  have hm : invariantMass R = m := invariantMass_momentumAt ϑ P y
  have hm₀ : 0 < m := massAt_pos ϑ y
  have hspace : (B.L (m • a)).2 = ∑ i ∈ s, shellAt q m R i := by
    simp only [a, blockTotal, Finset.smul_sum, map_sum, Prod.snd_sum, B, shellAt]
    rfl
  have htime : (B.L (m • a)).1 = R.1 * a.1 + ⟪P, a.2⟫_ℝ := by
    change (R.1 * (m * a.1) + ⟪P, m • a.2⟫_ℝ) / invariantMass R = _
    rw [hm, real_inner_smul_right]
    apply (div_eq_iff hm₀.ne').mpr
    ring
  have hmass : m ^ 2 = R.1 ^ 2 - ‖P‖ ^ 2 := by
    rw [← hm]
    exact invariantMass_sq_of_future R (momentumAt_future ϑ P y)
  have hmetric := B.metric (m • a) (m • a)
  simp only [minkowski, real_inner_self_eq_norm_sq, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, norm_smul, Real.norm_of_nonneg hm₀.le] at hmetric
  rw [hspace, htime] at hmetric
  change ‖∑ i ∈ s, shellAt q m R i‖ ^ 2 =
    (R.1 * a.1 + ⟪P, a.2⟫_ℝ) ^ 2 - (R.1 ^ 2 - ‖P‖ ^ 2) * (a.1 ^ 2 - ‖a.2‖ ^ 2)
  rw [← hmass]
  nlinarith only [hmetric]

/-- The square formula for a boosted spatial norm gives a sharp Lipschitz
bound in the total energy, with the rest-frame spatial norm as constant. -/
private theorem boosted_norm_increment {e f a b d C w v : ℝ} (hef : e ≤ f)
    (hb : 0 ≤ b) (hcone : b ^ 2 ≤ a ^ 2) (hGram : d ^ 2 ≤ C * b ^ 2)
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hW : w ^ 2 = (e * a + d) ^ 2 - (e ^ 2 - C) * (a ^ 2 - b ^ 2))
    (hV : v ^ 2 = (f * a + d) ^ 2 - (f ^ 2 - C) * (a ^ 2 - b ^ 2)) :
    |v - w| ≤ b * (f - e) := by
  have hbound (g z : ℝ) (hz : 0 ≤ z)
      (hZ : z ^ 2 = (g * a + d) ^ 2 - (g ^ 2 - C) * (a ^ 2 - b ^ 2)) :
      |g * b ^ 2 + a * d| ≤ b * z := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hb hz)).mp
    rw [sq_abs]
    calc
      _ ≤ (g * b ^ 2 + a * d) ^ 2 + (a ^ 2 - b ^ 2) * (C * b ^ 2 - d ^ 2) :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hcone) (sub_nonneg.mpr hGram))
      _ = (b * z) ^ 2 := by rw [mul_pow, hZ]; ring
  have hgap := sub_nonneg.mpr hef
  by_cases hzero : v + w = 0
  · have hv₀ : v = 0 := by linarith
    have hw₀ : w = 0 := by linarith
    rw [hv₀, hw₀, sub_self, abs_zero]
    exact mul_nonneg hb hgap
  have hpos : 0 < v + w := lt_of_le_of_ne (add_nonneg hv hw) (fun h => hzero h.symm)
  have hfactor : (v - w) * (v + w) =
      (f - e) * ((f * b ^ 2 + a * d) + (e * b ^ 2 + a * d)) := calc
    _ = v ^ 2 - w ^ 2 := by ring
    _ = _ := by rw [hV, hW]; ring
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    |v - w| * (v + w) = |(v - w) * (v + w)| := by rw [abs_mul, abs_of_pos hpos]
    _ = (f - e) * |(f * b ^ 2 + a * d) + (e * b ^ 2 + a * d)| := by
      rw [hfactor, abs_mul, abs_of_nonneg hgap]
    _ ≤ (f - e) * (b * v + b * w) := mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (hbound f v hv hV) (hbound e w hw hW))) hgap
    _ = b * (f - e) * (v + w) := by ring

/-- Changing the log mass at fixed spatial momentum cannot decrease the
free energy minus the signed group energy. -/
theorem splitGap_radial_mono (c : Constants) (ϑ : Cutoff) {n : ℕ}
    {p : SignedPhasePartition n} (hp : IsSignedPhasePartition p)
    (q : Shell n) (hq : total q = (1, 0)) (P : Space3) :
    Monotone (fun y => splitGap c p (c.hbar⁻¹ •
      shellAt q (massAt ϑ y) (momentumAt ϑ P y))) := by
  classical
  let k (y : ℝ) := shellAt q (massAt ϑ y) (momentumAt ϑ P y)
  let E (y : ℝ) := (momentumAt ϑ P y).1
  let W (s : Finset (Fin n)) (y : ℝ) := ‖∑ i ∈ s, k y i‖
  let sign (neg : Bool) : ℝ := if neg then -1 else 1
  have hcover : p.biUnion Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    intro i
    obtain ⟨a, ha, _⟩ := hp.2.1 i
    exact Finset.mem_biUnion.mpr ⟨a, ha.1, ha.2⟩
  have hdisjoint : Set.PairwiseDisjoint (↑p : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun i hai hbi => ?_
    obtain ⟨s, _, hs⟩ := hp.2.1 i
    exact hab ((hs a ⟨ha, hai⟩).trans (hs b ⟨hb, hbi⟩).symm)
  have hnorm : (∑ a ∈ p, ‖(blockTotal q a.1).2‖) ≤ 1 := calc
    _ ≤ ∑ a ∈ p, (blockTotal q a.1).1 := Finset.sum_le_sum fun a _ => blockTotal_cone q a.1
    _ = (total q).1 := by
      simp only [blockTotal, Prod.fst_sum, total]
      rw [← Finset.sum_biUnion hdisjoint, hcover]
    _ = 1 := congrArg Prod.fst hq
  have hgap (y : ℝ) : splitGap c p (c.hbar⁻¹ • k y) =
      (E y - ∑ a ∈ p, sign a.2 * W a.1 y) / c.hbar := by
    rw [splitGap, freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne',
      total_shellAt_momentumAt ϑ q hq P y]
    simp only [signedPhaseEnergy, Pi.smul_apply, smul_inv_smul₀ c.quantum.ne', sign, W, E]
  intro y z hyz
  have hm : massAt ϑ y ≤ massAt ϑ z :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyz) ϑ.massUnit_pos.le
  have hE : E y ≤ E z := by
    apply Real.sqrt_le_sqrt
    exact add_le_add (le_refl _) ((sq_le_sq₀ (massAt_pos ϑ y).le (massAt_pos ϑ z).le).mpr hm)
  have hblock (s : Finset (Fin n)) :
      |W s z - W s y| ≤ ‖(blockTotal q s).2‖ * (E z - E y) := by
    have hc := blockTotal_cone q s
    have hs : ‖(blockTotal q s).2‖ ^ 2 ≤ (blockTotal q s).1 ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hc)).mpr hc
    have hGram : ⟪P, (blockTotal q s).2⟫_ℝ ^ 2 ≤ ‖P‖ ^ 2 * ‖(blockTotal q s).2‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)
    exact boosted_norm_increment hE (norm_nonneg _) hs hGram (norm_nonneg _) (norm_nonneg _)
      (radial_block_square ϑ q s P y) (radial_block_square ϑ q s P z)
  have hsigned (a : Finset (Fin n) × Bool) :
      sign a.2 * (W a.1 z - W a.1 y) ≤ ‖(blockTotal q a.1).2‖ * (E z - E y) := by
    cases a.2 with
    | false => simpa [sign] using (le_abs_self _).trans (hblock a.1)
    | true => simpa [sign] using (neg_le_abs _).trans (hblock a.1)
  have hsum :
      (∑ a ∈ p, sign a.2 * W a.1 z) - (∑ a ∈ p, sign a.2 * W a.1 y) ≤ E z - E y := calc
    _ = ∑ a ∈ p, sign a.2 * (W a.1 z - W a.1 y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm
    _ ≤ ∑ a ∈ p, ‖(blockTotal q a.1).2‖ * (E z - E y) :=
      Finset.sum_le_sum fun a _ => hsigned a
    _ ≤ E z - E y := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hE) hnorm
  change splitGap c p (c.hbar⁻¹ • k y) ≤ splitGap c p (c.hbar⁻¹ • k z)
  rw [hgap, hgap]
  apply (div_le_div_iff_of_pos_right c.quantum).mpr
  linarith only [hsum]

end QG.Scalar.Scattering
