import QG.Scalar.Scattering.LateTime.Angles.LatePairFrame
import QG.Scalar.Scattering.LateTime.Angles.LateAngularModulus

/-! The motion of an outgoing pair difference scales with the rest offset. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical.LogMass

open private lateAxisChart_pair from QG.Scalar.Scattering.LateTime.Angles.LateAxisChart
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

private theorem pair_shell_sub_smul {u v w w' z : Shell 2} {R : Shell 2 → VacancyRotation}
    {s : ℝ} (hz : total z ∈ futureCone)
    (hu : total u = (1,0)) (hv : total v = (1,0))
    (hw : total w = (1,0)) (hw' : total w' = (1,0))
    (hd : ∀ i, u i - v i = s • (w i - w' i)) :
    latePairShell R u z - latePairShell R v z =
      s • (latePairShell R w z - latePairShell R w' z) := by
  funext i
  let T := (R z).val
  let L := (pairBoost (total z) hz).L
  let m := invariantMass (total z)
  have hnull {a b : Shell 2} (ha : total a = (1,0)) (hb : total b = (1,0)) :
      nullVec (T (a i)) - nullVec (T (b i)) = (0, T (a i - b i)) := by
    apply Prod.ext
    · change ‖T (a i)‖ - ‖T (b i)‖ = 0
      rw [T.norm_map, T.norm_map, (lateAxisChart_pair ha).2 i, (lateAxisChart_pair hb).2 i, sub_self]
    · exact (map_sub T _ _).symm
  have he : nullVec (T (u i)) - nullVec (T (v i)) =
      s • (nullVec (T (w i)) - nullVec (T (w' i))) := by
    rw [hnull hu hv, hnull hw hw', hd i, map_smul]
    simp only [Prod.smul_mk, smul_zero]
  have hL : L (m • nullVec (T (u i))) - L (m • nullVec (T (v i))) =
      s • (L (m • nullVec (T (w i))) - L (m • nullVec (T (w' i)))) := by
    rw [← map_sub, ← smul_sub, he, smul_comm m s, map_smul, smul_sub, map_sub]
  exact congrArg Prod.snd hL

theorem late_angular_offset {q u v : Shell 2} {R : Shell 2 → VacancyRotation} {J ρ : ℝ}
    (hq : total q ∈ futureCone) (he : (total q).1 ≤ 1) (hJ : 1 ≤ J)
    (hm : ∀ w : Shell 2, total w = (1,0) → LateMotion (latePairShell R w) q J)
    (hu : total u = (1,0)) (hv : total v = (1,0)) (h : ‖u-v‖ ≤ ρ) :
    let F := fun z => latePairShell R u z - latePairShell R v z
    ‖F q‖ ≤ 2*ρ ∧ ∀ᶠ y in 𝓝 q, ‖F q - F y‖ ≤ 4*J*ρ*‖q-y‖ := by
  intro F
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have huopp := (lateAxisChart_pair hu).1
  have hvopp := (lateAxisChart_pair hv).1
  by_cases hzero : u 0 = v 0
  · have huv : u = v := by
      funext i
      fin_cases i
      · exact hzero
      · change u 1 = v 1
        rw [huopp, hvopp, hzero]
    subst v
    refine ⟨?_, ?_⟩
    · simp only [F, sub_self, norm_zero]
      positivity
    · filter_upwards with y
      simp only [F, sub_self, norm_zero]
      positivity
  let s := ‖u 0 - v 0‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
  have hsρ : s ≤ ρ := (norm_le_pi_norm (u-v) 0).trans h
  let n := s⁻¹ • (u 0 - v 0)
  have hn : ‖n‖ = 1 := by
    change ‖s⁻¹ • (u 0 - v 0)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact inv_mul_cancel₀ hs.ne'
  let w := opposite 1 n
  let w' := opposite 1 (-n)
  have hw : total w = (1,0) :=
    opposite_total 1 zero_lt_one ⟨n, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hw' : total w' = (1,0) :=
    opposite_total 1 zero_lt_one ⟨-n, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hn⟩
  have hd₀ : u 0 - v 0 = s • (w 0 - w' 0) := by
    change u 0 - v 0 = s • (((1 : ℝ)/2) • n - ((1 : ℝ)/2) • (-n))
    rw [smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num [n, smul_smul, hs.ne']
  have hd (i : Fin 2) : u i - v i = s • (w i - w' i) := by
    fin_cases i
    · exact hd₀
    · change u 1 - v 1 = s • (w 1 - w' 1)
      rw [huopp, hvopp, (lateAxisChart_pair hw).1, (lateAxisChart_pair hw').1,
        show -u 0 - -v 0 = -(u 0-v 0) by abel,
        show -w 0 - -w' 0 = -(w 0-w' 0) by abel, smul_neg, hd₀]
  have hF (z : Shell 2) (hz : total z ∈ futureCone) :
      F z = s • (latePairShell R w z - latePairShell R w' z) :=
    pair_shell_sub_smul hz hu hv hw hw' hd
  have hsize {p : Shell 2} (hp : total p = (1,0)) :
      ‖latePairShell R p q‖ ≤ 1 := by
    have ht : total (latePairShell R p q) = total q := total_shellAt _ (late_pair_total (R q) hp) _ hq
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    refine (shell_leg_norm_le_total _ i).trans ?_
    rwa [ht]
  refine ⟨?_, ?_⟩
  · rw [hF q hq, norm_smul, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ s*(‖latePairShell R w q‖ + ‖latePairShell R w' q‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le
      _ ≤ s*(1+1) := mul_le_mul_of_nonneg_left (add_le_add (hsize hw) (hsize hw')) hs.le
      _ ≤ 2*ρ := by linarith
  have htotal : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hnear : ∀ᶠ y : Shell 2 in 𝓝 q, total y ∈ futureCone :=
    htotal.continuousAt.eventually (isOpen_futureCone.mem_nhds hq)
  have hJ₂ : J < 2*J := by linarith
  filter_upwards [hnear, (hm w hw).secant hJ₂, (hm w' hw').secant hJ₂] with y hy ha hb
  rw [hF q hq, hF y hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  rw [show (latePairShell R w q - latePairShell R w' q) -
      (latePairShell R w y - latePairShell R w' y) =
      (latePairShell R w q - latePairShell R w y) -
      (latePairShell R w' q - latePairShell R w' y) by abel]
  calc
    _ ≤ s*(‖latePairShell R w q - latePairShell R w y‖ +
        ‖latePairShell R w' q - latePairShell R w' y‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le
    _ ≤ s*(2*J*‖q-y‖ + 2*J*‖q-y‖) := mul_le_mul_of_nonneg_left (add_le_add ha hb) hs.le
    _ ≤ ρ*(2*J*‖q-y‖ + 2*J*‖q-y‖) := mul_le_mul_of_nonneg_right hsρ (by positivity)
    _ = _ := by ring

end QG.Scalar.Scattering
