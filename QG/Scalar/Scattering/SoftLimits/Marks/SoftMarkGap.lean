import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLog

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private softMark_energy_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLog

def softMarkSplitGap (v : Shell 3) : ℝ := ‖v 0‖ + ‖v 1‖ - ‖v 0 + v 1‖

def softMarkReturn (c : Constants) (a : ℝ) (k : Shell 3) (x : Space3)
    (i : Fin 2) (z : Sample) : Shell 3 :=
  Fin.snoc (c.hbar⁻¹ • (a⁻¹ • incoming c k i z.1 z.2)) x

def softMarkSampleGap (c : Constants) (a r d : ℝ) (k : Shell 3) (x : Space3)
    (i : Fin 2) (π : Equiv.Perm (Fin 3)) (z : Sample) : ℝ :=
  r * softMarkSplitGap (softMarkReturn c a k x i z ∘ π) +
    d * (a⁻¹ * (energy k - (shifted c k i z.1).1)) / c.hbar

theorem softMark_return_limit (c : Constants) {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} {k : ι → Shell 3} {p : Shell 2} {z : ι → Sample} {w : ι → Space3}
    {x : Space3} (i : Fin 2) (ha : ∀ᶠ n in l, 0 < a n)
    (hk : Tendsto (fun n => (a n)⁻¹ • k n) l (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone) (hw : Tendsto w l (𝓝 x))
    (hz : ∀ᶠ n in l, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) i (z n).1)) :
    Tendsto (fun n => softMarkReturn c (a n) (k n) (w n) i (z n)) l
      (𝓝 (Fin.snoc (c.hbar⁻¹ • p) x)) := by

  obtain ⟨v, hv, _, _, hS, _, hv'⟩ := hardShift_soft_frames c ha hk hp
    (z := z) (hz.mono fun _ h => ⟨h.1, h.2.1⟩) i
  have hq : Tendsto (fun n => (a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2) l (𝓝 p) := by
    have h := (continuousAt_boostedRestPair (z := (total p, v)) hp).tendsto.comp
      (hS.prodMk_nhds hv')
    change Tendsto (fun n => boostedRestPair ((a n)⁻¹ • shifted c (k n) i (z n).1)
      (z n).2) l (𝓝 (boostedRestPair (total p) v)) at h
    rw [← hv] at h
    refine h.congr' ?_
    filter_upwards [ha, hz] with n hn hzn
    rw [boostedRestPair_smul (inv_pos.mpr hn) _ (hardShift_cone_of_future hzn.2.2),
      incoming_eq_boostedRestPair _ _ _ _ _ hzn.2.2]
  have hq' := tendsto_const_nhds.smul (c := c.hbar⁻¹) hq
  refine tendsto_pi_nhds.mpr fun j => ?_
  cases j using Fin.lastCases with
  | last => simpa only [softMarkReturn, Fin.snoc_last] using hw
  | cast j => simpa only [softMarkReturn, Fin.snoc_castSucc] using (tendsto_pi_nhds.mp hq' j)

private theorem softMarkGap_smul {t : ℝ} (ht : 0 ≤ t) (v : Shell 3) :
    softMarkSplitGap (t • v) = t * softMarkSplitGap v := by
  simp only [softMarkSplitGap, Pi.smul_apply, ← smul_add, norm_smul, Real.norm_of_nonneg ht]
  ring

private theorem softMarkGap_dist (v w : Shell 3) :
    |softMarkSplitGap v - softMarkSplitGap w| ≤ 4 * dist v w := by
  have h (j : Fin 3) : ‖v j - w j‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) j
  have h₀ := (abs_norm_sub_norm_le (v 0) (w 0)).trans (h 0)
  have h₁ := (abs_norm_sub_norm_le (v 1) (w 1)).trans (h 1)
  have h₂ : |‖v 0 + v 1‖ - ‖w 0 + w 1‖| ≤ ‖v - w‖ + ‖v - w‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))
  rw [dist_eq_norm, softMarkSplitGap, softMarkSplitGap, sub_sub_sub_comm, add_sub_add_comm]
  calc
    _ ≤ |(‖v 0‖ - ‖w 0‖) + (‖v 1‖ - ‖w 1‖)| + |‖v 0 + v 1‖ - ‖w 0 + w 1‖| :=
      by simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((‖v 0‖ - ‖w 0‖) + (‖v 1‖ - ‖w 1‖)) 0
          (‖v 0 + v 1‖ - ‖w 0 + w 1‖)
    _ ≤ (|‖v 0‖ - ‖w 0‖| + |‖v 1‖ - ‖w 1‖|) + |‖v 0 + v 1‖ - ‖w 0 + w 1‖| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith only [h₀, h₁, h₂]

private theorem softMarkGap_snoc_smul (t h : ℝ) (u : Shell 2) (x : Space3) :
    (Fin.snoc (h • (t • u)) (t • x) : Shell 3) = t • Fin.snoc (h • u) x := by
  funext j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last, Pi.smul_apply]
  | cast j => simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_smul, mul_comm h t]

private theorem softMarkGap_snoc_dist {h : ℝ} (hh : 0 ≤ h) (u v : Shell 2) (x : Space3)
    (π : Equiv.Perm (Fin 3)) :
    dist (Fin.snoc (h • u) x ∘ π : Shell 3) (Fin.snoc (h • v) x ∘ π : Shell 3) ≤
      h * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hh (norm_nonneg _))).mpr
  intro j
  change ‖(Fin.snoc (h • u) x : Shell 3) (π j) - (Fin.snoc (h • v) x : Shell 3) (π j)‖ ≤ h * ‖u - v‖
  generalize π j = j'
  cases j' using Fin.lastCases with
  | last => simp only [Fin.snoc_last, sub_self, norm_zero]; positivity
  | cast j =>
    simp only [Fin.snoc_castSucc, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) hh

private theorem softMarkGap_bounded_time {ι : Type*} {l : Filter ι}
    {q T e E : ι → ℝ} (hq : ∀ᶠ n in l, |q n| ≤ T n)
    (he : ∀ᶠ n in l, |e n| ≤ E n)
    (hE : Tendsto (fun n => T n * E n) l (𝓝 0)) :
    Tendsto (fun n => q n * e n) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hE
  filter_upwards [hq, he] with n hqn hen
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hqn hen (abs_nonneg _) ((abs_nonneg _).trans hqn)

private theorem softMarkGap_bounded_ratio {ι : Type*} {l : Filter ι}
    {q T e : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ᶠ n in l, 0 < T n) (hq : ∀ᶠ n in l, |q n| ≤ T n)
    (he : Tendsto e l (𝓝 0)) : Tendsto (fun n => b / T n * q n * e n) l (𝓝 0) := by
  have he' := he.norm.const_mul b
  rw [norm_zero, mul_zero] at he'
  refine squeeze_zero_norm' ?_ he'
  filter_upwards [hT, hq] with n hTn hqn
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hb, abs_of_pos hTn,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ b / T n * T n := mul_le_mul_of_nonneg_left hqn (div_nonneg hb hTn.le)
    _ = b := div_mul_cancel₀ _ hTn.ne'

set_option maxHeartbeats 1500000 in

theorem softMark_sample_gap (c : Constants) {ι : Type*} {l : Filter ι}
    {a T r d : ι → ℝ} {k : ι → Shell 3} {p : Shell 2} {z : ι → Sample}
    (i : Fin 2) (x : Space3) (π : Equiv.Perm (Fin 3)) (b : ℝ) (hb : 0 < b)
    (hT : Tendsto T l atTop) (hbound : ∀ᶠ n in l, |r n| ≤ T n ∧ |d n| ≤ T n)
    (ha : ∀ᶠ n in l, 0 < a n)
    (hk : Tendsto (fun n => (a n)⁻¹ • k n) l (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone)
    (hz : ∀ᶠ n in l, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) i (z n).1)) :
    let t n := 1 + b / T n
    let G n := softMarkSampleGap c (a n) (r n) (d n)
    Tendsto (fun n => G n (t n • k n) (t n • x) i π (z n) -
      G n (k n) x i π (z n) - b / T n * (r n * softMarkSplitGap
        ((Fin.snoc (c.hbar⁻¹ • p) x : Shell 3) ∘ π))) l (𝓝 0) := by
  let t (n : ι) := 1 + b / T n
  let q (n : ι) := (a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2
  let v (n : ι) := (a n)⁻¹ • incoming c (t n • k n) i (z n).1 (z n).2
  let V (n : ι) := softMarkReturn c (a n) (k n) x i (z n) ∘ π
  let W (n : ι) := softMarkReturn c (a n) (t n • k n) (t n • x) i (z n) ∘ π
  let A (n : ι) := softMarkSplitGap (V n)
  let B (n : ι) := softMarkSplitGap (W n)
  let A₀ := softMarkSplitGap ((Fin.snoc (c.hbar⁻¹ • p) x : Shell 3) ∘ π)
  let E (n : ι) := (a n)⁻¹ * (energy (k n) - (shifted c (k n) i (z n).1).1)
  let F (n : ι) := (a n)⁻¹ * (energy (t n • k n) - (shifted c (t n • k n) i (z n).1).1)
  let J (n : ι) := (a n)⁻¹ * ((shifted c (t n • k n) i (z n).1).1 -
    t n * (shifted c (k n) i (z n).1).1)
  have hTpos : ∀ᶠ n in l, 0 < T n :=
    (hT.eventually_ge_atTop (1 : ℝ)).mono fun _ hn => zero_lt_one.trans_le hn
  have htpos : ∀ᶠ n in l, 0 < t n :=
    hTpos.mono fun n hn => add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hb.le hn.le)
  have hh : 0 ≤ c.hbar⁻¹ := (inv_pos.mpr c.quantum).le
  obtain ⟨_, hDist, hTime⟩ := softMark_log_incoming c i b hb hT ha hk hp hz
  change Tendsto (fun n => T n * dist (v n) (t n • q n)) l (𝓝 0) at hDist
  change Tendsto (fun n => T n * |J n|) l (𝓝 0) at hTime
  have hA : Tendsto A l (𝓝 A₀) := by
    have hret := softMark_return_limit c i ha hk hp (tendsto_const_nhds (x := x)) hz
    have hV : Tendsto V l (𝓝 ((Fin.snoc (c.hbar⁻¹ • p) x : Shell 3) ∘ π)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      exact tendsto_pi_nhds.mp hret (π j)
    have hcont : Continuous softMarkSplitGap := by unfold softMarkSplitGap; fun_prop
    exact hcont.continuousAt.tendsto.comp hV
  have hTerm₁ : Tendsto (fun n => r n * (B n - t n * A n)) l (𝓝 0) := by
    have h := hDist.const_mul (4 * c.hbar⁻¹)
    rw [mul_zero] at h
    apply softMarkGap_bounded_time (hq := hbound.mono fun _ hn => hn.1)
      (E := fun n => (4 * c.hbar⁻¹) * dist (v n) (t n • q n))
    · filter_upwards [htpos] with n hn
      have hEq : (Fin.snoc (c.hbar⁻¹ • (t n • q n)) (t n • x) : Shell 3) ∘ π =
          t n • V n := by rw [softMarkGap_snoc_smul]; rfl
      have hW : W n = (Fin.snoc (c.hbar⁻¹ • v n) (t n • x) : Shell 3) ∘ π := rfl
      change |softMarkSplitGap (W n) - t n * softMarkSplitGap (V n)| ≤ _
      rw [← softMarkGap_smul hn.le, ← hEq, hW]
      exact (softMarkGap_dist _ _).trans
        ((mul_le_mul_of_nonneg_left (softMarkGap_snoc_dist hh (v n) (t n • q n) (t n • x) π)
          (by norm_num)).trans_eq (by ring))
    · exact h.congr fun n => by ring
  have hTerm₂ : Tendsto (fun n => b / T n * r n * (A n - A₀)) l (𝓝 0) := by
    apply softMarkGap_bounded_ratio hb.le hTpos (hbound.mono fun _ hn => hn.1)
    simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := A₀))
  have hE : Tendsto E l (𝓝 0) := by
    obtain ⟨_, _, hTot, _, hShift, _, _⟩ := hardShift_soft_frames c ha hk hp
      (z := z) (hz.mono fun _ h => ⟨h.1, h.2.1⟩) i
    have h₁ := continuous_fst.continuousAt.tendsto.comp hTot
    have h₂ := continuous_fst.continuousAt.tendsto.comp hShift
    simpa only [Function.comp_apply, E, energy, Prod.smul_fst, smul_eq_mul, mul_sub, sub_self]
      using h₁.sub h₂
  have hTerm₃ : Tendsto (fun n => d n * (F n - t n * E n)) l (𝓝 0) := by
    apply softMarkGap_bounded_time (hq := hbound.mono fun _ hn => hn.2) (E := fun n => |J n|) ?_ hTime
    filter_upwards [htpos] with n hn
    have hEq : F n - t n * E n = -J n := by
      simp only [F, E, J, softMark_energy_smul hn]
      ring
    rw [hEq, abs_neg]
  have hTerm₄ : Tendsto (fun n => b / T n * d n * E n) l (𝓝 0) :=
    softMarkGap_bounded_ratio hb.le hTpos (hbound.mono fun _ hn => hn.2) hE
  have h := (hTerm₁.add hTerm₂).add
    ((hTerm₃.add hTerm₄).div (tendsto_const_nhds (x := c.hbar)) c.quantum.ne')
  simp only [zero_div, add_zero] at h
  refine h.congr fun n => ?_
  change r n * (B n - t n * A n) + b / T n * r n * (A n - A₀) +
    (d n * (F n - t n * E n) + b / T n * d n * E n) / c.hbar =
      (r n * B n + d n * F n / c.hbar) - (r n * A n + d n * E n / c.hbar) -
        b / T n * (r n * A₀)
  dsimp only [t]
  ring

end QG.Scalar.Scattering
