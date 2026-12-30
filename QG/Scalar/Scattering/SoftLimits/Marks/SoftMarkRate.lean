import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkColumnOne
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkGap
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand

/-! Pointwise bounds and slow dilation of the time-independent marked rate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift Boson.TensorTests

open private jac_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private softDilation jac_softDilation from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private jac_floor from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
open private softMark_active_smul softMark_radius_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLog
open private Tsoft_dilate unitDirection_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot

def softMarkRate (c : Constants) (B a : ℝ) (k : Shell 3) (i : Fin 2)
    (l : Spins 4) (h : Spins 2) (z : Sample) : ℂ :=
  (a : ℂ)^8 * softMarkEntryFactor c B 0 k i l h z

theorem softMarkRate_phase (c : Constants) (B a t : ℝ) (k : Shell 3) (i : Fin 2)
    (l : Spins 4) (h : Spins 2) (z : Sample) :
    (a : ℂ)^8 * softMarkEntryFactor c B t k i l h z =
      hardShiftFreePhase c t k i z * softMarkRate c B a k i l h z := by
  unfold softMarkRate softMarkEntryFactor
  split
  · rw [hardShiftFreePhase_zero, one_mul]
    ring
  · simp only [mul_zero]

private def softMarkRateOut (c : Constants) (a : ℝ) (k : Shell 3)
    (i : Fin 2) (s : Component) : ℝ :=
  a^9 * (-c.vertex / (2 * radius k)) * soft k i s / jac c k

private def softMarkRateIn (c : Constants) (a : ℝ) (k : Shell 3)
    (i : Fin 2) (l : Spins 4) (h : Spins 2) (z : Sample) : ℂ :=
  softMarkSpin c k i ![l 0,l 1] h z * (jac c (a⁻¹ • incoming c k i z.1 z.2) : ℂ)

private theorem softMarkRate_factor (c : Constants) (B : ℝ) {a : ℝ} (ha : 0 < a)
    (k : Shell 3) (i : Fin 2) (l : Spins 4) (h : Spins 2) (z : Sample)
    (hg : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k z ∧ future (shifted c k i z.1)) :
    softMarkRate c B a k i l h z = (hardShiftMask c B (arguments k) : ℂ) *
      (softMarkRateOut c a k i (l 2) : ℂ) * softMarkRateIn c a k i l h z := by
  let q := incoming c k i z.1 z.2
  have hq : jac c (incoming c k i z.1 z.2) = a * jac c (a⁻¹ • incoming c k i z.1 z.2) := by
    have hj := jac_dilate c ha (a⁻¹ • q)
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, Real.sq_sqrt ha.le] at hj
    exact hj
  simp only [softMarkRate, softMarkEntryFactor, ite_eq_left hg, hardShiftFreePhase_zero, one_mul,
    softMarkRateOut, softMarkRateIn, hq]
  push_cast
  ring

private theorem softMarkRate_energy_sum {m : ℕ} (p : Shell m) :
    (total p).1 = ∑ j, ‖p j‖ := by
  simp only [total, Prod.fst_sum, nullVec]

private theorem softMarkRate_energy_le {a R : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (p : Shell 2) (hp : ∀ j, ‖p j‖ ≤ R) (w : Space3) (hw : ‖w‖ ≤ R) :
    energy (softShiftShell a p w) ≤ 3 * a * R := by
  have hpow : a^6 ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha.1.le ha.2 (by decide : 1 ≤ 6)
  have hx := mul_le_mul_of_nonneg_left (hp 0) ha.1.le
  have hy := mul_le_mul_of_nonneg_left (hp 1) ha.1.le
  have hw' : a^6 * ‖w‖ ≤ a * R :=
    mul_le_mul hpow hw (norm_nonneg _) ha.1.le
  rw [energy, softMarkRate_energy_sum, Fin.sum_univ_three, softShiftShell_apply]
  change ‖a • p 0‖ + ‖a • p 1‖ + ‖a^6 • w‖ ≤ _
  simp only [norm_smul, Real.norm_of_nonneg ha.1.le,
    Real.norm_of_nonneg (pow_nonneg ha.1.le 6)]
  linarith only [hx, hy, hw']

private theorem softMarkRate_out_bound (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1, ∀ p : Shell 2, (∀ j, ‖p j‖ ∈ Icc δ R) →
      ∀ w : Space3, ‖w‖ ∈ Icc δ R → ∀ i s,
        massShell (softShiftShell a p w) → ‖direction (softShiftShell a p w)‖ = 1 →
        |softMarkRateOut c a (softShiftShell a p w) i s| ≤ C := by
  let L := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)^3
  have hL : 0 < L := by unfold L; positivity [Real.pi_pos, c.quantum]
  let C := (|c.vertex| * (6 * R)) / (2 * δ * L)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun a ha p hp w hw i s hk hd => ?_⟩
  let k := softShiftShell a p w
  let v : Shell 3 := Fin.snoc p w
  have hv : ∀ j, δ ≤ ‖v j‖ := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [v, Fin.snoc_last] using hw.1
    | cast j => simpa only [v, Fin.snoc_castSucc] using (hp j).1
  have hvk : softDilation ha.1 v = k := by
    rw [softShiftShell_dilation ha.1]
    congr 1
    · funext j
      fin_cases j <;> rfl
  have hj : a^4 * L ≤ jac c k := by
    rw [← hvk, jac_softDilation]
    exact mul_le_mul_of_nonneg_left (jac_floor c hv) (pow_nonneg ha.1.le 4)
  have hr : a^6 * δ ≤ radius k := by
    rw [show radius k = a^6 * ‖w‖ from softShiftShell_radius ha.1 p w]
    exact mul_le_mul_of_nonneg_left hw.1 (pow_nonneg ha.1.le 6)
  have hj₀ : 0 < jac c k := (mul_pos (pow_pos ha.1 4) hL).trans_le hj
  have hr₀ : 0 < radius k := (mul_pos (pow_pos ha.1 6) hδ).trans_le hr
  have hs : |soft k i s| ≤ 6 * a * R := by
    have he := softMarkRate_energy_le ha p (fun j => (hp j).2) w hw.2
    exact (hardShiftSoft_le k i hk hd s).trans (by change energy k ≤ _ at he; linarith)
  change |softMarkRateOut c a k i s| ≤ C
  rw [softMarkRateOut, abs_div, abs_mul, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg ha.1.le 9), abs_of_pos (mul_pos (by norm_num) hr₀),
    abs_of_pos hj₀]
  calc
    _ = (a^9 * |c.vertex| * |soft k i s|) / ((2 * radius k) * jac c k) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (a^10 * (|c.vertex| * (6 * R))) / (a^10 * (2 * δ * L)) := by
      apply div_le_div₀ (by positivity)
      · calc
          _ ≤ a^9 * |c.vertex| * (6 * a * R) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg (pow_nonneg ha.1.le 9) (abs_nonneg _))
          _ = _ := by ring
      · exact mul_pos (pow_pos ha.1 10) (mul_pos (mul_pos (by norm_num) hδ) hL)
      · calc
          _ = (2 * (a^6 * δ)) * (a^4 * L) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hj
            (mul_nonneg (pow_nonneg ha.1.le 4) hL.le) (mul_nonneg (by norm_num) hr₀.le)
    _ = C := mul_div_mul_left _ _ (pow_ne_zero 10 ha.1.ne')

private theorem softMarkRate_jac_le (c : Constants) {m : ℕ} {q : Shell m} {U : ℝ}
    (hq : ∀ j, ‖q j‖ ≤ U) :
    jac c q ≤ Real.sqrt ((2 * Real.pi)^3 * 2 * U / c.hbar^3)^m := by
  rw [show ∀ x : ℝ, x^m = ∏ _j : Fin m, x from fun _ => by simp]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun j _ => ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq j) (by positivity [Real.pi_pos])) (by positivity [c.quantum]))

theorem softMarkRate_bound (c : Constants) {B δ R : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1, ∀ p : Shell 2, (∀ i, ‖p i‖ ∈ Icc δ R) →
      ∀ w : Space3, ‖w‖ ∈ Icc δ R → ∀ i l h z,
        ‖softMarkRate c B a (softShiftShell a p w) i l h z‖ ≤ C := by
  obtain ⟨C, hC, hOut⟩ := softMarkRate_out_bound c hδ hR
  let J := Real.sqrt ((2 * Real.pi)^3 * 2 * (6 * R) / c.hbar^3)^2
  have hJ : 0 ≤ J := sq_nonneg _
  refine ⟨C * J, mul_nonneg hC hJ, fun a ha p hp w hw i l h z => ?_⟩
  let k := softShiftShell a p w
  change ‖softMarkRate c B a k i l h z‖ ≤ _
  by_cases hg : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k z ∧ future (shifted c k i z.1)
  · have hk := hg.1
    have hm := hg.2.1
    have hz := hg.2.2.2.1
    have hd := (hardShiftMask_geometry c hB hb k hk hm).1.2.2.1
    have he := softMarkRate_energy_le ha p (fun j => (hp j).2) w hw.2
    let q := incoming c k i z.1 z.2
    have hi : (total q).1 ≤ 2 * energy k :=
      (hardShiftMask_incomingBand c hB hb hk hm i hz.1 z.2).2.2.2
    have hq (j : Fin 2) : ‖(a⁻¹ • q) j‖ ≤ 6 * R := by
      have hj : ‖q j‖ ≤ (total q).1 := by
        rw [softMarkRate_energy_sum]
        exact Finset.single_le_sum (fun j _ => norm_nonneg (q j)) (Finset.mem_univ j)
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.1.le),
        ← div_eq_inv_mul, div_le_iff₀ ha.1]
      change energy k ≤ _ at he
      linarith only [hj, hi, he]
    have hj₀ : 0 ≤ jac c (a⁻¹ • q) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hIn : ‖softMarkRateIn c a k i l h z‖ ≤ J := by
      rw [softMarkRateIn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hj₀]
      exact (mul_le_of_le_one_left hj₀ (softMarkSpin_norm_le c hB hb hk hm i _ h z hz)).trans
        (softMarkRate_jac_le c hq)
    have hmask := hardShiftMask_bounds c B (arguments k)
    rw [softMarkRate_factor c B ha.1 k i l h z hg, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hmask.1, Real.norm_eq_abs]
    calc
      _ ≤ |softMarkRateOut c a k i (l 2)| * ‖softMarkRateIn c a k i l h z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hmask.2) (norm_nonneg _)
      _ ≤ C * J := mul_le_mul (hOut a ha p hp w hw i (l 2) hk hd) hIn (norm_nonneg _) hC
  · simp [softMarkRate, softMarkEntryFactor, hg, mul_nonneg hC hJ]

private theorem softMarkRate_out_smul (c : Constants) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (k : Shell 3) (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone)
    (i : Fin 2) (s : Component) :
    softMarkRateOut c a (t • k) i s = (Real.sqrt t ^ 3)⁻¹ * softMarkRateOut c a k i s := by
  have hs : soft (t • k) i s = t * soft k i s := by
    rcases s with ⟨u,v⟩ | ⟨⟩
    · simp only [soft, hardShift_nominal_smul ht k hk hq, Pi.smul_apply, unitDirection_dilate ht,
        Tsoft_dilate ht, Matrix.smul_apply, smul_eq_mul]
    · simp only [soft, mul_zero]
  simp only [softMarkRateOut, softMark_radius_smul ht, hs, jac_dilate c ht,
    div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (t * t⁻¹) * ((Real.sqrt t ^ 3)⁻¹ *
        (a^9 * (-c.vertex * ((radius k)⁻¹ * (2 : ℝ)⁻¹)) * soft k i s * (jac c k)⁻¹)) := by
      ring
    _ = _ := by rw [mul_inv_cancel₀ ht.ne', one_mul]

private theorem softMarkRate_shell_smul (a t : ℝ) (p : Shell 2) (w : Space3) :
    t • softShiftShell a p w = softShiftShell a (t • p) (t • w) := by
  rw [softShiftShell_apply, softShiftShell_apply]
  funext j
  fin_cases j <;> exact smul_comm t _ _

private theorem softMarkRate_massCap (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0) :
    energy k ≤ c.mass := by
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hp : arguments k ∈ positiveWindow := ⟨he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  have houter : energy k < B / 2 := (hardShiftMask_support c hB ⟨subset_tsupport _ hm, hp⟩).1
  linarith

private theorem softMarkRate_in_tendsto (c : Constants) {ι : Type*} {d : Filter ι}
    {a : ι → ℝ} {k : ι → Shell 3} {p : Shell 2} {z : ι → Sample}
    (ha : ∀ᶠ n in d, 0 < a n)
    (hk : Tendsto (fun n => (a n)⁻¹ • k n) d (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone) (i : Fin 2) (l : Spins 4) (h : Spins 2)
    (hz : ∀ᶠ n in d, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) i (z n).1)) :
    Tendsto (fun n => softMarkRateIn c (a n) (k n) i l h (z n)) d
      (𝓝 ((∏ m : Fin 2, screenCoordinate (h m) (p m) ((![l 0,l 1] : Spins 2) m)) *
        (jac c p : ℂ))) := by
  let q (n : ι) := (a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2
  have hret := softMark_return_limit c i ha hk hp (tendsto_const_nhds (x := (0 : Space3))) hz
  have hq' : Tendsto (fun n => c.hbar⁻¹ • q n) d (𝓝 (c.hbar⁻¹ • p)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [softMarkReturn, Fin.snoc_castSucc] using tendsto_pi_nhds.mp hret j.castSucc
  have hq : Tendsto q d (𝓝 p) := by
    simpa only [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul] using
      (tendsto_const_nhds (x := c.hbar)).smul hq'
  have hj : Continuous (fun q : Shell 2 => (jac c q : ℂ)) := by unfold jac; fun_prop
  exact (softMarkSpin_tendsto c ha hk hp i ![l 0,l 1] h hz).mul
    (hj.continuousAt.tendsto.comp hq)

set_option maxHeartbeats 900000 in
theorem softMarkRate_slow (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {ι : Type*} {d : Filter ι} {a t : ι → ℝ} {p : Shell 2} {w : Space3} {z : ι → Sample}
    (ha : Tendsto a d (𝓝[>] 0)) (ht : Tendsto t d (𝓝 1))
    (hp : total p ∈ futureCone) (hw : w ≠ 0)
    (hz : ∀ᶠ n in d, activeSample (softShiftShell (a n) p w) (z n))
    (i : Fin 2) (l : Spins 4) (h : Spins 2) :
    Tendsto (fun n =>
      let k := softShiftShell (a n) p w
      softMarkRate c B (a n) (t n • k) i l h (z n) -
        softMarkRate c B (a n) k i l h (z n)) d (𝓝 0) := by
  let k (n : ι) := softShiftShell (a n) p w
  let v (n : ι) := t n • k n
  have ha₀ : Tendsto a d (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have haPos : ∀ᶠ n in d, 0 < a n := ha.eventually self_mem_nhdsWithin
  have htPos : ∀ᶠ n in d, 0 < t n := ht.eventually_const_lt zero_lt_one
  have hpT : Tendsto (fun n => t n • p) d (𝓝 p) := by
    simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := p))
  have hwT : Tendsto (fun n => t n • w) d (𝓝 w) := by
    simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := w))
  have hplateau := softShiftShell_window c hB hb ha tendsto_const_nhds tendsto_const_nhds hp hw
  have hplateau' := softShiftShell_window c hB hb ha hpT hwT hp hw
  simp_rw [← softMarkRate_shell_smul] at hplateau'
  have hg : ∀ᶠ n in d, (hardShiftMask c B (arguments (k n)) = 1 ∧
      markedShell (k n) ∧ activeSample (k n) (z n) ∧ future (shifted c (k n) i (z n).1)) ∧
      (hardShiftMask c B (arguments (v n)) = 1 ∧
      markedShell (v n) ∧ activeSample (v n) (z n) ∧ future (shifted c (v n) i (z n).1)) := by
    filter_upwards [hplateau, hplateau', htPos, hz] with n hn hn' htn hzn
    have hmass : massShell (k n) := hn.2.1.1
    have hq := hardShiftMask_complement_cone c hB hb hmass (hn.1.trans_ne one_ne_zero)
    exact ⟨⟨hn.1, hn.2.1, hzn, hn.2.2.2 i _ hzn.1⟩,
      ⟨hn'.1, hn'.2.1, softMark_active_smul htn (future_total_of_massShell hmass) hq hzn,
        hn'.2.2.2 i _ hzn.1⟩⟩
  have hk : Tendsto (fun n => (a n)⁻¹ • k n) d (𝓝 (Fin.snoc p 0)) := by
    have hs : Tendsto (fun n => a n ^ 5 • w) d (𝓝 0) := by
      simpa only [zero_pow (by decide : 5 ≠ 0), zero_smul] using
        (ha₀.pow 5).smul (tendsto_const_nhds (x := w))
    have hsnoc : Tendsto (fun n => (Fin.snoc p (a n ^ 5 • w) : Shell 3)) d
        (𝓝 (Fin.snoc p 0 : Shell 3)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs
      | cast j => simp only [Fin.snoc_castSucc, tendsto_const_nhds]
    refine hsnoc.congr' ?_
    filter_upwards [haPos] with n hn
    simp only [k, softShiftShell, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  have hv : Tendsto (fun n => (a n)⁻¹ • v n) d (𝓝 (Fin.snoc p 0)) := by
    have hscaled := ht.smul hk
    rw [one_smul] at hscaled
    exact hscaled.congr fun n => smul_comm (t n) (a n)⁻¹ (k n)
  let A (n : ι) : ℂ := (softMarkRateOut c (a n) (k n) i (l 2) : ℂ)
  let D (n : ι) := softMarkRateIn c (a n) (k n) i l h (z n)
  let D' (n : ι) := softMarkRateIn c (a n) (v n) i l h (z n)
  let F (n : ι) : ℂ := ((Real.sqrt (t n) ^ 3)⁻¹ : ℝ)
  have hD := softMarkRate_in_tendsto c haPos hk hp i l h (hg.mono fun _ hn => hn.1.2)
  have hD' := softMarkRate_in_tendsto c haPos hv hp i l h (hg.mono fun _ hn => hn.2.2)
  have hF : Tendsto F d (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ => ((Real.sqrt r ^ 3)⁻¹ : ℝ)) 1 :=
      ((Real.continuous_sqrt.continuousAt.pow 3).inv₀ (by simp))
    simpa [F, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hcont.tendsto.comp ht)
  have hDiff : Tendsto (fun n => F n * D' n - D n) d (𝓝 0) := by
    simpa only [one_mul, sub_self] using (hF.mul hD').sub hD
  obtain ⟨u, hu⟩ := pair_has_restAngle p hp
  have hpn (j : Fin 2) : p j ≠ 0 := by
    rw [hu]
    exact (massShell_boostedRestPair _ hp u).1 j
  let δ := min ‖p 0‖ (min ‖p 1‖ ‖w‖)
  let R := ‖p 0‖ + ‖p 1‖ + ‖w‖
  have hδ : 0 < δ := lt_min (norm_pos_iff.mpr (hpn 0))
    (lt_min (norm_pos_iff.mpr (hpn 1)) (norm_pos_iff.mpr hw))
  have hR : 0 < R :=
    add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_pos_iff.mpr hw)
  have hpR (j : Fin 2) : ‖p j‖ ∈ Icc δ R := by
    fin_cases j
    · change ‖p 0‖ ∈ Icc δ R
      exact ⟨min_le_left _ _, by dsimp only [R]; linarith [norm_nonneg (p 1), norm_nonneg w]⟩
    · change ‖p 1‖ ∈ Icc δ R
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        by dsimp only [R]; linarith [norm_nonneg (p 0), norm_nonneg w]⟩
  have hwR : ‖w‖ ∈ Icc δ R :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨C, hC, hCout⟩ := softMarkRate_out_bound c hδ hR
  have hA : ∀ᶠ n in d, ‖A n‖ ≤ C := by
    filter_upwards [haPos, ha₀.eventually_lt_const zero_lt_one, hg] with n hn han hgn
    rw [show A n = (softMarkRateOut c (a n) (k n) i (l 2) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact hCout (a n) ⟨hn, han.le⟩ p hpR w hwR i (l 2) hgn.1.2.1.1 hgn.1.2.1.2.2.1
  have hProd : Tendsto (fun n => A n * (F n * D' n - D n)) d (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C * ‖F n * D' n - D n‖) ?_ ?_
    · filter_upwards [hA] with n hn
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    · simpa only [norm_zero, mul_zero] using hDiff.norm.const_mul C
  refine hProd.congr' ?_
  filter_upwards [hg, haPos, htPos] with n hn han htn
  have hm := hn.1.1.trans_ne one_ne_zero
  have hm' := hn.2.1.trans_ne one_ne_zero
  have hkM := hn.1.2.1.1
  have hvM := hn.2.2.1.1
  have hq := hardShiftMask_complement_cone c hB hb hkM hm
  have hscale := congrArg Complex.ofReal
    (softMarkRate_out_smul c (a n) htn (k n) (future_total_of_massShell hkM) hq i (l 2))
  rw [Complex.ofReal_mul] at hscale
  change A n * (F n * D' n - D n) =
    softMarkRate c B (a n) (v n) i l h (z n) - softMarkRate c B (a n) (k n) i l h (z n)
  rw [softMarkRate_factor c B han (v n) i l h (z n)
      ⟨hvM, hm', softMarkRate_massCap c hB hb hvM hm', hn.2.2.2⟩,
    softMarkRate_factor c B han (k n) i l h (z n)
      ⟨hkM, hm, softMarkRate_massCap c hB hb hkM hm, hn.1.2.2⟩,
    hn.1.1, hn.2.1, Complex.ofReal_one, one_mul, one_mul]
  change A n * (F n * D' n - D n) =
    (softMarkRateOut c (a n) (t n • k n) i (l 2) : ℂ) * D' n - A n * D n
  rw [hscale]
  change A n * (F n * D' n - D n) = F n * A n * D' n - A n * D n
  ring

end QG.Scalar.Scattering
