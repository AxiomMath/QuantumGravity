import QG.Scalar.Scattering.Radial.RadialHardChart
import QG.Scalar.Scattering.Radial.RadialChartDerivative

/-! Uniform first log-mass jets for physical Cartesian shells and their density. -/

noncomputable section
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private RadialChart radialShell restLegDomain contDiff_chartEnergy
  contDiffAt_radialShell contDiff_chartHalfDensity from QG.Scalar.Scattering.Radial.RadialHardChart

private theorem late_shell_energy_sq (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    (momentumAt ϑ v y).1 ^ 2 = ‖v‖ ^ 2 + massAt ϑ y ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem late_shell_leg_norm (ϑ : Cutoff) (v : Space3) {n : ℕ}
    (q : Shell n) (y : ℝ) (i : Fin n) :
    ‖shellAt q (massAt ϑ y) (momentumAt ϑ v y) i‖ =
      (momentumAt ϑ v y).1 * ‖q i‖ + ⟪v, q i⟫_ℝ := by
  have hm := massAt_pos ϑ y
  have h := congrArg Prod.fst
    (nullVec_shellAt q hm.le (momentumAt ϑ v y) (momentumAt_future ϑ v y) i)
  change ‖shellAt q (massAt ϑ y) (momentumAt ϑ v y) i‖ =
    (boostTo (momentumAt ϑ v y) (massAt ϑ y • nullVec (q i))).1 at h
  rw [h]
  simp only [boostTo, invariantMass_momentumAt, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, nullVec, real_inner_smul_right]
  change ((momentumAt ϑ v y).1 * (massAt ϑ y * ‖q i‖) +
    massAt ϑ y * ⟪v, q i⟫_ℝ) / massAt ϑ y = _
  field_simp [hm.ne']

private theorem late_shell_sqrt_deriv {g : ℝ → ℝ} {a y : ℝ} (hg : HasDerivAt g a y)
    (hp : 0 < g y) (ha : 0 ≤ a) (hb : a ≤ 2 * g y) :
    ‖deriv (fun z => Real.sqrt (g z)) y‖ ≤ Real.sqrt (g y) := by
  have hd : 0 < 2 * Real.sqrt (g y) := mul_pos two_pos (Real.sqrt_pos.2 hp)
  rw [(hg.sqrt hp.ne').deriv, Real.norm_of_nonneg (div_nonneg ha hd.le)]
  apply (div_le_iff₀ hd).2
  nlinarith only [hb, Real.sq_sqrt hp.le]

private theorem late_shell_mul_deriv {f g : ℝ → ℝ} {y A B : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (hf₀ : 0 ≤ f y) (hg₀ : 0 ≤ g y) (hf' : ‖deriv f y‖ ≤ A * f y)
    (hg' : ‖deriv g y‖ ≤ B * g y) :
    ‖deriv (fun z => f z * g z) y‖ ≤ (A + B) * (f y * g y) := by
  change ‖deriv (f * g) y‖ ≤ _
  rw [(hf.hasDerivAt.mul hg.hasDerivAt).deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hf₀, Real.norm_of_nonneg hg₀]
  calc
    _ ≤ (A * f y) * g y + f y * (B * g y) :=
      add_le_add (mul_le_mul_of_nonneg_right hf' hg₀) (mul_le_mul_of_nonneg_left hg' hf₀)
    _ = _ := by ring

private theorem late_shell_prod_deriv {n : ℕ} {F : Fin n → ℝ → ℝ} {y : ℝ}
    (hd : ∀ i, DifferentiableAt ℝ (F i) y) (h₀ : ∀ i, 0 ≤ F i y)
    (h' : ∀ i, ‖deriv (F i) y‖ ≤ F i y) :
    ‖deriv (fun z => ∏ i, F i z) y‖ ≤ (n : ℝ) * ∏ i, F i y := by
  rw [deriv_fun_finsetProd (fun i _ => hd i)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ∏ j, F j y := by
      refine Finset.sum_le_sum fun i hi => ?_
      let S := Finset.univ.erase i
      have hS : 0 ≤ ∏ j ∈ S, F j y := Finset.prod_nonneg fun j _ => h₀ j
      change ‖(∏ j ∈ S, F j y) * deriv (F i) y‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hS]
      exact (mul_le_mul_of_nonneg_left (h' i) hS).trans_eq
        (Finset.prod_erase_mul _ _ hi)
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 600000 in
/-- The log-mass chart and its physical Cartesian density have uniformly bounded
first jets below unit total energy, without a positive lower mass cutoff. -/
theorem late_shell_jet (c : Constants) (ϑ : Cutoff) (n : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (v : Space3) (q : Shell n), total q = (1, 0) → (∀ i, q i ≠ 0) →
      let P := fun y => momentumAt ϑ v y
      let U := fun y => shellAt q (massAt ϑ y) (P y)
      let J := fun y => halfDensity n (massAt ϑ y) (P y).1 * jac c (U y)
      ContDiff ℝ 1 P ∧ ContDiff ℝ 1 U ∧ ContDiff ℝ 1 J ∧ (∀ y i, U y i ≠ 0) ∧
        ∀ y, (P y).1 ≤ 1 → ‖deriv P y‖ ≤ C ∧ ‖deriv U y‖ ≤ C ∧
          ‖J y‖ ≤ C ∧ ‖deriv J y‖ ≤ C ∧ ∀ i, ‖U y i‖ ≤ 2 * ‖q i‖ := by
  let K : ℝ := (2 * Real.pi)^4
  let κ : ℝ := (2 * Real.pi)^3 * 2 / c.hbar^3
  let B : ℝ := Real.sqrt (1 / K) * Real.sqrt (2 * κ)^n
  let k : ℕ := n - 2
  let a : ℝ := (k : ℝ) + 1 + n
  let C : ℝ := 2 + B + a * B
  have hK : 0 < K := by dsimp only [K]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity [c.quantum, Real.pi_pos]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hC₂ : 2 ≤ C := by dsimp only [C]; linarith only [hB, mul_nonneg ha hB]
  have hCB : B ≤ C := by dsimp only [C]; linarith only [mul_nonneg ha hB]
  have hCa : a * B ≤ C := by dsimp only [C]; linarith only [hB]
  refine ⟨C, by linarith only [hC₂], ?_⟩
  intro v q hq hq₀
  dsimp only
  let m := massAt ϑ
  let E (y : ℝ) := (momentumAt ϑ v y).1
  let U (y : ℝ) := shellAt q (m y) (momentumAt ϑ v y)
  let A (y : ℝ) := m y ^ k
  let G (y : ℝ) := m y ^ 2 / (K * E y)
  let H (y : ℝ) := Real.sqrt (G y)
  let F (i : Fin n) (y : ℝ) := Real.sqrt (κ * (E y * ‖q i‖ + ⟪v, q i⟫_ℝ))
  let Z (y : ℝ) := ∏ i, F i y
  have hJac (y : ℝ) : jac c (U y) = Z y := by
    unfold jac Z
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [F, κ]
    rw [late_shell_leg_norm ϑ v q y i]
    change Real.sqrt ((2 * Real.pi)^3 * 2 * (E y * ‖q i‖ + ⟪v, q i⟫_ℝ) /
      c.hbar^3) = _
    congr 1
    ring
  have hJ : (fun y => halfDensity n (m y) (E y) * jac c (U y)) =
      fun y => (A y * H y) * Z y := by
    funext y
    rw [hJac y]
    rfl
  have hm (y : ℝ) : 0 < m y := massAt_pos ϑ y
  have hv (y : ℝ) : ‖v‖ < E y := momentumAt_future ϑ v y
  have hE (y : ℝ) : 0 < E y := (norm_nonneg v).trans_lt (hv y)
  have hEsq (y : ℝ) : E y ^ 2 = ‖v‖ ^ 2 + m y ^ 2 := late_shell_energy_sq ϑ v y
  have hmlE (y : ℝ) : m y ≤ E y :=
    (sq_le_sq₀ (hm y).le (hE y).le).mp (by
      rw [hEsq]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have henergy_le (y : ℝ) : m y ^ 2 / E y ≤ E y := by
    apply (div_le_iff₀ (hE y)).2
    nlinarith only [hEsq y, sq_nonneg ‖v‖]
  have hlen (y : ℝ) (i : Fin n) :
      ‖U y i‖ = E y * ‖q i‖ + ⟪v, q i⟫_ℝ := late_shell_leg_norm ϑ v q y i
  have hlo (y : ℝ) (i : Fin n) :
      (E y - ‖v‖) * ‖q i‖ ≤ ‖U y i‖ := by
    rw [hlen]
    linarith only [neg_le_of_abs_le (abs_real_inner_le_norm v (q i))]
  have hUpos (y : ℝ) (i : Fin n) : 0 < ‖U y i‖ :=
    (mul_pos (sub_pos.mpr (hv y)) (norm_pos_iff.mpr (hq₀ i))).trans_le (hlo y i)
  have hqle (i : Fin n) : ‖q i‖ ≤ 1 := by
    have hsum : ∑ j, ‖q j‖ = 1 := by
      simpa only [total, Prod.fst_sum, nullVec] using congrArg Prod.fst hq
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (q j)) (Finset.mem_univ i)
  let g (y : ℝ) : RadialChart n := ((v, q), y)
  have hg : ContDiff ℝ 1 g := by dsimp only [g]; fun_prop
  have hcE : ContDiff ℝ 1 E := by
    let Echart (z : RadialChart n) := (momentumAt ϑ z.1.1 z.2).1
    have hc : ContDiff ℝ 1 Echart := (contDiff_chartEnergy ϑ).of_le (by simp)
    change ContDiff ℝ 1 (Echart ∘ g)
    exact hc.comp hg
  have hcP : ContDiff ℝ 1 (momentumAt ϑ v) := hcE.prodMk contDiff_const
  have hcU : ContDiff ℝ 1 U := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have hz : g y ∈ restLegDomain n := hq₀
    have hc : ContDiffAt ℝ 1 (radialShell ϑ) (g y) :=
      (contDiffAt_radialShell ϑ hz).of_le (by simp)
    change ContDiffAt ℝ 1 (radialShell ϑ ∘ g) y
    exact hc.comp y hg.contDiffAt
  have hcHalf : ContDiff ℝ 1 (fun y => halfDensity n (m y) (E y)) := by
    let Hchart (z : RadialChart n) :=
      halfDensity n (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1
    have hc : ContDiff ℝ 1 Hchart := (contDiff_chartHalfDensity ϑ n).of_le (by simp)
    change ContDiff ℝ 1 (Hchart ∘ g)
    exact hc.comp hg
  have hcF (i : Fin n) : ContDiff ℝ 1 (F i) := by
    refine (contDiff_const.mul ((hcE.mul contDiff_const).add contDiff_const)).sqrt fun y => ?_
    exact (mul_pos hκ (by rw [← hlen]; exact hUpos y i)).ne'
  have hcZ : ContDiff ℝ 1 Z := contDiff_prod fun i _ => hcF i
  have hcJ : ContDiff ℝ 1 (fun y => halfDensity n (m y) (E y) * jac c (U y)) := by
    simpa only [hJac] using hcHalf.mul hcZ
  refine ⟨hcP, hcU, hcJ, fun y i => norm_pos_iff.mp (hUpos y i), ?_⟩
  intro y hy
  change E y ≤ 1 at hy
  have hdy : HasDerivAt E (m y ^ 2 / E y) y := hasDerivAt_momentumAt_energy ϑ v y
  have hmy : HasDerivAt m (m y) y := (Real.hasDerivAt_exp y).const_mul ϑ.massUnit
  have hdP : ‖deriv (momentumAt ϑ v) y‖ ≤ 2 := by
    have hd : HasDerivAt (momentumAt ϑ v) (m y ^ 2 / E y, 0) y :=
      hdy.prodMk (hasDerivAt_const y v)
    rw [hd.deriv, Prod.norm_def]
    change max ‖m y ^ 2 / E y‖ ‖(0 : Space3)‖ ≤ 2
    have hnonneg := div_nonneg (sq_nonneg (m y)) (hE y).le
    rw [norm_zero, Real.norm_of_nonneg hnonneg, max_eq_left hnonneg]
    exact (henergy_le y).trans (hy.trans (by norm_num))
  have hdU : ‖deriv U y‖ ≤ 2 := by
    rw [deriv_pi (fun i => (hasDerivAt_shellAt_radial ϑ v q i y).differentiableAt)]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    exact (norm_deriv_shellAt_radial_le ϑ v q i y).trans
      (by nlinarith only [mul_le_mul ((hmlE y).trans hy) (hqle i) (norm_nonneg _) zero_le_one])
  have hUle (i : Fin n) : ‖U y i‖ ≤ 2 * ‖q i‖ := by
    rw [hlen]
    have h := mul_le_mul_of_nonneg_right hy (norm_nonneg (q i))
    have h' := mul_le_mul_of_nonneg_right ((hv y).le.trans hy) (norm_nonneg (q i))
    linarith only [h, h', real_inner_le_norm v (q i)]
  -- The log derivative of each leg length is bounded by twice its length.
  have hFderiv (i : Fin n) : ‖deriv (F i) y‖ ≤ F i y := by
    have hd := ((hdy.mul_const ‖q i‖).add_const ⟪v, q i⟫_ℝ).const_mul κ
    have hratio : m y ^ 2 / E y ≤ 2 * (E y - ‖v‖) := by
      apply (div_le_iff₀ (hE y)).2
      nlinarith only [hEsq y, sq_nonneg (E y - ‖v‖)]
    have hpos : 0 < κ * (E y * ‖q i‖ + ⟪v, q i⟫_ℝ) := by
      rw [← hlen]
      exact mul_pos hκ (hUpos y i)
    refine late_shell_sqrt_deriv hd hpos (by positivity [hE y]) ?_
    rw [← hlen]
    calc
      _ ≤ κ * (2 * (E y - ‖v‖) * ‖q i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)) hκ.le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hlo y i) (mul_nonneg two_pos.le hκ.le)
        linarith only [h]
  have hFle (i : Fin n) : F i y ≤ Real.sqrt (2 * κ) := by
    apply Real.sqrt_le_sqrt
    rw [← hlen]
    have hi : ‖U y i‖ ≤ 2 := (hUle i).trans (by linarith only [hqle i])
    linarith only [mul_le_mul_of_nonneg_left hi hκ.le]
  have hZ₀ : 0 ≤ Z y := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hZle : Z y ≤ Real.sqrt (2 * κ)^n := by
    calc
      _ ≤ ∏ _i : Fin n, Real.sqrt (2 * κ) :=
        Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => hFle i
      _ = _ := by simp
  have hZd : ‖deriv Z y‖ ≤ (n : ℝ) * Z y :=
    late_shell_prod_deriv (fun i => (hcF i).differentiable (by simp) y)
      (fun _ => Real.sqrt_nonneg _) hFderiv
  have hAd : HasDerivAt A ((k : ℝ) * A y) y := by
    have hd := hmy.pow k
    convert hd using 1
    dsimp only [A]
    cases k with
    | zero => simp
    | succ l => simp [pow_succ, mul_assoc]
  have hA₀ : 0 ≤ A y := pow_nonneg (hm y).le _
  have hAle : A y ≤ 1 := pow_le_one₀ (hm y).le ((hmlE y).trans hy)
  have hGpos : 0 < G y := by dsimp only [G]; positivity [hm y, hE y]
  have hGd : HasDerivAt G (G y * (2 - m y ^ 2 / E y ^ 2)) y := by
    have hd := (hmy.pow 2).div (hdy.const_mul K) (mul_pos hK (hE y)).ne'
    convert hd using 1
    change m y ^ 2 / (K * E y) * (2 - m y ^ 2 / E y ^ 2) =
      (2 * m y ^ (2 - 1 : ℕ) * m y * (K * E y) -
        m y ^ 2 * (K * (m y ^ 2 / E y))) / (K * E y) ^ 2
    norm_num
    field_simp [hK.ne', (hE y).ne']
  have hratio₀ : 0 ≤ m y ^ 2 / E y ^ 2 := by positivity
  have hratio₁ : m y ^ 2 / E y ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos (hE y))).2
    nlinarith only [hEsq y, sq_nonneg ‖v‖]
  have hHd : ‖deriv H y‖ ≤ H y :=
    late_shell_sqrt_deriv hGd hGpos
      (mul_nonneg hGpos.le (by linarith only [hratio₁]))
      (by linarith only [mul_nonneg hGpos.le hratio₀])
  have hHle : H y ≤ Real.sqrt (1 / K) := by
    apply Real.sqrt_le_sqrt
    change m y ^ 2 / (K * E y) ≤ 1 / K
    rw [mul_comm K, ← div_div]
    exact div_le_div_of_nonneg_right ((henergy_le y).trans hy) hK.le
  have hH₀ : 0 ≤ H y := Real.sqrt_nonneg _
  have hHdiff : DifferentiableAt ℝ H y := (hGd.sqrt hGpos.ne').differentiableAt
  have hAHd : ‖deriv (fun z => A z * H z) y‖ ≤ ((k : ℝ) + 1) * (A y * H y) :=
    late_shell_mul_deriv hAd.differentiableAt hHdiff hA₀ hH₀
      (by rw [hAd.deriv, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hA₀)])
      (by simpa only [one_mul] using hHd)
  have hJ₀ : 0 ≤ (A y * H y) * Z y := mul_nonneg (mul_nonneg hA₀ hH₀) hZ₀
  have hJB : (A y * H y) * Z y ≤ B := by
    dsimp only [B]
    simpa only [one_mul] using
      mul_le_mul (mul_le_mul hAle hHle hH₀ zero_le_one) hZle hZ₀ (by positivity)
  have hJd : ‖deriv (fun z => (A z * H z) * Z z) y‖ ≤ a * ((A y * H y) * Z y) :=
    late_shell_mul_deriv (hAd.differentiableAt.mul hHdiff) (hcZ.differentiable (by simp) y)
      (mul_nonneg hA₀ hH₀) hZ₀ hAHd hZd
  refine ⟨hdP.trans hC₂, hdU.trans hC₂, ?_, ?_, hUle⟩
  · rw [show halfDensity n (m y) (E y) * jac c (U y) = (A y * H y) * Z y from congrFun hJ y,
      Real.norm_of_nonneg hJ₀]
    exact hJB.trans hCB
  · rw [hJ]
    exact hJd.trans ((mul_le_mul_of_nonneg_left hJB ha).trans hCa)

end QG.Scalar.Scattering
