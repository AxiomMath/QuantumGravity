import QG.Scalar.Geometry.MassVariation.ContinuationMass
import QG.Scalar.Geometry.Dirichlet.RateExpansion
import QG.Canonical.EnergyForm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Bounds for the parameter derivatives of the quadratic mass density. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration
open QG.Geometry.Hamiltonian

private theorem norm_iteratedDeriv_mul_le {f g : ℝ → ℝ} {t C D : ℝ}
    {k n : ℕ} (hkn : k ≤ n)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t)
    (hC : 0 ≤ C)
    (hF : ∀ i ≤ n, ‖iteratedDeriv i f t‖ ≤ C)
    (hG : ∀ i ≤ n, ‖iteratedDeriv i g t‖ ≤ D) :
    ‖iteratedDeriv k (fun s => f s * g s) t‖ ≤ (2 : ℝ)^k * C * D := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast hkn)) (hg.of_le (by exact_mod_cast hkn))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [norm_mul, Real.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hF i (hi'.trans hkn)) (Nat.cast_nonneg _))
        (hG (k-i) ((Nat.sub_le _ _).trans hkn)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num

/-- Differentiating the quadratic rate term through order two preserves
two spatial envelope factors. -/
theorem norm_iteratedDeriv_rate_product {f g h : ℝ → ℝ} {t C E : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) (hh : ContDiffAt ℝ 2 h t)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hF : ∀ i ≤ 2, ‖iteratedDeriv i f t‖ ≤ C)
    (hG : ∀ i ≤ 2, ‖iteratedDeriv i g t‖ ≤ E)
    (hH : ∀ i ≤ 2, ‖iteratedDeriv i h t‖ ≤ E)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedDeriv k (fun s => f s * g s * h s) t‖ ≤ (16 * C) * E^2 := by
  have hp (i : ℕ) (hi : i ≤ 2) : (2 : ℝ)^i ≤ 4 := by
    calc
      _ ≤ (2 : ℝ)^2 := pow_le_pow_right₀ (by norm_num) hi
      _ = 4 := by norm_num
  have hfg (i : ℕ) (hi : i ≤ 2) : ‖iteratedDeriv i (fun s => f s * g s) t‖ ≤ 4 * C * E :=
    (norm_iteratedDeriv_mul_le hi hf hg hC hF hG).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp i hi) hC) hE)
  refine (norm_iteratedDeriv_mul_le hk (hf.mul hg) hh (by positivity) hfg hH).trans ?_
  calc
    _ ≤ 4 * (4 * C * E) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp k hk) (by positivity)) hE
    _ = _ := by ring

private theorem aestronglyMeasurable_iteratedDeriv_mul {f g : ℝ → Space3 → ℝ}
    {t : ℝ} {k : ℕ}
    (hf : ∀ x, ContDiffAt ℝ k (f · x) t) (hg : ∀ x, ContDiffAt ℝ k (g · x) t)
    (hmf : ∀ i ≤ k, AEStronglyMeasurable (fun x => iteratedDeriv i (f · x) t) volume)
    (hmg : ∀ i ≤ k, AEStronglyMeasurable (fun x => iteratedDeriv i (g · x) t) volume) :
    AEStronglyMeasurable (fun x => iteratedDeriv k (fun s => f s x * g s x) t) volume := by
  simp_rw [iteratedDeriv_fun_mul (hf _) (hg _)]
  let term (i : ℕ) (x : Space3) :=
    (k.choose i : ℝ) * iteratedDeriv i (f · x) t * iteratedDeriv (k-i) (g · x) t
  have hs : AEStronglyMeasurable (∑ i ∈ Finset.range (k+1), term i) volume := by
    apply Finset.aestronglyMeasurable_sum
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ((hmf i hi').const_mul _).mul (hmg (k-i) (Nat.sub_le _ _))
  convert hs using 1
  funext x
  rw [Finset.sum_apply]

/-- A finite quadratic expansion of the mass density has dominated
first and second jets once the coefficients have bounded jets and all rate
jets have a common spatial L² envelope. -/
theorem dominatedMassRay_of_quadratic {ι : Type*} [Fintype ι]
    {F : ℝ → Space3 → ℝ} {C P Q : ι → ℝ → Space3 → ℝ} {r L : ℝ} {G : Space3 → ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hG : MemLp G 2 volume)
    (hrepr : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ x, F t x = ∑ i, C i t x * P i t x * Q i t x)
    (hs : ∀ i x, ContDiffOn ℝ 2 (C i · x) (Metric.ball (0 : ℝ) r) ∧
      ContDiffOn ℝ 2 (P i · x) (Metric.ball (0 : ℝ) r) ∧
      ContDiffOn ℝ 2 (Q i · x) (Metric.ball (0 : ℝ) r))
    (hm : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (C i · x) t) volume ∧
      AEStronglyMeasurable (fun x => iteratedDeriv k (P i · x) t) volume ∧
      AEStronglyMeasurable (fun x => iteratedDeriv k (Q i · x) t) volume)
    (hb : ∀ᵐ x ∂volume, 0 ≤ G x ∧ ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i k, k ≤ 2 →
      ‖iteratedDeriv k (C i · x) t‖ ≤ L ∧ ‖iteratedDeriv k (P i · x) t‖ ≤ G x ∧
      ‖iteratedDeriv k (Q i · x) t‖ ≤ G x) :
    DominatedMassRay F := by
  let U := Metric.ball (0 : ℝ) r
  let R (i : ι) (s : ℝ) (x : Space3) := C i s x * P i s x * Q i s x
  let M : ℝ := Fintype.card ι * (16 * L)
  have hU : IsOpen U := Metric.isOpen_ball
  have hR (i : ι) (x : Space3) : ContDiffOn ℝ 2 (R i · x) U :=
    ((hs i x).1.mul (hs i x).2.1).mul (hs i x).2.2
  have hd (t : ℝ) (ht : t ∈ U) (k : ℕ) (hk : k ≤ 2) (x : Space3) :
      iteratedDeriv k (F · x) t = ∑ i, iteratedDeriv k (R i · x) t := by
    have he : (F · x) =ᶠ[𝓝 t] fun s => ∑ i, R i s x :=
      mem_of_superset (hU.mem_nhds ht) (fun s hs' => hrepr s hs' x)
    rw [he.iteratedDeriv_eq k]
    exact iteratedDeriv_fun_sum fun i _ =>
      ((hR i x).contDiffAt (hU.mem_nhds ht)).of_le (by exact_mod_cast hk)
  have hmeas (t : ℝ) (ht : t ∈ U) (k : ℕ) (hk : k ≤ 2) :
      AEStronglyMeasurable (fun x => iteratedDeriv k (F · x) t) volume := by
    simp_rw [hd t ht k hk]
    let term (i : ι) (x : Space3) := iteratedDeriv k (R i · x) t
    have hterm (i : ι) : AEStronglyMeasurable (term i) volume := by
      have hC (x : Space3) : ContDiffAt ℝ k (C i · x) t :=
        ((hs i x).1.contDiffAt (hU.mem_nhds ht)).of_le (by exact_mod_cast hk)
      have hP (x : Space3) : ContDiffAt ℝ k (P i · x) t :=
        ((hs i x).2.1.contDiffAt (hU.mem_nhds ht)).of_le (by exact_mod_cast hk)
      have hQ (x : Space3) : ContDiffAt ℝ k (Q i · x) t :=
        ((hs i x).2.2.contDiffAt (hU.mem_nhds ht)).of_le (by exact_mod_cast hk)
      apply aestronglyMeasurable_iteratedDeriv_mul (f := fun s x => C i s x * P i s x)
        (g := Q i) (fun x => (hC x).mul (hP x)) hQ _ (fun j hj => (hm t ht i j (hj.trans hk)).2.2)
      intro j hj
      exact aestronglyMeasurable_iteratedDeriv_mul
        (fun x => (hC x).of_le (by exact_mod_cast hj)) (fun x => (hP x).of_le (by exact_mod_cast hj))
        (fun l hl => (hm t ht i l (hl.trans (hj.trans hk))).1)
        (fun l hl => (hm t ht i l (hl.trans (hj.trans hk))).2.1)
    have hsum := Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hterm i
    convert hsum using 1
    funext x
    rw [Finset.sum_apply]
  refine ⟨r, hr, fun x => M * G x^2,
    ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG).const_mul M, ?_, ?_⟩
  · intro t ht
    have h₁ := hmeas t ht 1 (by decide)
    have h₂ := hmeas t ht 2 (by decide)
    simp only [iteratedDeriv_one] at h₁
    simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ] at h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [hb] with x hx
  have hdom (t : ℝ) (ht : t ∈ U) (k : ℕ) (hk : k ≤ 2) :
      ‖iteratedDeriv k (F · x) t‖ ≤ M * G x ^ 2 := by
    rw [hd t ht k hk]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : ι, (16 * L) * G x^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact norm_iteratedDeriv_rate_product
          ((hs i x).1.contDiffAt (hU.mem_nhds ht)) ((hs i x).2.1.contDiffAt (hU.mem_nhds ht))
          ((hs i x).2.2.contDiffAt (hU.mem_nhds ht)) hL hx.1
          (fun k hk => (hx.2 t ht i k hk).1) (fun k hk => (hx.2 t ht i k hk).2.1)
          (fun k hk => (hx.2 t ht i k hk).2.2) hk
      _ = _ := by simp only [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  refine ⟨(ContDiffOn.sum fun i _ => hR i x).congr (fun t ht => hrepr t ht x), ?_⟩
  intro t ht
  have h₁ := hdom t ht 1 (by decide)
  have h₂ := hdom t ht 2 (by decide)
  simp only [iteratedDeriv_one] at h₁
  simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ] at h₂
  exact ⟨h₁, h₂⟩

/-- The actual canonical mass integrand is a finite quadratic form in
first spatial derivative and momentum entries. -/
theorem massDensity_eq_rate_sum {y : Amp} {a : Aux} (hy : SmoothEnergy y)
    (ha : Energy.Stationary units y 0 a) (x : Space3) :
    massDensity y a x =
      ∑ i, ∑ j, rateEntry units (baseDensityValues units y a x) i j *
        (baseDensityRates units y a x).entry i * (baseDensityRates units y a x).entry j := by
  have he := Energy.density_eq_first (Energy.regularPoint_of_stationary ha hy) (r := 0) x
  rw [Energy.source_off units y 0 a x rfl, add_zero] at he
  have hd : Energy.density units y 0 a x = massDensity y a x := by
    simp only [Energy.density, massDensity, Energy.multipliers,
      Energy.source_off units y 0 a x rfl, add_zero]
  rw [← hd, he, firstDensity_eq_ratePair, densityRatePair_expand]
  rfl

def massRayCoefficient (y : Amp) (solve : Amp → Aux) (v : Amp) (i j : RateIndex)
    (t : ℝ) (x : Space3) : ℝ :=
  let p := packet y v t
  rateEntry units (baseDensityValues units p (solve p) x) i j

def massRayRate (y : Amp) (solve : Amp → Aux) (v : Amp) (i : RateIndex)
    (t : ℝ) (x : Space3) : ℝ :=
  let p := packet y v t
  (baseDensityRates units p (solve p) x).entry i

/-- The actual action-density derivative bound follows from the rate
envelope and coefficient estimates on the selected stationary ray. -/
theorem dominatedMassRay_of_canonical_rates {y v : Amp} {solve : Amp → Aux}
    {r L : ℝ} {G : Space3 → ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hG : MemLp G 2 volume)
    (hs : ∀ t ∈ Metric.ball (0 : ℝ) r,
      SmoothEnergy (packet y v t) ∧ Energy.Stationary units (packet y v t) 0 (solve (packet y v t)))
    (hcoeff : ∀ i j x, ContDiffOn ℝ 2 (massRayCoefficient y solve v i j · x) (Metric.ball (0 : ℝ) r))
    (hrate : ∀ i x, ContDiffOn ℝ 2 (massRayRate y solve v i · x) (Metric.ball (0 : ℝ) r))
    (hmcoeff : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i j k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (massRayCoefficient y solve v i j · x) t) volume)
    (hmrate : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (massRayRate y solve v i · x) t) volume)
    (hbcoeff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i j k, k ≤ 2 →
      ‖iteratedDeriv k (massRayCoefficient y solve v i j · x) t‖ ≤ L)
    (hbrate : ∀ᵐ x ∂volume, 0 ≤ G x ∧ ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ i k, k ≤ 2 →
      ‖iteratedDeriv k (massRayRate y solve v i · x) t‖ ≤ G x) :
    DominatedMassRay (massRayDensity y solve v) := by
  apply dominatedMassRay_of_quadratic (ι := RateIndex × RateIndex)
    (C := fun i => massRayCoefficient y solve v i.1 i.2)
    (P := fun i => massRayRate y solve v i.1)
    (Q := fun i => massRayRate y solve v i.2) hr hL hG
  · intro t ht x
    rw [Fintype.sum_prod_type]
    exact massDensity_eq_rate_sum (hs t ht).1 (hs t ht).2 x
  · exact fun i x => ⟨hcoeff i.1 i.2 x, hrate i.1 x, hrate i.2 x⟩
  · exact fun t ht i k hk => ⟨hmcoeff t ht i.1 i.2 k hk, hmrate t ht i.1 k hk, hmrate t ht i.2 k hk⟩
  · filter_upwards [hbcoeff, hbrate] with x hc hh
    exact ⟨hh.1, fun t ht i k hk => ⟨hc t ht i.1 i.2 k hk, hh.2 t ht i.1 k hk, hh.2 t ht i.2 k hk⟩⟩


end QG.Scalar.Geometry.Dirichlet
