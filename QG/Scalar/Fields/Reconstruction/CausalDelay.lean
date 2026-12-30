import QG.ScalarModel.Causal
import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite polygon support with spare timelike room at the observation endpoint. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel QG.Scalar.Geometry.Gauge

private theorem metricPair_scale (M : Tensor) (r : ℝ) (u : Four) :
    metricPair M (r • u) (r • u) = r ^ 2 * metricPair M u u := by
  simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricPair_add_scaled (M : Tensor) (r : ℝ) (v w : Four) :
    metricPair M (v + r • w) (v + r • w) =
      metricPair M v v + r * (metricPair M v w + metricPair M w v) +
        r ^ 2 * metricPair M w w := by
  simp only [metricPair, ← coordinate_apply, map_add, map_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A controlled time delay makes the tangent of an approximate causal
edge causal. The assumptions are a negative mixed pairing with the vertical
time direction and a one-sided bound on metric change under the delay. -/
theorem metricPair_delay_le {g : Metric4} {t d e err κ C : ℝ} {x u : Space3}
    (he : 0 ≤ e) (hnear : metricPair (g (t,x)) (1,u) (1,u) ≤ err)
    (hcross : metricPair (g (t,x)) (1,u) (1,0) + metricPair (g (t,x)) (1,0) (1,u) ≤ -κ)
    (hvert : metricPair (g (t,x)) (1,0) (1,0) ≤ 0)
    (hshift : metricPair (g (t+d,x)) (1+e,u) (1+e,u) ≤
      metricPair (g (t,x)) (1+e,u) (1+e,u) + C * d) :
    metricPair (g (t+d,x)) (1+e,u) (1+e,u) ≤ err + C * d - κ * e := by
  have hp : ((1+e,u) : Four) = (1,u) + e • (1,0) := by simp
  calc
    _ ≤ _ := hshift
    _ ≤ _ := by
      rw [hp, metricPair_add_scaled]
      have hlin := mul_le_mul_of_nonneg_left hcross he
      have hquad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg e) hvert
      linarith

/-- A delayed affine edge has a smooth representative with exactly its two
time-shifted endpoints. -/
theorem causalPiece_delayed_affine {g : Metric4} {I : Set ℝ}
    {a b : ℝ} {x y : Space3} {delay speed : ℝ → ℝ} (hab : a < b)
    (hdiff : ContDiff ℝ 1 delay)
    (hder : ∀ t ∈ Icc a b, HasDerivAt delay (speed t) t)
    (htime : ∀ t ∈ Icc a b, t + delay t ∈ I)
    (hspeed : ∀ t ∈ Icc a b, 0 ≤ speed t)
    (hmetric : ∀ t ∈ Icc a b,
      let z := x + ((t-a)/(b-a)) • (y-x)
      let v := ((b-a)⁻¹ • (y-x))
      metricPair (g (t + delay t,z)) (1 + speed t,v) (1 + speed t,v) ≤ 0) :
    causalPiece g I (a + delay a,x) (b + delay b,y) := by
  let T (s : ℝ) := a + s * (b-a)
  let f (s : ℝ) : Four := (T s + delay (T s), x + s • (y-x))
  have hn : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hT : ContDiff ℝ 1 T := by dsimp [T]; fun_prop
  refine ⟨f, ?_, ?_, (hT.add (hdiff.comp hT)).prodMk ?_, ?_⟩
  · simp [f, T]
  · simp [f, T]
  · fun_prop
  · intro s hs
    have hTs : T s ∈ Icc a b := by
      refine ⟨?_, ?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.mpr hab.le))
      · have hmul := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hab.le)
        dsimp [T]
        linarith
    have hTd : HasDerivAt T (b-a) s := by
      simpa [T] using ((hasDerivAt_id s).mul_const (b-a)).const_add a
    have hfirst := hTd.fun_add ((hder _ hTs).comp s hTd)
    have hsecond : HasDerivAt (fun s : ℝ => x + s • (y-x)) (y-x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y-x)).const_add x
    have hF : HasDerivAt f ((b-a) • ((1 + speed (T s), (b-a)⁻¹ • (y-x)) : Four)) s := by
      have hm : (b-a) * (1 + speed (T s)) = (b-a) + speed (T s) * (b-a) := by ring
      simpa only [f, Function.comp_def, Prod.smul_mk, smul_eq_mul, hm, smul_smul,
        mul_inv_cancel₀ hn, one_smul] using
        hfirst.prodMk hsecond
    have hratio : (T s-a)/(b-a) = s := by dsimp [T]; field_simp; ring
    refine ⟨htime _ hTs, ?_, ?_⟩
    · rw [hF.deriv]
      exact mul_nonneg (sub_nonneg.mpr hab.le) (by linarith [hspeed _ hTs])
    · rw [hF.deriv, metricPair_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (by simpa only [hratio, f] using hmetric _ hTs)

/-- Arbitrarily accurate finite cone polygons suffice for exact Green support
when their observation endpoint has positive timelike room. The same delay
acts on every edge and is zero at the forcing endpoint. -/
theorem reaches_of_delayed_affine_polygons {g : Metric4} {I : Set ℝ} {K : Set Four}
    {a₀ b ρ κ C : ℝ} {y : Space3} {p : Four} (hρ : 0 < ρ)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hI : Icc a₀ (b+ρ) ⊆ I)
    (hroom : ∀ d ∈ Icc 0 ρ, Reaches g I (b+d,y) p)
    (hpolys : ∀ err > (0 : ℝ), ∃ a ∈ Icc a₀ b, ∃ n : ℕ, ∃ T : ℕ → ℝ, ∃ X : ℕ → Space3,
      T 0 = a ∧ T n = b ∧ X n = y ∧ (a,X 0) ∈ K ∧
      (∀ j ≤ n, T j ∈ Icc a b) ∧
      ∀ j < n, T j < T (j+1) ∧
        ∀ t ∈ Icc (T j) (T (j+1)),
          let x := X j + ((t-T j)/(T (j+1)-T j)) • (X (j+1)-X j)
          let u := (T (j+1)-T j)⁻¹ • (X (j+1)-X j)
          metricPair (g (t,x)) (1,u) (1,u) ≤ err ∧
          metricPair (g (t,x)) (1,u) (1,0) + metricPair (g (t,x)) (1,0) (1,u) ≤ -κ ∧
          metricPair (g (t,x)) (1,0) (1,0) ≤ 0 ∧
          ∀ d ∈ Icc 0 ρ, ∀ e ∈ Icc 0 1,
            metricPair (g (t+d,x)) (1+e,u) (1+e,u) ≤
              metricPair (g (t,x)) (1+e,u) (1+e,u) + C * d) :
    ∃ q ∈ K, Reaches g I q p := by
  let μ := 1 + C/κ
  have hμ : 0 < μ := by positivity
  let M := Real.exp (μ*(b-a₀))
  have hM : 0 < M := Real.exp_pos _
  let θ := min ρ μ⁻¹ / (2*M)
  have hθ : 0 < θ := div_pos (lt_min hρ (inv_pos.mpr hμ)) (by positivity)
  have hθM : θ * M = min ρ μ⁻¹ / 2 := by dsimp [θ]; field_simp
  obtain ⟨a, hab, n, T, X, hstart, hend, hX, hK, hmesh, hedges⟩ :=
    hpolys (κ * θ / 2) (by positivity)
  let delay (t : ℝ) := θ * (Real.exp (μ*(t-a)) - 1)
  let speed (t : ℝ) := θ * μ * Real.exp (μ*(t-a))
  have hE (t : ℝ) (ht : t ∈ Icc a b) : 1 ≤ Real.exp (μ*(t-a)) ∧ Real.exp (μ*(t-a)) ≤ M :=
    ⟨Real.one_le_exp_iff.mpr (mul_nonneg hμ.le (sub_nonneg.mpr ht.1)),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hab.1) hμ.le)⟩
  have hd (t : ℝ) (ht : t ∈ Icc a b) : delay t ∈ Icc 0 ρ := by
    refine ⟨mul_nonneg hθ.le (sub_nonneg.mpr (hE t ht).1), ?_⟩
    calc
      delay t ≤ θ * M := mul_le_mul_of_nonneg_left (by linarith [(hE t ht).2]) hθ.le
      _ = min ρ μ⁻¹ / 2 := hθM
      _ ≤ ρ := by linarith [min_le_left ρ μ⁻¹]
  have hv (t : ℝ) (ht : t ∈ Icc a b) : speed t ∈ Icc 0 1 := by
    refine ⟨by dsimp [speed]; positivity, ?_⟩
    calc
      speed t ≤ θ * μ * M := mul_le_mul_of_nonneg_left (hE t ht).2 (by positivity)
      _ = (θ * M) * μ := by ring
      _ ≤ μ⁻¹ * μ := by
        apply mul_le_mul_of_nonneg_right _ hμ.le
        rw [hθM]
        linarith [min_le_right ρ μ⁻¹, inv_pos.mpr hμ]
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  have hdiff : ContDiff ℝ 1 delay := by dsimp [delay]; fun_prop
  have hder (t : ℝ) : HasDerivAt delay (speed t) t := by
    have hlinear : HasDerivAt (fun t : ℝ => μ * (t-a)) μ t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul μ
    simpa [delay, speed, mul_left_comm, mul_comm, mul_assoc] using
      (hlinear.exp.sub_const 1).const_mul θ
  have hzero : delay a = 0 := by simp [delay]
  have hbudget (t : ℝ) (ht : t ∈ Icc a b) :
      κ * θ / 2 + C * delay t - κ * speed t ≤ 0 := by
    have hκμ : κ * μ = κ + C := by dsimp [μ]; field_simp
    have hprod : 0 ≤ κ * θ := by positivity
    have hlarge : κ * θ ≤ κ * θ * Real.exp (μ*(t-a)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hE t ht).1 hprod
    have hrem : C * θ ≥ 0 := mul_nonneg hC hθ.le
    dsimp [delay, speed]
    calc
      _ = κ * θ / 2 - C * θ - κ * θ * Real.exp (μ*(t-a)) := by
        have hh : κ * (θ * μ * Real.exp (μ*(t-a))) =
            (κ * μ) * θ * Real.exp (μ*(t-a)) := by ring
        rw [hh, hκμ]
        ring
      _ ≤ 0 := by linarith only [hrem, hprod, hlarge]
  let Z (j : ℕ) : Four := (T j + delay (T j), X j)
  have hpce (j : ℕ) (hj : j < n) : causalPiece g I (Z j) (Z (j+1)) := by
    obtain ⟨hinc, hcone⟩ := hedges j hj
    have hsub : Icc (T j) (T (j+1)) ⊆ Icc a b :=
      Icc_subset_Icc (hmesh j hj.le).1 (hmesh (j+1) hj).2
    apply causalPiece_delayed_affine hinc hdiff (fun t _ => hder t)
    · intro t ht
      have ht' := hsub ht
      have hd' := hd t ht'
      exact hI ⟨by linarith [hab.1, ht'.1, hd'.1], by linarith [ht'.2, hd'.2]⟩
    · exact fun t ht => (hv t (hsub ht)).1
    · intro t ht
      have ht' := hsub ht
      obtain ⟨hnear, hcross, hvert, hshift⟩ := hcone t ht
      exact (metricPair_delay_le (hv t ht').1 hnear hcross hvert
        (hshift _ (hd t ht') _ (hv t ht'))).trans (hbudget t ht')
  have hchain (m : ℕ) (hm : m ≤ n) : Reaches g I (Z 0) (Z m) := by
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact (ih (Nat.le_of_succ_le hm)).tail (hpce j hm)
  have h0 : Z 0 = (a,X 0) := by simp [Z, hstart, hzero]
  have hlast : Z n = (b+delay b,y) := by simp [Z, hend, hX]
  exact ⟨(a,X 0), hK,
    (h0 ▸ hchain n le_rfl).trans (hlast.symm ▸ hroom _ (hd b (right_mem_Icc.mpr hab.2)))⟩

end QG.Scalar.Fields
