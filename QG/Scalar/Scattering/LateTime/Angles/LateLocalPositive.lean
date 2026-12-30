import QG.Scalar.Scattering.LateTime.Angles.LateLocalScalar
import QG.Scalar.Scattering.LateTime.Angles.LateLocal

/-! Local polynomial secant bounds for scalar operations with a positive floor. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

variable {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X} {f : ℝ → X → ℝ}

private theorem lateLocalPositive_comp (h : LateLocal S f) (hf : LateFloor S f)
    (g : ℝ → ℝ)
    (hg : ∀ {T u v : ℝ}, 1 ≤ T → u ∈ Icc (2*T)⁻¹ T → v ∈ Icc (2*T)⁻¹ T →
      ‖g u‖ ≤ 4*T^2 ∧ ‖g u - g v‖ ≤ 4*T^2*‖u-v‖) :
    LateLocal S (fun η x => g (f η x)) := by
  obtain ⟨a, ha⟩ := h.grow
  obtain ⟨b, hb⟩ := hf.grow
  let n := max a b
  let m := n+n+n+2
  have hnm : n ≤ m := by dsimp [m]; omega
  refine ⟨m, ?_⟩
  filter_upwards [ha n (le_max_left _ _), hb n (le_max_right _ _),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with η hη hfη he x hx y hy
  let p := η^n
  let T := p⁻¹
  have hη₁ : η ≤ 1 := he.2.trans (by norm_num)
  have hp : 0 < p := pow_pos he.1 _
  have hp₁ : p ≤ 1 := pow_le_one₀ he.1.le hη₁
  have hT : 1 ≤ T := (one_le_inv₀ hp).2 hp₁
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hpT : T*p = 1 := inv_mul_cancel₀ hp.ne'
  have hη₂ : η^2 ≤ 1/4 := by
    calc
      η^2 ≤ (1/2 : ℝ)^2 := (sq_le_sq₀ he.1.le (by norm_num)).2 he.2
      _ = 1/4 := by norm_num
  have hpow : η^m = p^3 * η^2 := by simp only [m, p, pow_add]; ring
  have hδ : (2*T)⁻¹ = p/2 := by
    rw [mul_inv, show T⁻¹ = p from inv_inv p]
    ring
  have hclose : T * η^m ≤ p/2 := by
    calc
      T * η^m = (T*p) * p^2 * η^2 := by rw [hpow]; ring
      _ = p^2 * η^2 := by rw [hpT, one_mul]
      _ ≤ p^2 * (1/4) := mul_le_mul_of_nonneg_left hη₂ (sq_nonneg _)
      _ ≤ p/2 := by nlinarith [mul_le_mul_of_nonneg_left hp₁ hp.le]
  have hprice : 4*T^2*T ≤ (η^m)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos he.1 _)]
    calc
      4*T^2*T * η^m = 4*(T*p)^3*η^2 := by rw [hpow]; ring
      _ = 4*η^2 := by rw [hpT]; ring
      _ ≤ 1 := by linarith
  have hsec := hη x hx y (hy.trans (pow_le_pow_of_le_one he.1.le hη₁ hnm))
  have hfx := hfη x hx
  have hdiff : ‖f η x - f η y‖ ≤ p/2 :=
    hsec.diff.trans ((mul_le_mul_of_nonneg_left hy hT₀.le).trans hclose)
  have hside : f η x - f η y ≤ p/2 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hdiff)
  have hu : f η x ∈ Icc (2*T)⁻¹ T := ⟨by rw [hδ]; linarith,
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hsec.left)⟩
  have hv : f η y ∈ Icc (2*T)⁻¹ T := ⟨by rw [hδ]; linarith,
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hsec.right)⟩
  have hsize : 4*T^2 ≤ (η^m)⁻¹ :=
    (le_mul_of_one_le_right (by positivity) hT).trans hprice
  refine ⟨(hg hT hu hv).1.trans hsize, (hg hT hv hu).1.trans hsize, ?_⟩
  calc
    _ ≤ 4*T^2 * ‖f η x - f η y‖ := (hg hT hu hv).2
    _ ≤ 4*T^2 * (T * ‖x-y‖) := mul_le_mul_of_nonneg_left hsec.diff (by positivity)
    _ = (4*T^2*T) * ‖x-y‖ := by ring
    _ ≤ (η^m)⁻¹ * ‖x-y‖ := mul_le_mul_of_nonneg_right hprice (norm_nonneg _)

private theorem lateLocalPositive_box_price {T : ℝ} (hT : 1 ≤ T) : 2*T ≤ 4*T^2 := by
  have h := mul_le_mul_of_nonneg_right hT (zero_le_one.trans hT)
  nlinarith

theorem LateLocal.inv (h : LateLocal S f) (hf : LateFloor S f) :
    LateLocal S (fun η x => (f η x)⁻¹) := by
  apply lateLocalPositive_comp h hf (fun u => u⁻¹)
  intro T u v hT hu hv
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hδ : 0 < (2*T)⁻¹ := inv_pos.mpr (by positivity)
  have hu₀ := hδ.trans_le hu.1
  have hv₀ := hδ.trans_le hv.1
  have hb {w : ℝ} (hw : w ∈ Icc (2*T)⁻¹ T) : ‖w⁻¹‖ ≤ 2*T := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.trans_le hw.1).le)]
    simpa only [inv_inv] using inv_anti₀ hδ hw.1
  refine ⟨(hb hu).trans (lateLocalPositive_box_price hT), ?_⟩
  calc
    ‖u⁻¹ - v⁻¹‖ = ‖u⁻¹‖ * ‖v-u‖ * ‖v⁻¹‖ := by
      rw [inv_sub_inv' hu₀.ne' hv₀.ne', norm_mul, norm_mul]
    _ ≤ (2*T) * ‖v-u‖ * (2*T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hb hu) (norm_nonneg _)) (hb hv)
        (norm_nonneg _) (by positivity)
    _ = 4*T^2 * ‖u-v‖ := by rw [norm_sub_rev v u]; ring

theorem LateLocal.log (h : LateLocal S f) (hf : LateFloor S f) :
    LateLocal S (fun η x => Real.log (f η x)) := by
  apply lateLocalPositive_comp h hf Real.log
  intro T u v hT hu hv
  have hb := lateLocalPositive_box_price hT
  exact ⟨(late_log_box hT hu hv).1.trans hb,
    (late_log_box hT hu hv).2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

theorem LateLocal.sqrt (h : LateLocal S f) (hf : LateFloor S f) :
    LateLocal S (fun η x => Real.sqrt (f η x)) := by
  apply lateLocalPositive_comp h hf Real.sqrt
  intro T u v hT hu hv
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have htwo : 0 < 2*T := by positivity
  have hδ : 0 < (2*T)⁻¹ := inv_pos.mpr htwo
  have hδ₁ : (2*T)⁻¹ ≤ 1 := (inv_le_one₀ htwo).2 (by linarith)
  have hδ₂ : ((2*T)⁻¹)^2 ≤ (2*T)⁻¹ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hδ₁ hδ.le
  let a := Real.sqrt u
  let b := Real.sqrt v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haδ : (2*T)⁻¹ ≤ a := Real.le_sqrt_of_sq_le (hδ₂.trans hu.1)
  have haT : a ≤ T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hT₀.le, hu.2.trans ?_⟩
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hT hT₀.le
  have hden : 1 ≤ (a+b)*(2*T) := by
    rw [← inv_mul_cancel₀ htwo.ne']
    exact mul_le_mul_of_nonneg_right (haδ.trans (le_add_of_nonneg_right hb)) htwo.le
  have ha₂ : a^2 = u := Real.sq_sqrt (hδ.le.trans hu.1)
  have hb₂ : b^2 = v := Real.sq_sqrt (hδ.le.trans hv.1)
  have hfactor : (a-b)*(a+b) = u-v := by nlinarith
  have hnonneg : 0 ≤ a+b := add_nonneg ha hb
  have hprice := lateLocalPositive_box_price hT
  refine ⟨(Real.norm_of_nonneg ha).le.trans (haT.trans ((by linarith : T ≤ 2*T).trans hprice)), ?_⟩
  calc
    ‖a-b‖ ≤ ‖a-b‖ * ((a+b)*(2*T)) := le_mul_of_one_le_right (norm_nonneg _) hden
    _ = ‖u-v‖*(2*T) := by
      rw [← mul_assoc, ← Real.norm_of_nonneg hnonneg, ← norm_mul, hfactor]
    _ ≤ 4*T^2 * ‖u-v‖ := by
      rw [mul_comm ‖u-v‖]
      exact mul_le_mul_of_nonneg_right hprice (norm_nonneg _)

theorem LateLocal.sqrt_of_floor (h : LateLocal S f)
    (hf : LateFloor S (fun η x => Real.sqrt (f η x))) :
    LateLocal S (fun η x => Real.sqrt (f η x)) := by
  apply LateLocal.sqrt h
  obtain ⟨n, hn⟩ := hf
  refine ⟨n+n, ?_⟩
  filter_upwards [hn, Ioc_mem_nhdsGT one_pos] with η hfη he x hx
  have hp : 0 < η^n := pow_pos he.1 _
  have hl : η^n ≤ Real.sqrt (f η x) := hfη x hx
  have hpos := Real.sqrt_pos.mp (hp.trans_le hl)
  rw [pow_add, ← pow_two, ← Real.sq_sqrt hpos.le]
  exact (sq_le_sq₀ hp.le (Real.sqrt_nonneg _)).2 hl

end QG.Scalar.Scattering
