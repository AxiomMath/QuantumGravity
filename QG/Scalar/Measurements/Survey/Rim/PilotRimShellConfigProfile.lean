import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAxis

/-! Componentwise gradient control and support of the scheduled TT profile. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Set Metric Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- Physical gradient energy bounds every component of the Sobolev norm
used in the configuration estimate. -/
theorem rimShell_profile_gradient (q : TT) {K : ℝ} (hK : 0 ≤ K)
    (hE : (∑ k : Axis, flat (sliceD k (q,0)) (sliceD k (q,0))) ≤ 2*K^2) :
    (∑ k, ∑ i, ∑ j, lpNorm (partialD (q.val i j) k) 2 volume) ≤ 54*K := by
  let d (k i j : Axis) := testD k (q.val i j)
  let I (k i j : Axis) := ∫ x, (d k i j x)^2
  have hI₀ (k i j : Axis) : 0 ≤ I k i j := integral_nonneg fun _ => sq_nonneg _
  have hi (k i j : Axis) : Integrable (fun x => (d k i j x)^2) := by
    simp only [pow_two]
    change Integrable ((⇑(d k i j) : Function3) * ⇑(d k i j))
    exact ((d k i j).memLp 2).integrable_mul ((d k i j).memLp 2)
  have hRead (k : Axis) : flat (sliceD k (q,0)) (sliceD k (q,0)) = ∑ i, ∑ j, I k i j := by
    have he : (∫ x, ∑ i, ∑ j, (d k i j x)^2) = ∑ i, ∑ j, I k i j := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi k i j]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi k i j
    simpa [flat,sliceD,ttD,d,pow_two] using he
  simp_rw [hRead] at hE
  have hOne (k i j : Axis) : lpNorm (partialD (q.val i j) k) 2 volume ≤ 2*K := by
    have h := (Finset.single_le_sum (fun l _ => hI₀ k i l) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => hI₀ k l m)
        (Finset.mem_univ i)).trans ((Finset.single_le_sum
          (fun l _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => hI₀ l m n)
          (Finset.mem_univ k)).trans hE))
    have he : lpNorm (partialD (q.val i j) k) 2 volume ^ 2 = I k i j :=
      lpNorm_two_sq (d k i j).continuous.aestronglyMeasurable
    apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    exact h.trans (by nlinarith only [sq_nonneg K])
  calc
    _ ≤ ∑ _k : Axis, ∑ _i : Axis, ∑ _j : Axis, (2*K) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hOne k i j
    _ = _ := by simp; ring

/-- The scheduled support lies in the fixed compact annulus for all
launches with the specified margin. -/
theorem rimShell_profile_annulus {b ρ C : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ y : Space3, ‖y‖ ≤ b → b-‖y‖ ≤ C/(N:ℝ) →
      closedBall y (ρ/(N:ℝ)) ⊆ {x | ‖x‖ ∈ Icc (b/2) (3*b/2)} := by
  have hShrink : Tendsto (fun N : ℕ => (ρ+|C|)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (ρ+|C|)
  filter_upwards [eventually_gt_atTop (0:ℕ),hShrink.eventually_lt_const (half_pos hb)]
    with N hN hBound
  intro y hy hMargin x hx
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hx' : |‖x‖-‖y‖| ≤ ρ/(N:ℝ) :=
    (abs_norm_sub_norm_le x y).trans (by rwa [← dist_eq_norm] )
  have hr : ρ/(N:ℝ) ≤ (ρ+|C|)/(N:ℝ) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg C)) hN₀.le
  have hTotal : ρ/(N:ℝ)+C/(N:ℝ) ≤ (ρ+|C|)/(N:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (add_le_add (le_refl ρ) (le_abs_self C)) hN₀.le
  exact ⟨by linarith only [(abs_le.mp hx').1,hMargin,hTotal,hBound],
    by linarith only [(abs_le.mp hx').2,hy,hr,hBound]⟩

/-- The pointwise physical energy in the position slot is the squared
gradient used by the stationary Hessian. -/
theorem rimShell_profile_gradient_read (q : TT) (x : Space3) :
    tensorGradient q x = ∑ j : Axis, pilotRimDensity (sliceD j (q,0)) x := by
  have he (k : Axis) : pilotRimDensity (sliceD k (q,0)) x =
      ∑ i, ∑ j, partialD (q.val i j) k x ^ 2 := by
    simp [pilotRimDensity,sliceD,ttD,pow_two,testD,partialD]
  simp_rw [he]
  unfold tensorGradient gradientSquare
  calc
    _ = ∑ i : Axis, ∑ k : Axis, ∑ j : Axis, partialD (q.val i j) k x ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end QG.Scalar.Measurements.Stations
