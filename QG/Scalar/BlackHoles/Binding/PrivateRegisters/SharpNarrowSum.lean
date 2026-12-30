import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpNarrow

/-! Sum the narrow-transfer fixed-row estimates on the physical true cutoff. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition ContinuousLinearMap
open QG.Canonical.BindingRanges
open scoped Topology Classical

namespace QG.Scalar.Binding

open private fixedRow_kineticProjection_zero section_energy_sharp_scale from QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpFixedRows

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p}

private def sharpNarrow_excess (c : Constants) (p : Body.Calibration b) (ε u : ℝ) : Set ℝ :=
  {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u}

private theorem sharpNarrow_excess_measurable (ε u : ℝ) :
    MeasurableSet (sharpNarrow_excess c p ε u) :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem sharpNarrow_scale_monotone : Monotone scale := by
  intro i j h
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 4

private theorem sharpNarrow_eventually_lowRow {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hslack : (1 + η) * (1 + η) ≤ 1 + ε) (C : Compression M) :
    ∀ᶠ u : ℝ in atTop, ∀ m, scale m ≤ (1 + η) * u → ∀ v : x.H.E,
      x.F.energy.P (sharpNarrow_excess c p ε u) (C.fixed m v) = 0 := by
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp (eventually_section_energy_le p x hη)
  let a₀ := scale first
  let E₀ := (a₀ + 2) * a₀^5
  let u₀ := p.κ^(8/5:ℝ) * E₀^(3/5:ℝ)
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop u₀] with u hu hcut
  intro m hm v
  have ha : 0 ≤ scale m := by unfold scale; positivity
  by_cases hstart : M.first ≤ m
  · apply fixedRow_kineticProjection_zero C (sharpNarrow_excess_measurable ε u) _ v
    intro n copy hard g k σ hk hd
    change (1 + ε) * u < p.κ^(8/5:ℝ) * ((freeTotal c.hbar k).1 / c.mass)^(3/5:ℝ) at hd
    rw [fixed_energy_over_mass] at hd
    have hE : 0 ≤ Body.energy c k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    apply hd.not_ge
    by_cases hlate : first ≤ m
    · calc
        _ ≤ (1 + η) * scale m :=
          section_energy_sharp_scale ha hE hη.le hard (hfirst m hlate hk)
        _ ≤ (1 + η) * ((1 + η) * u) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ ≤ (1 + ε) * u := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hslack hu
    · have ha₀ : scale m ≤ a₀ := sharpNarrow_scale_monotone (le_of_not_ge hlate)
      have hE₀ : Body.energy c k ≤ E₀ :=
        (section_energy_finite_cap (M.large.le.trans hstart) hk).trans
          (mul_le_mul (add_le_add_left ha₀ 2) (pow_le_pow_left₀ ha ha₀ 5) (by positivity)
            (by linarith only [ha, ha₀]))
      have hprice : p.κ^(8/5:ℝ) * (Body.energy c k)^(3/5:ℝ) ≤ u₀ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE hE₀ (by norm_num))
          (Real.rpow_nonneg p.price.1.le _)
      exact (hprice.trans hcut).trans (le_mul_of_one_le_left hu (by linarith only [hε]))
  · rw [C.fixed_eq, C.rowBeforeStart _ (lt_of_not_ge hstart) false,
      C.rowBeforeStart _ (lt_of_not_ge hstart) true]
    simp

/-- The physical sharp kinetic ceiling on the fixed compression follows from
the assignment's narrow transfer, with no auxiliary graph-defect premise. -/
theorem sharp_fixedAllRows_physical_of_narrow {ε : ℝ} (hε : 0 < ε) (C : Compression M) :
    Tendsto (fun u : ℝ =>
      ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
        M.fixed * pullOp x.J (x.D.energy.P (Iic (c.mass*u)))‖) atTop (𝓝 0) := by
  let η := min (1 : ℝ) (ε / 3)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hηε : 3 * η ≤ ε := by
    have h := min_le_right (1 : ℝ) (ε / 3)
    linarith
  have hslack : (1 + η) * (1 + η) ≤ 1 + ε := by
    nlinarith only [hηε, mul_le_of_le_one_right hη.le (min_le_left (1 : ℝ) (ε / 3))]
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp (sharpNarrow_eventually_fixedRow hη C)
  let K (u : ℝ) := x.F.energy.P (sharpNarrow_excess c p ε u)
  let Q (u : ℝ) := pullOp x.J (x.D.energy.P (Iic (c.mass * u)))
  let w (m : ℕ) := 2 * (scale m)⁻¹
  have hw : Summable w :=
    ((Real.summable_nat_pow_inv (p := 4)).mpr (by decide)).mul_left _
  let tail (N : ℕ) := ∑' k : {k : ℕ // N ≤ k}, w k
  have hTail : Tendsto tail atTop (𝓝 0) := by
    convert (tendsto_tsum_compl_atTop_zero w).comp tendsto_finset_range using 1
    funext N
    let e : {k : ℕ // N ≤ k} ≃ {k : ℕ // k ∉ Finset.range N} :=
      Equiv.subtypeEquivRight (fun _ => by simp only [Finset.mem_range, not_lt])
    exact e.tsum_eq (fun k => w k)
  change Tendsto (fun u : ℝ => ‖K u * M.fixed * Q u‖) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop first).and
    ((tendsto_order.mp hTail).2 δ hδ)).exists
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (scale N)).and
      (sharpNarrow_eventually_lowRow hε hη hslack C)))
  refine ⟨U, fun u hu => ?_⟩
  obtain ⟨hu₀, huN, hlow⟩ := hU u hu
  have hsmallScale (k : ℕ) (hk : k < N) : scale k ≤ (1 + η) * u :=
    (sharpNarrow_scale_monotone hk.le).trans
      (huN.trans (le_mul_of_one_le_left hu₀ (by linarith only [hη])))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (opNorm_le_bound _ (tsum_nonneg (fun _ => by
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr (by unfold scale; positivity)))) (fun v => ?_)).trans_lt hsmall
  let s : Set ℕ := Ici N
  have hsupport : Function.support (fun k => K u (C.fixed k (Q u v))) ⊆ s := by
    intro k hk
    exact le_of_not_gt (fun hkN => hk (hlow k (hsmallScale k hkN) (Q u v)))
  have hsum : HasSum (fun k : s => K u (C.fixed k (Q u v))) (K u (M.fixed (Q u v))) :=
    (hasSum_subtype_iff_of_support_subset hsupport).mpr ((C.fixedSum (Q u v)).mapL (K u))
  apply hsum.norm_le_of_bounded ((hw.subtype s).hasSum.mul_right ‖v‖)
  intro k
  change ‖K u (C.fixed k (Q u v))‖ ≤ w k * ‖v‖
  by_cases hk : scale k ≤ (1 + η) * u
  · rw [hlow k hk, norm_zero]
    unfold w scale
    positivity
  · have hk' := hfirst k (hN.trans k.property) u hu₀ (lt_of_not_ge hk)
    exact ((fromSpectral x.F.energy).toEvents.contract (sharpNarrow_excess_measurable ε u) _).trans
      ((C.fixed k * Q u).le_of_opNorm_le hk' v)

end QG.Scalar.Binding
