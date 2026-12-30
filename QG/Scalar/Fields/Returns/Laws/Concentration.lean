import QG.Scalar.Fields.Returns.Laws.CountLimit

/-! The half-mean energy test in the many-particle regime. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {H : Hilbert}

theorem vacuum_power (x : Realized c) (j : ℝ) :
    Graph (x.F.energy.power j) x.o x.o := by
  rw [show x.o = x.F.o from x.Q.vacuum, charge_power]
  refine (graphCongr _ ((powerMeas j).comp measurable_fst) bbOne.1 ?_).mpr (graphOne _ _)
  filter_upwards [vacuum_charge_ae x.F] with p hp
  simp [hp, powerSymbol]

theorem scaling_vacuum (x : Realized c) {L : ℝ} (hL : 0 < L) : x.F.scaling L x.o = x.o := by
  rw [show x.o = x.F.o from x.Q.vacuum, Fock.o, x.F.scalingLaw L hL 0 zero_amplitude]
  congr 1
  ext
  simp [dilate]

theorem half_energy_projection (A : Spectrum H) {m δ : ℝ} (hm : 0 < m)
    {v : H.E} (hv : rms A v m δ) : ‖A.P (Set.Iic (m / 2)) v‖ < (2 / m) * δ := by
  obtain ⟨u,hu,hd⟩ := hv
  have hg := (shiftGraph A (-m) v u).mpr hu
  rw [neg_smul, ← sub_eq_add_neg] at hg
  have hδ : 0 < 2 / m := by positivity
  have hb : ∀ᵐ t ∂A.law v, ‖ind (Set.Iic (m / 2)) t‖ ≤ 2 / m * ‖((t + -m : ℝ) : ℂ)‖ := by
    apply ae_of_all
    intro t
    by_cases ht : t ≤ m / 2
    · simp only [ind, Set.indicator_of_mem (Set.mem_Iic.mpr ht), Pi.one_apply, norm_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith [neg_le_abs (t + -m)]
    · simp only [ind, Set.indicator_of_notMem (mt Set.mem_Iic.mp ht), norm_zero]
      positivity
  obtain ⟨z,hz,hz'⟩ := graphOfDomination (indBB measurableSet_Iic).1 (by fun_prop) hg hδ.le hb
  rw [← boundedInd A measurableSet_Iic, graphUnique (graphBounded A (indBB measurableSet_Iic) v) hz]
  exact hz'.trans_lt (mul_lt_mul_of_pos_left hd hδ)

theorem energy_concentration (v : ℕ → x.H.E) (hv : ∀ n, ‖v n‖ = 1)
    {m : ℝ} (hm : 0 < m) (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, rms x.D.energy (v n) m δ) :
    Tendsto (fun n => (x.C.charge.law (v n)).real {p | m / 2 < p.1}) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => ‖x.D.energy.P (Set.Iic (m / 2)) (v n)‖) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩
    have hp : 0 < 2 / m := by positivity
    filter_upwards [hr (ε / (2 / m)) (by positivity)] with n hn
    exact (half_energy_projection _ hm hn).trans_eq (mul_div_cancel₀ _ hp.ne')
  have hs := (ht.pow 2).const_sub 1
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  refine hs.congr fun n => ?_
  let := x.C.charge.finite (v n)
  have he : {p : Four | m / 2 < p.1} = (Prod.fst ⁻¹' Set.Iic (m / 2))ᶜ := by
    ext
    simp
  rw [he, measureReal_compl (measurable_fst measurableSet_Iic), lawMass, hv,
    one_pow, x.C.charge.mass _ _ (measurable_fst measurableSet_Iic),
    ← x.C.energy _ measurableSet_Iic]

theorem many_half_energy (w : Field x) (d : History) {r : Amp} {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hm : 0 < (meanCharge c r).1)
    (hb : ∀ n, |b n| = L n ^ (-1/4 : ℝ)) (hc : LargeCharge w d r L b x.o) :
    Tendsto (fun n => (exitLaw w d (L n) (b n)).real {p | (meanCharge c r).1 / 2 < p.1})
      atTop (𝓝 1) := by
  refine energy_concentration (x := x) (fun n => exitRun w d (L n) (b n) x.o)
    (fun _ => (LinearIsometryEquiv.norm_map _ _).trans (vacuum_norm x)) hm ?_
  intro δ hδ
  filter_upwards [hc δ hδ, hL.eventually (eventually_gt_atTop 0)] with n hn h
  have ha : L n * b n ^ 4 = 1 := by
    rw [← (show Even (4 : ℕ) by decide).pow_abs, hb, ← Real.rpow_mul_natCast h.le]
    rw [show (-1 / 4 : ℝ) * ↑(4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ h.ne']
  dsimp only at hn
  rw [ha, one_smul, one_mul, scaling_vacuum x h] at hn
  exact hn.1

end QG.Scalar.Fields
