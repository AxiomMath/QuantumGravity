import QG.Oscillator.Sites
import QG.Oscillator.Measurable
import QG.Oscillator.WallDifference
import QG.Oscillator.CoefficientScale

/-! The actual walled family on fixed Lebesgue coordinates. The raw
resolvent is norm continuous in the coefficients and wall strength.
The moving bottom and chosen vacuum are measurable at degeneracies. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Oscillator
open ScalarModel QG.Geometry Construction

variable {H : Hilbert} {g s n d : ℕ} {hbar : ℝ} {hh : 0 < hbar}
  {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {X : Type*} [TopologicalSpace X]
  {b : X → Series} {w : X → Wall}

theorem symbol_addWall (b : Series) (d : ℕ) (w : Wall) (q : SymbolPoly n) :
    symbol (addWall b d w q) = symbol q + (↑(w.val * b.wall d) : ℂ) • radiusSq n ^ (d/2+1) := by
  rw [← radial_symbol]
  simp [addWall, symbol]

/-- The temporary wall in the actual list tends to zero on every fixed
complex polydisk, uniformly in strength and in the lower symbol. -/
theorem wall_disk (b : Series) (n : ℕ) {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (w : Wall) (q : SymbolPoly n),
      DiskBound (symbol (addWall b d w q) - symbol q) R ε := by
  obtain ⟨B,_,hB⟩ := (SymbolFamily.const (X := Unit) (radiusSq n)).disk hR
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hd)).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [hd.eventually_ge_atTop B, ht.eventually_le_const he] with d h hd' w q
  change 2 * Real.exp (-(d : ℝ)) ≤ ε at hd'
  rw [symbol_addWall, add_sub_cancel_left]
  intro z hz
  have hw := b.confine d
  have hw' := mul_nonneg (zero_le_one.trans w.property.1) hw.1.le
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hw']
  have hr : ‖MvPolynomial.eval z (radiusSq n)‖ ≤ Real.exp d :=
    (hB () z hz).trans (h.trans (by linarith [Real.add_one_le_exp (d : ℝ)]))
  have hk : ((d/2+1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.div_le_self d 2)
  refine le_trans (mul_le_mul (mul_le_mul w.property.2 hw.2 hw.1.le (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) hr _) (by positivity) (by positivity)) ?_
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  apply le_trans _ hd'
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg d)])

theorem SymbolFamily.addWall {q : X → SymbolPoly n}
    (hq : SymbolFamily (fun x => symbol (q x)))
    (hw : Continuous (fun x => (w x).val * (b x).wall d)) :
    SymbolFamily (fun x => symbol (Geometry.addWall (b x) d (w x) (q x))) := by
  simp_rw [symbol_addWall]
  exact hq.add (.term _ (Complex.continuous_ofReal.comp hw))

variable {q : X → SymbolPoly (g+s)} {A : X → ScalarModel.Oscillator H hbar g s}

/-- The polynomial may be given by any lists, possibly changing with
the parameter. Only the collected coefficients have to be continuous. -/
theorem continuous_wall_resolvent
    (hA : ∀ x, WallLaw hh U (b x) d (w x) (q x) (A x).raw)
    (hq : SymbolFamily (fun x => symbol (q x)))
    (hw : Continuous (fun x => (w x).val * (b x).wall d)) :
    Continuous (fun x => ScalarModel.resolvent (A x)) := by
  let Q := fun x => addWall (b x) d (w x) (q x)
  obtain ⟨D,hD,hzero,hpos,hbound⟩ := coefficient_scale hh U (d/2+1) Q
    (fun x => wall_degree (b x) (hA x).even (w x) (q x) (hA x).degree) (hq.addWall hw)
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,_,hc⟩ := (hA x).resolvent_difference
  have ht : Tendsto (fun y => C * D (x,y)) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, hzero, mul_zero] using
      ((hD.comp ((continuous_const (y := x)).prodMk continuous_id)).tendsto x).const_mul C
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) ht
  rw [dist_eq_norm]
  exact hc (A y) (Q y) (hA y).onCore _ (hpos x y) (hbound x y)

theorem measurable_wall_ground [MeasurableSpace X] [OpensMeasurableSpace X] {r : X → H.E}
    (hA : ∀ x, WallLaw hh U (b x) d (w x) (q x) (A x).raw)
    (hq : SymbolFamily (fun x => symbol (q x)))
    (hw : Continuous (fun x => (w x).val * (b x).wall d))
    (hr : StronglyMeasurable r) (hc : ∀ x, ChosenGround hh U (r x) (A x)) :
    Measurable (fun x => (A x).bottom) ∧ StronglyMeasurable (fun x => (A x).dyn.S.vacuum) := by
  have ht := continuous_wall_resolvent hA hq hw
  obtain ⟨hb,hv⟩ := measurable_oriented hh U A (fun v => ht.clm_apply continuous_const)
    hr (fun x => (hc x).choose)
  have he : (fun x => (A x).dyn.S.vacuum) =
      fun x => oriented hh U (A x).dyn.energy (hc x).choose (r x) :=
    funext fun x => (hc x).choose_spec
  exact ⟨hb,he.symm ▸ hv⟩

variable {c : Constants} (p : Plan c) (ref : ∀ a, (p.H a).E)
    (a : Site) (d : ℕ) (hd : Even d)

theorem atDegree_resolvent :
    Continuous (fun w => ScalarModel.resolvent (atDegree p ref a d hd w)) :=
  continuous_wall_resolvent (w := id) (b := fun _ => p.series)
    (q := fun _ => jetList p.chart p.series (p.basis a) d)
    (fun w => (atDegree_model p ref a d hd w).wall)
    (.const _) (continuous_subtype_val.mul continuous_const)

theorem atDegree_measurable :
    Measurable (fun w => (atDegree p ref a d hd w).bottom) ∧
      StronglyMeasurable (fun w => (atDegree p ref a d hd w).dyn.S.vacuum) :=
  measurable_wall_ground (w := id) (b := fun _ => p.series)
    (q := fun _ => jetList p.chart p.series (p.basis a) d)
    (fun w => (atDegree_model p ref a d hd w).wall)
    (.const _) (continuous_subtype_val.mul continuous_const)
    stronglyMeasurable_const (atDegree_chosen p ref a d hd)

include hd in
theorem siteOperators_measurable (L : InfiniteLaws p) :
    let F := fun w => (siteOperators p ref L).law a (some (d,w))
    Continuous (fun w => ScalarModel.resolvent (F w)) ∧ Measurable (fun w => (F w).bottom) ∧
      StronglyMeasurable (fun w => (F w).dyn.S.vacuum) := by
  have he (w) : (siteOperators p ref L).law a (some (d,w)) = atDegree p ref a d hd w :=
    siteLaw_even p ref L a d hd w
  dsimp only
  simp_rw [he]
  exact ⟨atDegree_resolvent p ref a d hd, atDegree_measurable p ref a d hd⟩

end QG.Oscillator
