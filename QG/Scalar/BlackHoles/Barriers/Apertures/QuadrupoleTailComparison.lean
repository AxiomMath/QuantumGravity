import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentComparison

/-! Derivative comparison with a subsolution on a forbidden subinterval. -/

noncomputable section
open Set

namespace QG.Scalar.Barriers

private theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
    hdiff.differentiableOn (fun x hx => ?_)
  rw [(hd x).deriv, interior_Icc] at *
  exact hn x hx

/-- If `q ≥ 0`, a subsolution of `φ'' ≤ q*φ` starting with smaller value
and no larger derivative stays below the exact solution in both components. -/
theorem forbidden_derivative_le_of_subsolution {q y v φ ψ g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : ∀ x ∈ Icc a b, 0 ≤ q x)
    (hy : ∀ x, HasDerivAt y (v x) x) (hv : ∀ x, HasDerivAt v (q x*y x) x)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : ∀ x, HasDerivAt ψ (g x) x)
    (hg : ∀ x ∈ Icc a b, g x ≤ q x*φ x)
    (ha : φ a < y a) (hva : ψ a ≤ v a) :
    ψ b ≤ v b := by
  let e : ℝ → ℝ := y-φ
  let w : ℝ → ℝ := v-ψ
  have he (x : ℝ) : HasDerivAt e (w x) x := (hy x).sub (hφ x)
  have hw (x : ℝ) : HasDerivAt w (q x*y x-g x) x := (hv x).sub (hψ x)
  have he₀ : 0 < e a := sub_pos.mpr ha
  have hw₀ : 0 ≤ w a := sub_nonneg.mpr hva
  have hwd (x : ℝ) (hx : x ∈ Icc a b) (hxpos : 0 ≤ e x) : 0 ≤ q x*y x-g x :=
    sub_nonneg.mpr ((hg x hx).trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hxpos) (hq x hx)))
  have hpositive (x : ℝ) (hx : x ∈ Icc a b) : 0 < e x := by
    by_contra! hn
    let Z := Icc a b ∩ {t | e t ≤ 0}
    have hec : Continuous e := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
    have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hec continuous_const)
    obtain ⟨m, hm, hmin⟩ := hZ.exists_isLeast ⟨x, hx, hn⟩
    have hbefore (t : ℝ) (ht : t ∈ Ioo a m) : 0 < e t := by
      by_contra! ht'
      exact (not_le_of_gt ht.2) (hmin ⟨⟨ht.1.le, ht.2.le.trans hm.1.2⟩, ht'⟩)
    have hwm := monotoneOn_of_hasDerivAt_nonneg (a := a) (b := m) hw
      (fun t ht => hwd t ⟨ht.1.le, ht.2.le.trans hm.1.2⟩ (hbefore t ht).le)
    have hwd' (t : ℝ) (ht : t ∈ Ioo a m) : 0 ≤ w t :=
      hw₀.trans (hwm ⟨le_rfl, hm.1.1⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)
    have hem := monotoneOn_of_hasDerivAt_nonneg he hwd'
    have hme := he₀.trans_le (hem ⟨le_rfl, hm.1.1⟩ ⟨hm.1.1, le_rfl⟩ hm.1.1)
    exact (not_le_of_gt hme) hm.2
  have hwm := monotoneOn_of_hasDerivAt_nonneg (a := a) (b := b) hw (fun x hx =>
    hwd x ⟨hx.1.le, hx.2.le⟩ (hpositive x ⟨hx.1.le, hx.2.le⟩).le)
  exact sub_nonneg.mp (hw₀.trans (hwm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))

end QG.Scalar.Barriers
