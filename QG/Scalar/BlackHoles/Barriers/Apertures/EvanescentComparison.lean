import QG.Scalar.BlackHoles.Barriers.RadialWaves.Flux

/-! Real comparison through a forbidden interval, with quantitative growth of the derivative. -/

noncomputable section
open Set

namespace QG.Scalar.Barriers

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  exact hn x hx

/-- The real solution with initial data `(1,0)` stays positive where the coefficient is nonnegative. -/
theorem forbidden_nondecreasing {q y v : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R)
    (hy : ∀ x, HasDerivAt y (v x) x) (hv : ∀ x, HasDerivAt v (q x * y x) x)
    (hyL : y L = 1) (hvL : v L = 0) (hq : ∀ x ∈ Icc L R, 0 ≤ q x) :
    (∀ x ∈ Icc L R, 1 ≤ y x) ∧ MonotoneOn v (Icc L R) := by
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hpositive (x : ℝ) (hx : x ∈ Icc L R) : 0 < y x := by
    by_contra! h
    let Z := Icc L R ∩ {t | y t ≤ 0}
    have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hyc continuous_const)
    obtain ⟨m, hm, hmin⟩ := hZ.exists_isLeast ⟨x, hx, h⟩
    have hmI : m ∈ Icc L R := hm.1
    have hmp : y m ≤ 0 := hm.2
    have hp (t : ℝ) (ht : t ∈ Ioo L m) : 0 < y t := by
      by_contra! htp
      exact (not_le_of_gt ht.2) (hmin ⟨⟨ht.1.le, ht.2.le.trans hmI.2⟩, htp⟩)
    have hvm := monotoneOn_Icc_of_hasDerivAt_nonneg (a := L) (b := m) hv
      (fun t ht => mul_nonneg (hq t ⟨ht.1.le, ht.2.le.trans hmI.2⟩) (hp t ht).le)
    have hvp (t : ℝ) (ht : t ∈ Ioo L m) : 0 ≤ v t := by
      rw [← hvL]
      exact hvm ⟨le_rfl, hmI.1⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    have hym := monotoneOn_Icc_of_hasDerivAt_nonneg hy hvp
    have hh := hym ⟨le_rfl, hmI.1⟩ ⟨hmI.1, le_rfl⟩ hmI.1
    linarith
  have hvm := monotoneOn_Icc_of_hasDerivAt_nonneg hv
    (fun t (ht : t ∈ Ioo L R) => mul_nonneg (hq t ⟨ht.1.le, ht.2.le⟩)
      (hpositive t ⟨ht.1.le, ht.2.le⟩).le)
  have hym := monotoneOn_Icc_of_hasDerivAt_nonneg hy (fun t (ht : t ∈ Ioo L R) => by
    rw [← hvL]
    exact hvm ⟨le_rfl, hLR⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)
  exact ⟨fun t ht => by simpa only [hyL] using hym ⟨le_rfl, hLR⟩ ht ht.1, hvm⟩

/-- A lower bound from a constant-coefficient subinterval of the forbidden region. -/
theorem forbidden_derivative_lower {q y v : ℝ → ℝ} {L a b R κ : ℝ}
    (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (hκ : 0 < κ)
    (hy : ∀ x, HasDerivAt y (v x) x) (hv : ∀ x, HasDerivAt v (q x * y x) x)
    (hyL : y L = 1) (hvL : v L = 0) (hq : ∀ x ∈ Icc L R, 0 ≤ q x)
    (hqa : ∀ x ∈ Icc a b, κ ^ 2 ≤ q x) :
    κ * Real.sinh (κ * (b - a)) ≤ v R := by
  have hLR := hLa.trans (hab.trans hbR)
  obtain ⟨hypos, hvmono⟩ := forbidden_nondecreasing hLR hy hv hyL hvL hq
  have hIa : a ∈ Icc L R := ⟨hLa, hab.trans hbR⟩
  have hya := hypos a hIa
  have hva : 0 ≤ v a := by simpa only [hvL] using hvmono ⟨le_rfl, hLR⟩ hIa hLa
  let P : ℝ → ℝ := fun x => Real.exp (-(κ * (x - a))) * (v x + κ * y x)
  let N : ℝ → ℝ := fun x => Real.exp (κ * (x - a)) * (v x - κ * y x)
  have hlin (x : ℝ) : HasDerivAt (fun t => κ * (t - a)) κ x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).sub_const a).const_mul κ
  have hdP (x : ℝ) : HasDerivAt P
      (Real.exp (-(κ * (x - a))) * ((q x - κ ^ 2) * y x)) x := by
    have hh := (hlin x).neg.exp.mul ((hv x).add ((hy x).const_mul κ))
    convert hh using 1
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have hdN (x : ℝ) : HasDerivAt N
      (Real.exp (κ * (x - a)) * ((q x - κ ^ 2) * y x)) x := by
    have hh := (hlin x).exp.mul ((hv x).sub ((hy x).const_mul κ))
    convert hh using 1
    simp only [Pi.sub_apply]
    ring
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 ≤ (q x - κ ^ 2) * y x :=
    mul_nonneg (sub_nonneg.mpr (hqa x ⟨hx.1.le, hx.2.le⟩))
      (le_trans (by norm_num) (hypos x ⟨hLa.trans hx.1.le, hx.2.le.trans hbR⟩))
  have hP := (monotoneOn_Icc_of_hasDerivAt_nonneg hdP
    (fun x hx => mul_nonneg (Real.exp_pos _).le (hpos x hx)))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hN := (monotoneOn_Icc_of_hasDerivAt_nonneg hdN
    (fun x hx => mul_nonneg (Real.exp_pos _).le (hpos x hx)))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [P, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at hP
  simp only [N, sub_self, mul_zero, Real.exp_zero, one_mul] at hN
  have hP' : Real.exp (κ * (b - a)) * (v a + κ * y a) ≤ v b + κ * y b := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at hP
    simpa only [mul_comm] using hP
  have hN' : Real.exp (-(κ * (b - a))) * (v a - κ * y a) ≤ v b - κ * y b := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using hN
  have hs : 0 ≤ Real.sinh (κ * (b - a)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le (sub_nonneg.mpr hab))
  have hb : κ * Real.sinh (κ * (b - a)) ≤ v b := by
    have hterm₁ := mul_nonneg hva (Real.exp_pos (κ * (b-a))).le
    have hterm₂ := mul_nonneg hva (Real.exp_pos (-(κ * (b-a)))).le
    have hterm₃ := mul_nonneg (mul_nonneg hκ.le (sub_nonneg.mpr hya)) hs
    rw [Real.sinh_eq] at hterm₃ ⊢
    nlinarith only [hP', hN', hterm₁, hterm₂, hterm₃]
  exact hb.trans (hvmono ⟨hLa.trans hab, hbR⟩ ⟨hLR, le_rfl⟩ hbR)

end QG.Scalar.Barriers
