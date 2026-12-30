import QG.Scalar.Scattering.LateTime.Groups.LateRadialLine
import QG.Scalar.Scattering.LateTime.Angles.LateSpinJet

/-! Log-mass variation of spin transport. Both orientations use the
same ambient differential at the physical total and moving legs. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {m n : ℕ} {ϑ : Cutoff} {k : Shell n} {v : Space3} {q : Shell (2+m)}
    {δ D : ℝ} {f : ℝ → ℂ}

theorem late_line_spin (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ b : ℕ, ∃ K ≥ (0 : ℝ),
    ∀ {n : ℕ} {ϑ : Cutoff} {k : Shell n} {v : Space3} {q : Shell (2+m)}
       {δ D : ℝ} {f : ℝ → ℂ},
    δ ∈ Ioc (0 : ℝ) 1 → LateRadialLine ϑ k v q δ D f →
    ∀ (P : ℝ → Four) (r : ℝ → Shell (2+m)), ContDiff ℝ 1 P → ContDiff ℝ 1 r →
    (∀ y, ‖(P y).2‖ < (P y).1) → (∀ y i, r y i ≠ 0) →
    (∀ y, f y ≠ 0 → (P y).1 ≤ 1 ∧ δ ≤ invariantMass (P y) ∧
      (∀ i, ‖r y i‖ ∈ Icc (δ/2) 1) ∧ ‖deriv P y‖ ≤ C ∧ ‖deriv r y‖ ≤ C) →
    ∀ i j, LateRadialLine ϑ k v q δ (2*(K/δ^b)*D)
      (fun y => fixedTotalSpinCoeff (P y) (r y) i j * f y) := by
  obtain ⟨b,J,hJ,hspin⟩ := late_spin_jet (2+m)
  let K := 1 + J*2^b*C
  refine ⟨b,K,by unfold K; positivity,?_⟩
  intro n ϑ k v q δ D f hδ h P r hP hr ht hn hb i j
  let Z := fun y => (P y,r y)
  let G := fun z : Four × Shell (2+m) => fixedTotalSpinCoeff z.1 z.2 i j
  have hs : ContDiff ℝ 1 (G ∘ Z) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (contDiffAt_fixedTotalSpinCoeff (ht y) (hn y) i j).comp y
      (hP.prodMk hr).contDiffAt
  have hδ₀ := hδ.1
  refine h.mul hs (by unfold K; positivity) ?_
  intro y hy
  obtain ⟨hE,hm,hleg,hP',hr'⟩ := hb y hy
  have hδ' : δ/2 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity,by linarith [hδ.2]⟩
  have hspin' := hspin hδ' (ht y) hE (by linarith) hleg i j
  have hd : HasDerivAt Z (deriv P y,deriv r y) y :=
    ((hP.differentiable (by norm_num) y).hasDerivAt).prodMk
      ((hr.differentiable (by norm_num) y).hasDerivAt)
  constructor
  · refine (norm_fixedTotalSpinCoeff_le_one (P := P y) (p := r y) (ht y) (hn y) i j).trans ?_
    apply (le_div_iff₀ (pow_pos hδ₀ b)).mpr
    rw [one_mul]
    exact (pow_le_one₀ hδ₀.le hδ.2).trans (le_add_of_nonneg_right (by positivity))
  · have hdG : DifferentiableAt ℝ G (Z y) := hspin'.1.differentiableAt (by norm_num)
    change ‖deriv (G ∘ Z) y‖ ≤ _
    rw [(hdG.hasFDerivAt.comp_hasDerivAt y hd).deriv]
    refine ((fderiv ℝ G (Z y)).le_opNorm _).trans ?_
    have hZ : ‖(deriv P y,deriv r y)‖ ≤ C := max_le hP' hr'
    refine (mul_le_mul hspin'.2 hZ (norm_nonneg _) (by positivity)).trans ?_
    rw [div_pow,div_div_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The combined physical density can be differentiated before the
spin factor. Only the part of the line below the energy cap is used. -/
theorem LateRadialLine.density (h : LateRadialLine ϑ k v q δ D f) {J : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hs : ContDiff ℝ 1 J)
    (hb : ∀ y, (momentumAt ϑ v y).1 ≤ 1 → ‖J y‖ ≤ C ∧ ‖deriv J y‖ ≤ C) :
    LateRadialLine ϑ k v q δ (2*C*D) (fun y => (J y : ℂ) * f y) := by
  refine h.mul (Complex.ofRealCLM.contDiff.comp hs) hC ?_
  intro y hy
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    ((hs.differentiable (by norm_num) y).hasDerivAt)
  change _ ∧ ‖deriv (⇑Complex.ofRealCLM ∘ J) y‖ ≤ _
  rw [hd.deriv]
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using
    hb y (h.support y hy).2.1

end QG.Scalar.Scattering
