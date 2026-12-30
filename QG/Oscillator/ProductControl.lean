import QG.Oscillator.Telescope
import QG.Oscillator.FittedModel

/-! Choose a common insertion exponent before the two accuracies.
The constants below depend only on the prescribed orders and
uniform graph data. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n r h J : ℕ} {hbar a L G κ b₀ R ε : ℝ}

def guardExponent (a : ℝ) (h : ℕ) : ℝ := a / ((h:ℝ)+1)

theorem guardExponent_pos (ha : 0 < a) (h : ℕ) : 0 < guardExponent a h := by
  unfold guardExponent
  positivity

theorem guardExponent_le (ha : 0 ≤ a) (h : ℕ) : guardExponent a h ≤ a :=
  div_le_self ha (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem growth_power (a : ℝ) (h : ℕ) (j : Occupation n) :
    growth a j ^ h = growth ((h:ℝ) * a) j := by
  rw [growth,growth,← Real.exp_nat_mul,mul_assoc]

theorem WeightControl.powers {d : Occupation n → ℝ}
    (hd : WeightControl r (guardExponent a h) L G d) (ha : 0 < a)
    {p : ℝ} (hph : p ≤ h) (j) :
    d j ^ p ≤ G^h * growth a j := by
  have he : (h:ℝ) * guardExponent a h ≤ a := by
    unfold guardExponent
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (h:ℝ)+1)]
    nlinarith
  refine (Real.rpow_le_rpow_of_exponent_le (hd.one j) hph).trans ?_
  rw [Real.rpow_natCast]
  have hg : 0 ≤ G := nonneg_of_mul_nonneg_left ((shiftLevel_pos _).le.trans
    ((hd.lower j).trans (hd.upper j))) (growth_pos _ _)
  refine (pow_le_pow_left₀ (zero_le_one.trans (hd.one j)) (hd.upper j) h).trans ?_
  rw [mul_pow,growth_power]
  exact mul_le_mul_of_nonneg_left (growth_mono he j) (pow_nonneg hg h)

def GraphConstants.productBound (C : GraphConstants r) (n h : ℕ) : ℝ :=
  max (C.growthBound + C.growthBound^h) <| max (C.bound + 2 + C.bound)
    (lowerGraphConstant n r C.width h C.coercivity C.bound C.logStep *
      upperGraphConstant n C.width h C.bound C.logStep)

theorem GraphConstants.productBound_pos (C : GraphConstants r) (n h : ℕ) :
    0 < C.productBound n h :=
  (add_pos C.growth (pow_pos C.growth h)).trans_le (le_max_left _ _)

variable {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {σ : Fin n → ℂ} {C : GraphConstants r}
    {d : Occupation n → ℝ} {K : Entries n} {f : Occupation n → ℂ}
    {P M : PhasePoly n} {F A : Spectrum H}

theorem MatrixFit.product_bounds
    (hm : MatrixFit hh U σ J r h (guardExponent a h) R ε C d b₀ κ K f P M F A)
    (ha : 0 < a) (he : 0 ≤ ε) :
    ProductBounds (occupationBasis hh U) r C.width h a (C.productBound n h)
      C.logStep ε d (translateEntries (weylEntry hh U M) (-κ))
      (translateEntries (reference b₀ K) (-κ)) (addSpectrum A (-κ)) (addSpectrum F (-κ)) := by
  have hg : C.growthBound + C.growthBound^h ≤ C.productBound n h := le_max_left _ _
  have hw : C.bound + 2 + |-κ| ≤ C.productBound n h := by
    rw [abs_neg]
    exact (add_le_add le_rfl hm.bottom).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨he,hm.weight.lower,hm.weight.steps,?_,?_,hm.ground.minimum.positive,
    hm.referenceGround.minimum.positive,translateEntries_columns _ hm.law.form.columns,
    translateEntries_columns _ hm.referenceLaw.form.columns,translateEntries_shift _ hm.sections.shift,
    translateEntries_shift _ hm.referenceSections.shift,?_,?_,?_,
    reference_high hm.referenceLaw hm.band.matrix κ,?_⟩
  · intro j
    exact (hm.weight.upper j).trans (mul_le_mul
      ((le_add_of_nonneg_right (pow_pos C.growth h).le).trans hg)
      (growth_mono (guardExponent_le ha.le h) j) (growth_pos _ _).le
      (C.productBound_pos n h).le)
  · intro p hp hph j
    exact (hm.weight.powers ha hph j).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left C.growth.le).trans hg) (growth_pos _ _).le)
  · intro i j
    exact (translateEntries_bound (-κ) hm.sections.entry hm.weight.one i j).trans
      (mul_le_mul_of_nonneg_right hw (zero_le_one.trans (hm.weight.one j)))
  · intro i j
    exact (translateEntries_bound (-κ) hm.referenceSections.entry shiftLevel_one i j).trans
      (mul_le_mul_of_nonneg_right hw (shiftLevel_pos j).le)
  · intro i j
    rw [translateEntries_sub]
    exact (hm.symbol.error i j).trans
      (mul_le_mul_of_nonneg_left (growth_mono (guardExponent_le ha.le h) j) he)
  · intro p hp hph ζ x y hxy
    obtain ⟨z,hz,hz'⟩ := hm.sections.flight hm.law hp hph κ ζ x y hxy
    exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩

end QG.Oscillator
