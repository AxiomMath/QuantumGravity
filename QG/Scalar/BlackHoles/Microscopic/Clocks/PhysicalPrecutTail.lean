import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge

/-! The early old field uses the literal translating precut. A
centered age moment on its source and a centered momentum moment on
its guarded spectrum pay the Hilbert error of the early region. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.Precut
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPrecutTail

open private energy_eq fibre_opNorm_le from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge

variable {c : Constants} {x : Realized c} {H : Harmonics}
  {s : IdleLaw.Setting} {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}

/-- A fixed nonnegative moment bounds the squared Hilbert mass on
any measurable subset where its weight exceeds the stated radius. -/
private theorem squared_mass_le_moment
    (v : Space x.H) (S : Set Four) (hS : MeasurableSet S) (q : Four → ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hq : ∀ p ∈ S, r ≤ q p) (hq₀ : ∀ p, 0 ≤ q p)
    (hint : Integrable fun p => q p ^ n * ‖v p‖ ^ 2) :
    (∫ p in S, ‖v p‖ ^ 2) ≤ (∫ p, q p ^ n * ‖v p‖ ^ 2) / r ^ n := by
  rw [le_div_iff₀ (pow_pos hr n), mul_comm, ← integral_const_mul]
  calc
    _ ≤ ∫ p in S, q p ^ n * ‖v p‖ ^ 2 := by
      refine integral_mono_ae (((Lp.memLp v).integrable_norm_pow (by decide)).const_mul _).integrableOn
        hint.integrableOn ?_
      exact ae_restrict_of_forall_mem hS fun p hp =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hq p hp) n) (sq_nonneg _)
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun p => mul_nonneg (pow_nonneg (hq₀ p) _) (sq_nonneg _))

/-- The original precut may leak through its age boundary. The
comparison keeps the real guard and the actual old fibre projection,
and charges the entire discarded translating window once. -/
theorem early_le_source_and_spectrum (D : Data x H s radial price L) (v : Space x.H) (cutoff : ℝ) :
    (∫ p : Four in {p | p.1 < cutoff}, ‖D.apply v p‖ ^ 2) ≤
      2 * ((∫ p : Four in {p | p.1 < cutoff}, ‖v p‖ ^ 2) +
        ∫ p in (translatingWindow s)ᶜ, ‖D.fourier (D.guarded v) p‖ ^ 2) := by
  let S : Set Four := {p | p.1 < cutoff}
  let w := QG.Scalar.Evaporation.ClockPrecutAge.ageOnly D v
  let e := D.apply v - w
  have h₀ : ∀ᵐ p ∂(volume : Measure Four), ‖w p‖ ≤ ‖v p‖ := by
    filter_upwards [D.fibre.coeFn_compLp' (D.guarded v), D.guarded_ae v] with p hp hguard
    change ‖D.fibre.compLp (D.guarded v) p‖ ≤ _
    rw [hp, hguard]
    calc
      _ ≤ 1 * ‖radial p.1 • v p‖ := D.fibre.le_of_opNorm_le (fibre_opNorm_le D) _
      _ ≤ _ := by
        rw [one_mul, norm_smul, Real.norm_of_nonneg (D.guardBounds p.1).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (D.guardBounds p.1).2
  have hpoint : ∀ᵐ p ∂volume, ‖D.apply v p‖ ^ 2 ≤ 2 * (‖v p‖ ^ 2 + ‖e p‖ ^ 2) := by
    filter_upwards [h₀, Lp.coeFn_sub (D.apply v) w] with p hw he
    have heq : D.apply v p = w p + e p := by rw [he, Pi.sub_apply]; abel
    have hu := norm_add_le (w p) (e p)
    have hup : ‖D.apply v p‖ ≤ ‖v p‖ + ‖e p‖ := by
      rw [heq]
      exact hu.trans (add_le_add hw le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) hup 2).trans (by nlinarith [sq_nonneg (‖v p‖ - ‖e p‖)])
  have hv : Integrable (fun p => ‖v p‖ ^ 2) := (Lp.memLp v).integrable_norm_pow (by decide)
  have he : Integrable (fun p => ‖e p‖ ^ 2) := (Lp.memLp e).integrable_norm_pow (by decide)
  have hsum : Integrable (fun p => 2 * (‖v p‖ ^ 2 + ‖e p‖ ^ 2)) :=
    (hv.add he).const_mul 2
  calc
    _ ≤ ∫ p in S, 2 * (‖v p‖ ^ 2 + ‖e p‖ ^ 2) :=
      integral_mono_ae ((Lp.memLp (D.apply v)).integrable_norm_pow (by decide)).integrableOn
        hsum.integrableOn (ae_restrict_of_ae hpoint)
    _ = 2 * ((∫ p in S, ‖v p‖ ^ 2) + ∫ p in S, ‖e p‖ ^ 2) := by
      rw [integral_const_mul, integral_add hv.integrableOn he.integrableOn]
    _ ≤ 2 * ((∫ p in S, ‖v p‖ ^ 2) + ‖e‖ ^ 2) := by
      rw [energy_eq e]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (setIntegral_le_integral he (ae_of_all _ fun p => sq_nonneg _))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (QG.Scalar.Evaporation.ClockPrecutAge.apply_ageOnly_error D v)) (by norm_num)

/-- If the actual old source is centered past the cutoff with a
positive margin, its centered age moment pays the early term. The
second moment is on the literal guarded translating Fourier field. -/
theorem early_le_centered_moments (D : Data x H s radial price L) (v : Space x.H)
    {center cutoff margin : ℝ} (hm : 0 < margin) (hdate : cutoff + margin ≤ center)
    (n k : ℕ)
    (hage : Integrable fun p : Four => |p.1 - center| ^ n * ‖v p‖ ^ 2)
    (hfrequency : Integrable fun p : Four =>
      (max ‖p.2‖ |p.1 - s.2.1|) ^ k * ‖D.fourier (D.guarded v) p‖ ^ 2) :
    (∫ p : Four in {p | p.1 < cutoff}, ‖D.apply v p‖ ^ 2) ≤
      2 * ((∫ p : Four, |p.1 - center| ^ n * ‖v p‖ ^ 2) / margin ^ n +
        (∫ p : Four, (max ‖p.2‖ |p.1 - s.2.1|) ^ k * ‖D.fourier (D.guarded v) p‖ ^ 2) /
          ((r s.1) ^ (1 / 4 : ℝ)) ^ k) := by
  refine (early_le_source_and_spectrum D v cutoff).trans (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num))
  · apply squared_mass_le_moment v _ (measurableSet_lt continuous_fst.measurable measurable_const) (fun p => |p.1 - center|) hm n _ (fun _ => abs_nonneg _) hage
    intro p hp
    change p.1 < cutoff at hp
    have hh := neg_le_abs (p.1 - center)
    linarith only [hp, hdate, hh]
  · have hr : 0 < r s.1 := by unfold r; positivity
    apply squared_mass_le_moment (D.fourier (D.guarded v)) _
      (translatingWindow_measurable s).compl (fun p => max ‖p.2‖ |p.1 - s.2.1|) (Real.rpow_pos_of_pos hr _) k _ _ hfrequency
    · intro p hp
      apply le_of_not_ge
      intro h
      apply hp
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    · exact fun p => (norm_nonneg p.2).trans (le_max_left _ _)

end QG.Scalar.Microscopic.PhysicalPrecutTail
