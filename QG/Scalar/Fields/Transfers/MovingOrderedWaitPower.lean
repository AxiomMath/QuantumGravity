import QG.Scalar.Fields.Transfers.MovingOrderedWaitForms
import QG.Spectral.PowerComparison

/-! The full dyadic trial evolution on its original fractional energy graphs. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering

variable {H : Hilbert} {E X : Spectrum H} {T : ℕ → Op H} {a ζ : ℝ}

private theorem movingOrderedWait_free_le_shift (hE : E.nonnegative) {v w : H.E}
    (hv : Graph E.operator v w) : ‖w‖ ≤ ‖w + v‖ := by
  have hp := (nonnegative_iff E).mp hE _ _ hv
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq (𝕜 := ℂ), ← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re]
  linarith only [hp,sq_nonneg ‖v‖]

/-- The relative applied estimate survives the shift by one. Its two
directional graph constants are uniform over all occupations and shells. -/
theorem movingOrderedWait_powerOne_comparison (hE : E.nonnegative)
    (D : TrialShellBounds E T a ζ) (hζ : ζ < 1) (hX : X.operator = D.operator) :
    PowerEstimate E X 1 1 (1+ζ) ∧ PowerEstimate X E 1 1 (1-ζ)⁻¹ := by
  have hPair (v : E.operator.domain) :
      ‖D.operator v + (v : H.E) - (E.operator v + (v : H.E))‖ ≤
        ζ * ‖E.operator v + (v : H.E)‖ := by
    rw [add_sub_add_right_eq_sub]
    exact (D.operator_relative v).trans (mul_le_mul_of_nonneg_left
      (movingOrderedWait_free_le_shift hE (show Graph E.operator _ _ from ⟨v.property,rfl⟩))
      D.price_nonneg)
  constructor
  · intro v w hv
    have h := (powerOne E v (w-v)).mp (by rwa [sub_add_cancel])
    let u : E.operator.domain := ⟨v,h.choose⟩
    have hEw : E.operator u + v = w := by rw [h.choose_spec,sub_add_cancel]
    have hx : Graph X.operator v (D.operator u) := by rw [hX]; exact ⟨u.property,rfl⟩
    refine ⟨_, (powerOne X v _).mpr hx, ?_⟩
    have hp := hPair u
    change ‖D.operator u + v - (E.operator u + v)‖ ≤ _ at hp
    rw [hEw] at hp
    calc
      ‖D.operator u + v‖ ≤ ‖w‖ + ‖D.operator u + v - w‖ := norm_le_insert' _ _
      _ ≤ (1+ζ)*‖w‖ := by linarith only [hp]
  · intro v w hv
    have h := (powerOne X v (w-v)).mp (by rwa [sub_add_cancel])
    rw [hX] at h
    let u : E.operator.domain := ⟨v,h.choose⟩
    have hu : D.operator u = w-v := h.choose_spec
    have hXw : D.operator u + v = w := by rw [hu,sub_add_cancel]
    have he : Graph E.operator v (E.operator u) := ⟨u.property,rfl⟩
    refine ⟨_, (powerOne E v _).mpr he, ?_⟩
    have hp := hPair u
    change ‖D.operator u + v - (E.operator u + v)‖ ≤ _ at hp
    rw [hXw, norm_sub_rev] at hp
    have ht := norm_le_insert' (E.operator u + v) w
    change ‖E.operator u + v‖ ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1-ζ)]
    linarith only [ht,hp]

/-- Every order between zero and one has the same maximal free and trial
domain. The signed Stone group of the full shell sum is bounded in the
original free graph, uniformly in the signed time. -/
theorem movingOrderedWait_power_flow (hE : E.nonnegative)
    (D : TrialShellBounds E T a ζ) (hζ : ζ < 1) (hX : X.operator = D.operator)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    (E.power s).domain = (X.power s).domain ∧
      ∀ t v w, Graph (E.power s) v w →
        E.graphBound s ((movingOrderedFreeGroup X).U t v)
          ((1+ζ)/(1-ζ) * ‖w‖) := by
  have hXp := (movingOrderedWait_spectrum_nonnegative hE D hζ.le hX).1
  obtain ⟨h₁,h₂⟩ := movingOrderedWait_powerOne_comparison hE D hζ hX
  have h₁' := h₁.below hE hXp hs hs₁
  have h₂' := h₂.below hXp hE hs hs₁
  rw [max_eq_right (by linarith [D.price_nonneg])] at h₁'
  rw [max_eq_right (by
    rw [← one_div, le_div_iff₀ (show 0 < 1-ζ by linarith), one_mul]
    linarith [D.price_nonneg])] at h₂'
  refine ⟨(h₁'.equiv h₂').1, fun t v w hv => ?_⟩
  obtain ⟨z,hz,hzB⟩ := h₁' _ _ hv
  have hPhase :
      Graph (X.power s) ((movingOrderedFreeGroup X).U t v) ((movingOrderedFreeGroup X).U t z) :=
    boundedPreserves (powerMeas s) (waveBB t) hz
  obtain ⟨u,hu,huB⟩ := h₂' _ _ hPhase
  refine ⟨u,hu,huB.trans ?_⟩
  rw [(movingOrderedFreeGroup X).U t |>.norm_map]
  calc
    _ ≤ (1-ζ)⁻¹ * ((1+ζ)*‖w‖) :=
      mul_le_mul_of_nonneg_left hzB (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end QG.Scalar.Fields
