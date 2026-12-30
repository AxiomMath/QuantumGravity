import QG.Cutoffs.ReferenceLevels

/-! Shrink the sample radius, length and output order, or add
right damping. The latter costs at most one in operator norm. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Approximation

/-- Every product in v is controlled by the estimate requested at u. -/
structure CoversTest (u v : WordTest) : Prop where
  length : v.k ≤ u.k
  power : v.m ≤ u.m
  decay : u.α ≤ v.α
  radius : v.R ≤ u.R

theorem CoversTest.trans {u v w : WordTest} (h : CoversTest u v) (i : CoversTest v w) :
    CoversTest u w :=
  ⟨i.length.trans h.length,i.power.trans h.power,h.decay.trans i.decay,i.radius.trans h.radius⟩

variable {H : Hilbert} {hbar ε δ : ℝ} {g s : ℕ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {u v : WordTest} {x y : Outcome H}

theorem chargeRestrict (h : Charge hh U u x y ε) (hu : CoversTest u v) (he : ε ≤ δ) :
    Charge hh U v x y δ := by
  have hc := h.products.mono hu.length hu.power hu.radius he
  refine ⟨h.bottom.trans he,hc.nonneg,hc.ground,?_⟩
  intro B p hp hr z
  let γ := v.α - u.α
  have hg : 0 ≤ γ := sub_nonneg.mpr hu.decay
  have eq : regularizer hh U v.α z = regularizer hh U u.α (rootInput hh U γ z) := by
    rw [regularizer_eq_root,regularizer_eq_root,show v.α = u.α + γ by
      unfold γ; ring,
      rootInputAdd hh U u.pos.le hg]
    rfl
  rw [eq]
  obtain ⟨a,b,ha,hb,hq⟩ := hc.regular B p hp hr (rootInput hh U γ z)
  have hz := ((rootInput hh U γ).le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) (rootInputNorm hh U hg))
  exact ⟨a,b,ha,hb,hq.mono (mul_le_mul_of_nonneg_left hz hc.nonneg)⟩

end QG.Cutoffs
