import QG.Canonical.HardShift

/-! Local two-point bounds with a polynomial price. Only the first
argument must be an active sample. A common exponent controls the
neighbourhood, both values and the secant. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

structure LateSecant (T r : ℝ) (u v : Y) : Prop where
  left : ‖u‖ ≤ T
  right : ‖v‖ ≤ T
  diff : ‖u - v‖ ≤ T*r

def LateLocal (S : ℝ → Set X) (f : ℝ → X → Y) : Prop :=
  ∃ n : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ S η, ∀ y, ‖x-y‖ ≤ η^n →
    LateSecant (η^n)⁻¹ ‖x-y‖ (f η x) (f η y)

def LateFloor (S : ℝ → Set X) (f : ℝ → X → ℝ) : Prop :=
  ∃ n : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ S η, η^n ≤ f η x

theorem LateSecant.mono {A B r : ℝ} {u v : Y} (h : LateSecant A r u v)
    (hr : 0 ≤ r) (hAB : A ≤ B) : LateSecant B r u v :=
  ⟨h.left.trans hAB,h.right.trans hAB,h.diff.trans (mul_le_mul_of_nonneg_right hAB hr)⟩

variable {S : ℝ → Set X}

theorem LateLocal.grow {f : ℝ → X → Y} (h : LateLocal S f) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ S η, ∀ y, ‖x-y‖ ≤ η^m →
      LateSecant (η^m)⁻¹ ‖x-y‖ (f η x) (f η y) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun m hm => ?_⟩
  filter_upwards [hn,Ioc_mem_nhdsGT one_pos] with η hη he x hx y hy
  have hle := pow_le_pow_of_le_one he.1.le he.2 hm
  exact (hη x hx y (hy.trans hle)).mono (norm_nonneg _) (inv_anti₀ (pow_pos he.1 _) hle)

omit [NormedAddCommGroup X] in
theorem LateFloor.grow {f : ℝ → X → ℝ} (h : LateFloor S f) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ S η, η^m ≤ f η x := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun m hm => ?_⟩
  filter_upwards [hn,Ioc_mem_nhdsGT one_pos] with η hη he x hx
  exact (pow_le_pow_of_le_one he.1.le he.2 hm).trans (hη x hx)

end QG.Scalar.Scattering
