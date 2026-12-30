import QG.Approximation.Regulators.StepOrder

/-! Cost at a fixed step. Bound one generator or flight insertion from order u(up + u) to p
on the actual closed graphs, with independent coefficients for the two matrices. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n w u p : ℕ} {C R Y δ : ℝ} {D : ℕ → ℝ}
    {T V : Entries n} {E F : Spectrum H} {x y z : H.E}
    {b : HilbertBasis (Occupation n) ℂ H.E}

structure CloseEnergy (b : HilbertBasis (Occupation n) ℂ H.E) (w u : ℕ)
    (C : ℝ) (D : ℕ → ℝ) (δ : ℝ) (T V : Entries n) (E F : Spectrum H) : Prop where
  new : ProductEnergy b w u C D T E
  old : ProductEnergy b w u C D V F
  error : EntryOrder w u δ (T-V)

namespace CloseEnergy

variable (h : CloseEnergy b w u C D δ T V E F)
include h

theorem insertion (hx : InPower b (p+u) x Y) :
    ∃ y z, Graph E.operator x y ∧ Graph F.operator x z ∧
      InPower b p (y-z) (sparseCost n w p * δ * Y) := by
  obtain ⟨y,hy,_⟩ := h.new.matrix.action h.new.columns hx
  obtain ⟨z,hz,_⟩ := h.old.matrix.action h.old.columns hx
  exact ⟨y,z,hy,hz,h.error.difference h.new.columns h.old.columns hx hy hz⟩

theorem segment (hx : InPower b (stepOrder u p) x Y) (ζ : Cutoffs.Date) (hr : ‖ζ.val‖ ≤ R) :
    InPower b p (flight E ζ x - flight F ζ x)
      (R * (D p * (sparseCost n w (u*p) * D (u*p+u))) * δ * Y) := by
  have hd := h.error.nonneg
  have hy := hx.nonneg
  have h₁ := h.new.time.nonneg p
  have h₂ := h.old.time.nonneg (u*p+u)
  have hc := sparseCost_pos n w (u*p)
  let K := D p * (sparseCost n w (u*p) * δ * (D (u*p+u) * Y))
  have hk : 0 ≤ K := by unfold K; positivity
  have ht : InPower b p (flight E ζ x - flight F ζ x) (‖ζ.val‖ * K) := by
    refine flight_segment h.new.time.positive h.old.time.positive
      (weightNonnegative b shiftLevel shiftLevel_one) (Nat.cast_nonneg p) ζ x hk ?_
    intro t _ _
    obtain ⟨a,d,he,hf,hb⟩ := h.insertion
      (h.old.time.estimate (u*p+u) (scaledDate t ζ) hx)
    exact ⟨a,d,he,hf,h.new.time.estimate p _ hb⟩
  exact ht.mono ((mul_le_mul_of_nonneg_right hr hk).trans_eq (by unfold K; ring))

end CloseEnergy

variable {g s : ℕ} {hbar : ℝ} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b₀" => occupationBasis hh U

theorem polynomial_insertion (w u p : ℕ) (hu : 1 ≤ u) (C : ℝ) (D : ℕ → ℝ) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ T V E F}, CloseEnergy b₀ w u C D δ T V E F →
      ∀ (B : Resolution g s) (l : ProductLetter), l.bounded B R →
      ∀ {x z Y}, InPower b₀ (stepOrder u p) x Y → productStep hh B U F l x z →
        ∃ y, productStep hh B U E l x y ∧ InPower b₀ p (y-z) (K * δ * Y) := by
  let K := max (sparseCost (g+s) w p) (R * (D p * (sparseCost (g+s) w (u*p) * D (u*p+u))))
  have hk : 0 < K := (sparseCost_pos ..).trans_le (le_max_left _ _)
  refine ⟨K,hk,?_⟩
  intro δ T V E F h B l hl x z Y hx hz
  have hδ := h.error.nonneg
  have hy := hx.nonneg
  have he {M : ℝ} (hm : M ≤ K) : M * δ * Y ≤ K * δ * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hδ) hy
  have hb : InPower b₀ p (z-z) (K * δ * Y) := by
    rw [sub_self]
    exact .zero _ _ (by positivity)
  cases l with
  | generator =>
    obtain ⟨y,v,hy,hv,hb⟩ := h.insertion (hx.weaken (stepOrder_le p hu).1)
    rw [graphUnique hv hz] at hb
    exact ⟨_,hy,hb.mono (he (le_max_left _ _))⟩
  | time ζ =>
    change flight F ζ x = z at hz
    rw [← hz]
    exact ⟨_,rfl,(h.segment hx ζ hl).mono (he (le_max_right _ _))⟩
  | displacement => exact ⟨z,hz,hb⟩
  | field => exact ⟨z,hz,hb⟩

end QG.Approximation
