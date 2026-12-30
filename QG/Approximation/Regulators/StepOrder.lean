import QG.Approximation.Regulators.EntryOrder

/-! One step of a product on a polynomial scale. Flights consume u times the output order, energy consumes u additional orders. A field spends one and displacement preserves each order. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n g s w u : ℕ} {hbar C R : ℝ} {D : ℕ → ℝ}

structure FlightOrder (b : HilbertBasis (Occupation n) ℂ H.E) (u : ℕ)
    (D : ℕ → ℝ) (E : Spectrum H) : Prop where
  positive : E.nonnegative
  nonneg : ∀ p, 0 ≤ D p
  estimate : ∀ (p : ℕ) ζ {x : H.E} {Y : ℝ}, InPower b (u*p) x Y →
    InPower b p (flight E ζ x) (D p * Y)

structure ProductEnergy (b : HilbertBasis (Occupation n) ℂ H.E) (w u : ℕ)
    (C : ℝ) (D : ℕ → ℝ) (T : Entries n) (E : Spectrum H) : Prop where
  matrix : EntryOrder w u C T
  columns : MatrixColumns E.operator b T
  time : FlightOrder b u D E

theorem shift_steps (n : ℕ) : ∃ L, 0 < L ∧ LogSteps (shiftLevel (n := n)) L := by
  obtain ⟨L,hL,h⟩ := guardWeight_logSteps n 0 0
  refine ⟨L,hL,?_⟩
  have he : guardWeight (n := n) 0 0 0 0 0 = shiftLevel := funext fun j => by
    rw [guardWeight,zero_mul,add_zero]
  rw [← he]
  exact h 0 le_rfl (by norm_num) 0 0 le_rfl zero_le_one

def stepOrder (u p : ℕ) := u * (u*p + u)

theorem stepOrder_le (p : ℕ) (hu : 1 ≤ u) :
    p+u ≤ stepOrder u p ∧ u*p+u ≤ stepOrder u p := by
  have h := Nat.le_mul_of_pos_left (u*p+u) hu
  exact ⟨(Nat.add_le_add_right (Nat.le_mul_of_pos_left p hu) u).trans h,h⟩

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

theorem polynomial_step (w u p : ℕ) (hu : 1 ≤ u) (C : ℝ) (D : ℕ → ℝ) (hr : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T E}, ProductEnergy b w u C D T E →
      ∀ (B : Resolution g s) (l : ProductLetter), l.bounded B R →
      ∀ {x Y}, InPower b (stepOrder u p) x Y →
        ∃ y, productStep hh B U E l x y ∧ InPower b p y (K * Y) := by
  obtain ⟨L,hL,hs⟩ := shift_steps (g+s)
  obtain ⟨M,hM,hm⟩ := field_displacement_bound hh U R L p hr hL.le (Nat.cast_nonneg _)
  obtain ⟨F,_,hf⟩ := field_weight_graph hh U R L p hL.le (Nat.cast_nonneg _)
  let K := max (max (sparseCost (g+s) w p * C) (D p)) (max M F)
  have hM' : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK := hM.trans_le hM'
  obtain ⟨h₁,h₂⟩ := stepOrder_le p hu
  refine ⟨K,hK,?_⟩
  intro T E h B l hl x Y hx
  cases l with
  | generator =>
    obtain ⟨y,hy,hb⟩ := h.matrix.action h.columns (hx.weaken h₁)
    exact ⟨_,hy,hb.mono (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hx.nonneg)⟩
  | time ζ =>
    have ht := h.time.estimate p ζ (hx.weaken (Nat.le_trans (Nat.le_add_right _ _) h₂))
    exact ⟨_,rfl,ht.mono (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hx.nonneg)⟩
  | displacement z =>
    obtain ⟨v,hv,hv'⟩ := hx.weaken (show p ≤ stepOrder u p by omega)
    obtain ⟨y,hy,hb⟩ := hm B shiftLevel shiftLevel_one hs shiftLevel_cofinite z hl x v hv
    exact ⟨_,rfl,y,hy,hb.trans (mul_le_mul hM' hv' (norm_nonneg _) hK.le)⟩
  | field z =>
    obtain ⟨v,hv,hv'⟩ := hx.weaken (show p+1 ≤ stepOrder u p by omega)
    rw [Nat.cast_succ] at hv
    obtain ⟨y,hy,t,ht,hb⟩ := hf B z hl shiftLevel (fun _ => le_rfl) hs x v hv
    have hF : F ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨_,hy,t,ht,hb.trans (mul_le_mul hF hv' (norm_nonneg _) hK.le)⟩

end QG.Approximation
