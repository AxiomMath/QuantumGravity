import QG.Approximation.Regulators.Supplies
import QG.Cutoffs.NumberFloor

/-! Positivity of the increments propagates a *single* lower bound
from one completed jet to every later even truncation on a box. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Cutoffs.Padding
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants} {p : Plan c} {q : Degrees} {r : References p}

theorem nonneg {H : Hilbert} {n : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} (g : Reference hh U) (v : CorePoly n) : 0 ≤ g.floor v := by
  apply le_trans _ (le_max_left _ _)
  apply mul_nonneg g.positive.le
  rw [quadratic_apply,weight_form]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

variable (h : PaddedStages p q r)
include h

theorem retained (a : Site) {m : ℕ} (hm : (counts a).index ≤ m)
    (hb : Cutoffs.InBox a m) {d : ℕ} (hd : Even d) (hl : q.J m ≤ d)
    (v : CorePoly (a.g+a.s)) :
    quadratic c.quantum (p.coordinates a) v (bareOp p a (q.J m)) ≤
      quadratic c.quantum (p.coordinates a) v (bareOp p a d) := by
  have he := Nat.two_mul_div_two_of_even (q.even m)
  have hs : q.J m / 2 ≤ d/2 := Nat.div_le_div_right hl
  rw [← Nat.two_mul_div_two_of_even hd]
  generalize d/2 = u at hs ⊢
  induction hs with
  | refl => rw [he]
  | @step j hj ih =>
    have heq : q.J m < 2*j+2 := he ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hj)
      (Nat.lt_add_of_pos_right (by decide))
    obtain ⟨i,hi,_,hi',_,_⟩ := pairedOwner q heq
    obtain ⟨μ,hμ⟩ := h.paired
    obtain ⟨E,hs,ha⟩ := hμ.pair i a (hm.trans hi) (hb.mono (Nat.le_succ_of_le hi)) j hi'
    rw [ha,map_add,map_smul,smul_eq_mul]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg (hμ.pos i).le (hs.nonneg v)))

theorem commonFloor (A : Counts) (b k : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ D : ℕ, ∀ a, counts a = A → Cutoffs.InBox a b →
      ∀ d ≥ D, Even d →
        NumberFloor c.quantum (p.coordinates a) k σ (jetList p.chart p.series (p.basis a) d) := by
  let m := max (max A.index b) (4*k)
  have hm : A.index ≤ m := by unfold m; omega
  have hb : b ≤ m := by unfold m; omega
  have hk : 2*k ≤ q.J m/2 := by
    have ht : 4*k ≤ q.J m := (le_max_right _ _).trans (q.increasing.id_le m)
    omega
  obtain ⟨σ,_,hσ,_,ht⟩ := h.bare A (q.even m) (q.increasing.monotone hm)
  refine ⟨σ,hσ,q.J m,fun a ha hbox d hd he v => ?_⟩
  have hx := hbox.mono hb
  have hu := (ht a ha (hx.mono ((q.stage_ge le_rfl).trans (Nat.le_succ _)))).1
  have hr := retained h a (by rw [ha]; exact hm) hx he hd v
  apply le_trans _ hr
  apply le_trans _ (hu.lower v)
  apply le_add_of_nonneg_of_le (nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ hσ.le
  rw [quadratic_apply,← halfWeight_even,← powerWeight_form]
  exact weight_form_le _ _ (fun i =>
    pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg (level i))) hk) v

theorem walled (V : Visits p) (A : Counts) (b k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ a, counts a = A → Cutoffs.InBox a b →
      ∀ d ≥ D, Even d → ∀ w,
        ControlsNumber (numberOp c.quantum (p.coordinates a) k) (V.walled a (d,w)).raw C ∧
        0 ≤ (V.walled a (d,w)).bottom := by
  obtain ⟨σ,hσ,D,hD⟩ := commonFloor h A b k
  refine ⟨(Real.sqrt σ)⁻¹,by positivity,D,fun a ha hb d hd he w => ?_⟩
  have hf := (hD a ha hb d hd he).wall p.series d w
  have hc := (V.model a d he w).wall.onCore
  exact ⟨hf.controls hσ hc,hf.bottom hσ hc⟩

end QG.Cutoffs.Padding
