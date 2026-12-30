import QG.Oscillator.Regularity
import QG.Oscillator.Flights
import QG.Oscillator.Finite

/-! Two-sided comparison on all integer energy graphs of the actual finite law. -/

noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}

theorem graph_add_smul {T : PartialOp H} {x y u v : H.E}
    (hx : Graph T x y) (hu : Graph T u v) (a : ℝ) :
    Graph T (x + a • u) (y + a • v) :=
  Recognition.graphMem.mpr
    (T.graph.add_mem (Recognition.graphMem.mp hx) (Recognition.graphMem.mp (Cutoffs.scaleGraph hu a)))

theorem graph_sub {T : PartialOp H} {x y u v : H.E}
    (hx : Graph T x y) (hu : Graph T u v) : Graph T (x-u) (y-v) :=
  Recognition.graphMem.mpr (T.graph.sub_mem (Recognition.graphMem.mp hx) (Recognition.graphMem.mp hu))

theorem number_mono (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) {i j : ℕ} (hij : i ≤ j)
    {x y : H.E} (hx : Graph (numberOp hh U j) x y) :
    ∃ z, Graph (numberOp hh U i) x z ∧ ‖z‖ ≤ ‖y‖ :=
  energy_mono (number_nonnegative hh U) hij hx

namespace FiniteModel
variable {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {b : Series} {d : ℕ}
    {w : Wall} {q : SymbolPoly (g+s)} {r : H.E} {A : ScalarModel.Oscillator H hbar g s}
    (h : FiniteModel hh B U b d w q r A)
include h

theorem number_of_energy (hn : 0 < g+s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, Graph (A.dyn.energy.power (k : ℝ)) x y →
      ∃ z, Graph (numberOp hh U (k*(d/2+1))) x z ∧ ‖z‖ ≤ C * ‖y‖ := by
  let j := d/2 + 1
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun x y hy => ?_⟩
    rw [zero_mul, one_mul, (energy_zero _ _ _).mp hy]
    exact ⟨x, (numberOp_zero hh U _ _).mpr rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    obtain ⟨D, hD, hreg⟩ := h.wall.regularity hn (k*j)
    let a := A.bottom - 1
    refine ⟨D * (C + ‖a‖ * C + 1), by positivity, fun x y hy => ?_⟩
    obtain ⟨u, hu, hw⟩ := (energy_succ A.dyn.positive k x y).mp hy
    have hraw : Graph A.raw x ((x+u) + a • x) := by
      rw [show (x+u) + a • x = u + A.bottom • x by dsimp [a]; module]
      exact (A.shifted x u).mp hu
    obtain ⟨s₀, h₀, hn₀⟩ := energy_mono A.dyn.positive (Nat.le_succ k) hy
    obtain ⟨s₁, h₁, hn₁⟩ := hbound _ _ h₀
    obtain ⟨s₂, h₂, hn₂⟩ := hbound _ _ hw
    obtain ⟨v,hv,hb⟩ := hreg _ _ _ hraw (graph_add_smul h₂ h₁ a)
    rw [Nat.succ_mul]
    refine ⟨v,hv,hb.trans ?_⟩
    rw [mul_assoc, add_mul, add_mul, one_mul, mul_assoc ‖a‖]
    apply mul_le_mul_of_nonneg_left _ hD.le
    refine add_le_add ((norm_add_le _ _).trans ?_) (energy_norm_le A.dyn.positive _ hy)
    rw [norm_smul]
    exact add_le_add hn₂ (mul_le_mul_of_nonneg_left
      (hn₁.trans (mul_le_mul_of_nonneg_left hn₀ hC.le)) (norm_nonneg _))

theorem energy_of_number (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, Graph (numberOp hh U (k*(d/2+1))) x y →
      ∃ z, Graph (A.dyn.energy.power (k : ℝ)) x z ∧ ‖z‖ ≤ C * ‖y‖ := by
  let j := d/2 + 1
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun x y hy => ?_⟩
    rw [zero_mul] at hy
    rw [one_mul, (numberOp_zero hh U _ _).mp hy]
    exact ⟨x, (energy_zero _ _ _).mpr rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    obtain ⟨D, hD, hupper⟩ := h.wall.upper (k*j)
    let a := 1 - A.bottom
    refine ⟨C * (D + ‖a‖), by positivity, fun x y hy => ?_⟩
    rw [Nat.succ_mul] at hy
    obtain ⟨u,z,hu,hz,hnz⟩ := hupper x y hy
    obtain ⟨v,hv,hnv⟩ := number_mono hh U (Nat.le_add_right (k*j) j) hy
    have he : Graph A.dyn.energy.operator x (u - A.bottom • x) :=
      (A.shifted _ _).mpr (by rwa [sub_add_cancel])
    obtain ⟨w,hw,hnw⟩ := hbound _ _ (graph_add_smul hz hv a)
    refine ⟨w,(energy_succ A.dyn.positive k x w).mpr ⟨_,he,?_⟩,hnw.trans ?_⟩
    · rwa [show x + (u - A.bottom • x) = u + a • x by dsimp [a]; module]
    · rw [mul_assoc, add_mul]
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      exact add_le_add hnz (mul_le_mul_of_nonneg_left hnv (norm_nonneg _))

theorem domains (hn : 0 < g+s) (k : ℕ) :
    (A.dyn.energy.power (k : ℝ)).domain = (numberOp hh U (k*(d/2+1))).domain := by
  obtain ⟨_,_,h₁⟩ := h.number_of_energy hn k
  obtain ⟨_,_,h₂⟩ := h.energy_of_number k
  ext x
  rw [graphExists, graphExists]
  exact ⟨fun ⟨y,hy⟩ => (h₁ x y hy).imp fun _ h => h.1,
    fun ⟨y,hy⟩ => (h₂ x y hy).imp fun _ h => h.1⟩

/-- Every raw eigenvector has every number moment, including all ground directions. -/
theorem eigenvector (hn : 0 < g+s) {v : H.E} {e : ℝ} (hg : Graph A.raw v (e • v))
    (k : ℕ) : ∃ w, Graph (numberOp hh U k) v w := by
  have he : ∀ i : ℕ, ∃ w, Graph (A.dyn.energy.power (i : ℝ)) v w := by
    intro i
    induction i with
    | zero => exact ⟨v, (energy_zero _ _ _).mpr rfl⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      have hE : Graph A.dyn.energy.operator v ((e - A.bottom) • v) := by
        apply (A.shifted _ _).mpr
        rwa [sub_smul, sub_add_cancel]
      exact ⟨_, (energy_succ A.dyn.positive i v _).mpr
        ⟨_, hE, graph_add_smul hw hw (e - A.bottom)⟩⟩
  obtain ⟨w,hw⟩ := he k
  obtain ⟨_,_,hb⟩ := h.number_of_energy hn k
  obtain ⟨t,ht,_⟩ := hb _ _ hw
  obtain ⟨u,hu,_⟩ := number_mono hh U (show k ≤ k*(d/2+1) by
    rw [Nat.mul_succ]; omega) ht
  exact ⟨u,hu⟩

end FiniteModel
end QG.Oscillator
