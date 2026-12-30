import QG.Approximation.Regulators.StepOrder

/-! Comparison on maximal domains. Lift the flight through the graph identity for the actual subtraction. No continuity of a choice of PVM is needed. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n u p w : ℕ} {C κ M : ℝ} {D : ℕ → ℝ}
    {T : Entries n} {b : HilbertBasis (Occupation n) ℂ H.E}
    {A E : Spectrum H} {x y : H.E}

structure EnergyPowers (b : HilbertBasis (Occupation n) ℂ H.E) (u : ℕ)
    (D : ℕ → ℝ) (A : Spectrum H) : Prop where
  positive : A.nonnegative
  nonneg : ∀ p, 0 ≤ D p
  lower : ∀ p : ℕ, PowerEstimate A (numberScale b) p p (D p)
  upper : ∀ p : ℕ, PowerEstimate (numberScale b) A (u*p:ℕ) p (D p)

theorem add_input {T : PartialOp H} {v z : H.E} (hx : Graph T x y) (hv : Graph T v z) :
    Graph T (x+v) (y+z) :=
  Recognition.graphMem.mpr (T.graph.add_mem (Recognition.graphMem.mp hx) (Recognition.graphMem.mp hv))

theorem real_input {T : PartialOp H} (hx : Graph T x y) (a : ℝ) :
    Graph T (a • x) (a • y) :=
  Cutoffs.scaleGraph hx a

theorem eigen_power (hA : A.nonnegative) (hx : Graph A.operator x (κ • x)) (p : ℕ) :
    Graph (A.power p) x (((1+κ)^p) • x) := by
  induction p with
  | zero => rw [energy_zero,pow_zero,one_smul]
  | succ p ih =>
    rw [energy_succ hA]
    refine ⟨_,hx,?_⟩
    rw [pow_succ',mul_smul]
    simpa only [add_smul,one_smul] using real_input ih (1+κ)

theorem flight_commutes (E : Spectrum H) (ζ : Cutoffs.Date) (hx : Graph E.operator x y) :
    Graph E.operator (flight E ζ x) (flight E ζ y) := by
  have he : Graph (E.power ((1:ℕ):ℝ)) x (y+x) := by
    rw [Nat.cast_one,powerOne]; exact hx
  have hh := flight_power E ζ 1 he
  rwa [Nat.cast_one,map_add,powerOne] at hh

theorem shifted_flight_power (hA : A.nonnegative)
    (hs : ∀ v w, Graph E.operator v w ↔ Graph A.operator v (w + κ • v))
    (ζ : Cutoffs.Date) (p : ℕ) (hx : Graph (A.power p) x y) :
    Graph (A.power p) (flight E ζ x) (flight E ζ y) := by
  induction p generalizing x y with
  | zero => rw [energy_zero] at hx ⊢; rw [hx]
  | succ p ih =>
    obtain ⟨v,hv,hg⟩ := (energy_succ hA p _ _).mp hx
    have he := (hs x (v-κ • x)).mpr (by rwa [sub_add_cancel])
    have he' := (hs _ _).mp (flight_commutes E ζ he)
    rw [map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,sub_add_cancel] at he'
    rw [energy_succ hA]
    exact ⟨_,he',by rw [← map_add]; exact ih hg⟩

namespace EnergyPowers

variable (h : EnergyPowers b u D A)
include h

theorem graph_lower (hA : A.graphBound p x M) : InPower b p x (D p * M) := by
  obtain ⟨y,hy,hb⟩ := hA
  obtain ⟨z,hz,hb'⟩ := h.lower p _ _ hy
  exact ⟨z,hz,hb'.trans (mul_le_mul_of_nonneg_left hb (h.nonneg p))⟩

theorem graph_upper (hx : InPower b (u*p) x M) : A.graphBound p x (D p * M) := by
  obtain ⟨y,hy,hb⟩ := hx
  obtain ⟨z,hz,hb'⟩ := h.upper p _ _ hy
  exact ⟨z,hz,hb'.trans (mul_le_mul_of_nonneg_left hb (h.nonneg p))⟩

theorem eigen (hκ : |κ| ≤ C) (hx : Graph A.operator x (κ • x)) (hv : ‖x‖ = 1)
    (p : ℕ) : InPower b p x (D p * (1+C)^p) := by
  refine h.graph_lower ⟨_,eigen_power h.positive hx p,?_⟩
  rw [norm_smul,hv,mul_one,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (norm_one (α := ℝ)).le (Real.norm_eq_abs _ ▸ hκ))) p

theorem flow (he : E.nonnegative)
    (hs : ∀ v w, Graph E.operator v w ↔ Graph A.operator v (w + κ • v)) :
    FlightOrder b u (fun p => D p * D p) E := by
  refine ⟨he,fun p => mul_self_nonneg _,fun p ζ x Y hx => ?_⟩
  obtain ⟨y,hy,hb⟩ := h.graph_upper hx
  rw [mul_assoc]
  exact h.graph_lower ⟨_,shifted_flight_power h.positive hs ζ p hy,
    (flight_norm_le ..).trans hb⟩

end EnergyPowers
end QG.Approximation
