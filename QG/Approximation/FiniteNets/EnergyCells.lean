import QG.Approximation.FiniteNets.MatrixCriteria

/-! Partition the whole energy axis at a positive mesh. The finite lines will be taken from the corresponding spectral projections, including the zero cell. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {e a t : ℝ} {x y : H.E}

def lowerTick (t e : ℝ) := (⌊e/t⌋₊ : ℝ) * t

theorem lowerTick_meas (t : ℝ) : Measurable (lowerTick t) := by
  unfold lowerTick
  fun_prop

@[simp] theorem lowerTick_zero (t : ℝ) : lowerTick t 0 = 0 := by simp [lowerTick]

theorem tick_bounds (ht : 0 < t) (he : 0 ≤ e) :
    0 ≤ lowerTick t e ∧ lowerTick t e ≤ e ∧ e < lowerTick t e + t := by
  unfold lowerTick
  refine ⟨by positivity,(le_div_iff₀ ht).mp (Nat.floor_le (by positivity)),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (e/t))

def InCell (E : Spectrum H) (t a : ℝ) (x : H.E) :=
  ∀ᵐ e ∂E.law x, lowerTick t e = a

def tickOp (E : Spectrum H) (t : ℝ) :=
  E.mult (fun e => (lowerTick t e : ℂ))

theorem InCell.graph (h : InCell E t a x) {f : ℝ → ℂ} (hf : Measurable f) :
    Graph (E.mult (f ∘ lowerTick t)) x (f a • x) :=
  (graphCongr E (hf.comp (lowerTick_meas t)) measurable_const
    (h.mono fun _ he => congrArg f he)).mpr (graphConst ..)

theorem InCell.tick (h : InCell E t a x) : Graph (tickOp E t) x ((a:ℂ) • x) :=
  h.graph freqMeas

theorem cell_iff : InCell E t a x ↔ Graph (tickOp E t) x ((a:ℂ) • x) := by
  refine ⟨InCell.tick,fun h => ?_⟩
  have hu := graphAdd (freqMeas.comp (lowerTick_meas t)) (measurable_const (a := -(a:ℂ)))
    h (graphConst E x _)
  rw [neg_smul,add_neg_cancel,graphZero E
    ((freqMeas.comp (lowerTick_meas t)).add measurable_const)] at hu
  exact hu.mono fun u h => Complex.ofReal_injective (sub_eq_zero.mp h)

theorem InCell.orthogonal {b : ℝ} (hx : InCell E t a x) (hy : InCell E t b y)
    (h : a ≠ b) : ⟪x,y⟫_ℂ = 0 := by
  have he := symmetricPair (realSymmetric E (lowerTick_meas t)) hx.tick hy.tick
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun hh => h (Complex.ofReal_injective hh))

theorem cell_vacuum {hbar : ℝ} (D : Dynamics H hbar) (t : ℝ) :
    InCell D.energy t 0 D.S.vacuum := by
  have hz : Graph D.energy.operator D.S.vacuum ((0:ℝ) • D.S.vacuum) := by
    rw [zero_smul]
    exact D.zero
  exact ((eigenLaw D.energy _ _).mp hz).mono fun e he => by rw [he,lowerTick_zero]

end QG.Approximation
