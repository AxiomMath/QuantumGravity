import QG.Scalar.Laboratory.Controls.LabAngleOpening
import QG.Scalar.Laboratory.Controls.Stamp
import QG.Witness.SpectralStock

/-! Read the actual failed flag on the native meter. The proof
retains the original alignment and occupation costs. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition

open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

private theorem labOpening_read_square_le_compl {H : Hilbert} {X : Type} [MeasurableSpace X]
    (M : Spectral H X) (ρ : State H) {G : Set X} (hG : MeasurableSet G)
    {f : X → ℂ} (hf : IsBoundedBorel f) (hNorm : ∀ x, ‖f x‖ ≤ 1)
    (hZero : ∀ x ∈ G, f x = 0) :
    probability ρ ((M.bounded f).adjoint * M.bounded f) ≤ 1 - probability ρ (M.P G) := by
  have hmul : (M.bounded f).adjoint * M.bounded f = M.bounded (star f * f) := by
    rw [boundedAdj M hf]
    exact ContinuousLinearMap.ext (boundedMul M (bbStar hf) hf)
  have h₁ := bbInt (stateLaw ρ M) (bbMul (bbStar hf) hf)
  have h₂ := bbInt (stateLaw ρ M) (indBB hG.compl)
  have hCmp : ∀ x, ((star f * f) x).re ≤ (ind Gᶜ x).re := by
    intro x
    change (conj (f x) * f x).re ≤ _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    by_cases hx : x ∈ G
    · simp [hZero x hx, ind, hx]
    · simp only [ind, Set.indicator_of_mem (mem_compl hx), Pi.one_apply, Complex.one_re]
      rw [Complex.normSq_eq_norm_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hNorm x) 2).trans_eq (one_pow 2)
  have hRe₁ : (∫ x, (star f * f) x ∂stateLaw ρ M).re =
      ∫ x, ((star f * f) x).re ∂stateLaw ρ M := (integral_re h₁).symm
  have hRe₂ : (∫ x, ind Gᶜ x ∂stateLaw ρ M).re =
      ∫ x, (ind Gᶜ x).re ∂stateLaw ρ M := (integral_re h₂).symm
  unfold probability
  rw [hmul, readSpectral ρ M (bbMul (bbStar hf) hf), hRe₁,
    readProjection ρ M hG, Complex.ofReal_re]
  calc
    _ ≤ ∫ x, (ind Gᶜ x).re ∂stateLaw ρ M := integral_mono h₁.re h₂.re hCmp
    _ = _ := by rw [← hRe₂, indIntegral _ hG.compl, Complex.ofReal_re, measureReal_compl hG]
                simp [Measure.real]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L : Pilot ι} {K : Hilbert}

/-- On the correct inner pass, the undesired native flag has zero
amplitude. Its total mass is bounded by the original meter miss. -/
theorem labOpeningAngle_badFlag_le (W : Dials A L) (ρ : State x.H) (s : Program)
    {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) :
    let B := if s.accept then W.joint.bounded (labOpeningAngleCos n S tag t)
      else W.joint.bounded (labOpeningAngleSin n S tag t)
    probability ρ (B.adjoint * B) ≤
      1 - probability ρ (W.joint.P
        {y | passes n y (targetRow S tag (fun _ => if s.accept then 1 else 0) t) 1}) := by
  have hs := labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one
  have hc := labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
  by_cases hp : s.accept = true
  · simp only [ite_eq_left hp]
    apply labOpening_read_square_le_compl W.joint ρ (measurableSet_passes n _ 1) hc
    · intro y
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · intro y hy
      rw [labOpeningAngle_inner hn hy, Real.cos_pi_div_two, Complex.ofReal_zero]
  · simp only [ite_eq_right hp]
    apply labOpening_read_square_le_compl W.joint ρ (measurableSet_passes n _ 1) hs
    · intro y
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    · intro y hy
      rw [labOpeningAngle_outer hn (disabledPilot n S t tag y hy), Real.sin_zero, Complex.ofReal_zero]

/-- Convert the original native pass confidence and blank rail event
into the actual failure bound. The two costs are charged on the same
stock and the same physical opening. -/
theorem labAngleOpening_fails (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) (s : Program) {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ)
    {δ β : ℝ} (P : Op x.H) (hBlank : A.check {a | ∀ i j, a (I i j) = 0} P)
    (hCost : 1 - probability σ P ≤ β)
    (hCover : covers W σ n (targetRow S tag (fun _ => if s.accept then 1 else 0) t) δ) :
    (labAngleOpening J W I hI hSpare σ n S tag t).fails s (β + (δ / (n+1)^8)^2) := by
  refine ⟨P, hBlank, ?_⟩
  have hb := (labOpeningAngle_badFlag_le W σ s hn S tag t).trans hCover
  change 1 - probability σ P + probability σ
    ((if s.accept then W.joint.bounded (labOpeningAngleCos n S tag t)
      else W.joint.bounded (labOpeningAngleSin n S tag t)).adjoint *
      (if s.accept then W.joint.bounded (labOpeningAngleCos n S tag t)
      else W.joint.bounded (labOpeningAngleSin n S tag t))) ≤ _
  exact add_le_add hCost hb

end QG.Scalar.Laboratory
