import QG.Scalar.Scattering.LateTime.Groups.LateRadialBand
import QG.Scalar.Scattering.LateTime.Groups.LateRadialScreen
import QG.Scalar.Scattering.Radial.RadialPhysicalSobolev

/-! A single squared error for all spin coordinates. It controls the
active column on an incident packet and its adjoint on the actual
outgoing angular density, independently of the radial width. -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private lowerClock_cartesianReturnLp_norm_le lowerClock_screenedColumns
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM lowerClock_restInput_sum_sq
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_restConjugate lowerClock_restConjugate_adjoint lowerClock_screenedConjugate
  from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private LowerClockCartesianL2 lowerClock_cartesianRow lowerClock_rawColumn
  lowerClock_conjugateColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

variable {c : Constants} {x : Realized c} {m n : ℕ}

private def lateRadialDefect (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    RadialProductL2 (activeSpectatorRestMeasure m n) →L[ℂ]
      RadialProductL2 (activeSpectatorRestMeasure m n) :=
  let A : RadialProductL2 (activeSpectatorRestMeasure m n) →L[ℂ]
      RadialProductL2 (activeSpectatorRestMeasure m n) := lowerClock_restConjugate c ϑ w m n t
  A - lateRadialProduct (μ := activeSpectatorRestMeasure m n) ϑ
    (measurable_fst.comp measurable_snd :
      Measurable (fun z : ActiveSpectatorRestBase m n => z.2.1)) w (t/c.hbar)

private theorem lateRadialDefect_adjoint (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    (lateRadialDefect c ϑ w m n t).adjoint = -lateRadialDefect c ϑ w m n t := by
  have aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {T S : E →L[ℂ] E} (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
      (T - S).adjoint = -(T - S) := by
    rw [map_sub,hT,hS]
    abel
  exact aux (E := RadialProductL2 (activeSpectatorRestMeasure m n))
    (T := lowerClock_restConjugate c ϑ w m n t)
    (lowerClock_restConjugate_adjoint c ϑ w m n t)
    (lateRadialProduct_adjoint (μ := activeSpectatorRestMeasure m n) ϑ
      (measurable_fst.comp measurable_snd :
        Measurable (fun z : ActiveSpectatorRestBase m n => z.2.1)) w (t/c.hbar))

def lateRadialError (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ)
    (U : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n)) : ℝ :=
  Real.sqrt (∑ k, ‖lateRadialDefect c ϑ w m n t (U k)‖^2)

/-- A first jet bound that gives an error at most D/N at every time
of absolute value at least ℏN³. The bound can vary with the packet. -/
def LateRadialJets (ϑ : Cutoff) (m n : ℕ)
    (U : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ a b μ E K : ℝ, ∃ M : Spins (2+m) → ActiveSpectatorRestBase m n → ℝ,
    0 < μ ∧ 0 < E ∧ 0 ≤ K ∧
    (∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K) ∧
    (∀ k, LateRadialBand ϑ (fun z => z.2.1) a b μ E (M k) (U k)) ∧
    volume.real (Icc (a-1) (b+1)) * (52 * K * (1+E/μ^2+2*E)^3)^2 *
      (∑ k, ∫ p, M k p ^ 2 ∂activeSpectatorRestMeasure m n) ≤ D^2

theorem LateRadialJets.le {ϑ : Cutoff} {w D t N : ℝ}
    {U : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n)}
    (h : LateRadialJets ϑ m n U D) (hw : WidthValid (some w))
    (hN : 1 ≤ N) (ht : N^3 ≤ |t/c.hbar|) :
    lateRadialError c ϑ w m n t U ≤ D / N := by
  obtain ⟨hD,a,b,μ,E,K,M,hμ,hE,hK,hc,hM,hd⟩ := h
  have hn := one_pos.trans_le hN
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_right hd (sq_nonneg N))
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  have h := (hM k).compare (measurable_fst.comp measurable_snd) hK hc hμ hE hw.1 hw.2 hN ht
  refine le_trans h ?_
  rw [div_pow]
  exact le_of_eq (by ring)

/-- Keep the actual dispersive multiplier, including on the narrow bands. -/
def lateRadialColumn (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n)
    (i : Spins (2+m)) (t : ℝ) : x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_cartesianRow c ϑ m n i).comp
    ((lateRadialScreen c ϑ w m n t).comp (lowerClock_restInputCLM ϑ m n a))

theorem lateRadialColumn_le (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n)
    (i : Spins (2+m)) (t : ℝ) (u : x.H.E) :
    ‖lowerClock_conjugateColumn ϑ w m n a i t u - lateRadialColumn ϑ w m n a i t u‖ ≤
      lateRadialError c ϑ w m n t (activeSpectatorRestHalfDensity ϑ m n u a) := by
  let U := lowerClock_restInputCLM ϑ m n a u
  let V := lowerClock_screenedConjugate c ϑ w m n t U - lateRadialScreen c ϑ w m n t U
  simp only [lowerClock_conjugateColumn, lateRadialColumn, comp_apply, ← map_sub]
  exact Real.le_sqrt_of_sq_le (lowerClock_cartesianReturnLp_norm_le c ϑ m n V.val V.property i)

theorem lateRawColumn_le (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (i : Spins (2+m))
    (u : x.H.E) : ‖lowerClock_rawColumn ϑ m n a i u‖ ≤ ‖u‖ := by
  let U := lowerClock_restInputCLM ϑ m n a u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (lowerClock_cartesianReturnLp_norm_le c ϑ m n U.val U.property i).trans
    (lowerClock_restInput_sum_sq ϑ m n u a)

/-- Move the radial difference to the actual angular output. The
testing packet is arbitrary and its derivatives never enter. -/
theorem lateRadialColumn_dual_le (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n)
    (i : Spins (2+m)) (t : ℝ) (v : x.H.E) (z : LowerClockCartesianL2 m n)
    (B : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n))
    (hB : ∀ y : lowerClock_screenedColumns m n,
      ⟪lowerClock_cartesianRow c ϑ m n i y,z⟫_ℂ = ∑ k, ⟪y.val k, B k⟫_ℂ) :
    ‖⟪lowerClock_conjugateColumn ϑ w m n a i t v - lateRadialColumn ϑ w m n a i t v,z⟫_ℂ‖ ≤
      ‖v‖ * lateRadialError c ϑ w m n t B := by
  let U := lowerClock_restInputCLM ϑ m n a v
  let T := lateRadialDefect c ϑ w m n t
  simp only [lowerClock_conjugateColumn,lateRadialColumn,comp_apply,← map_sub,hB]
  calc
    _ ≤ ∑ k, ‖⟪T (U.val k),B k⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖U.val k‖ * ‖T (B k)‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hT : T.adjoint = -T := lateRadialDefect_adjoint c ϑ w m n t
      have h (a b : RadialProductL2 (activeSpectatorRestMeasure m n)) :
          ‖⟪T a,b⟫_ℂ‖ ≤ ‖a‖ * ‖T b‖ := by
        rw [← T.adjoint_inner_right,hT,neg_apply,inner_neg_right,norm_neg]
        exact norm_inner_le_norm _ _
      exact h (U.val k) (B k)
    _ ≤ Real.sqrt (∑ k, ‖U.val k‖ ^ 2) * lateRadialError c ϑ w m n t B :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,lowerClock_restInput_sum_sq ϑ m n v a⟩)
      (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
