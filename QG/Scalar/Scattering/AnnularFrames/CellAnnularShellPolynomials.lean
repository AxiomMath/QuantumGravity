import QG.Scalar.Scattering.AnnularFrames.CellAnnularPolynomialDensity
import QG.Boson.Coordinates
import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded polynomial tests in the original Cartesian shell waves. -/

noncomputable section

open Filter Set MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev ShellIndex (n : ℕ) := Fin n × Fin 3

private abbrev ShellPolynomial (n : ℕ) := MvPolynomial (ShellIndex n) ℂ

private abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private def shellBall (n : ℕ) (r : ℕ) : Set (Shell n) := Metric.closedBall 0 (r : ℝ)

private theorem shellBall_measurable (n r : ℕ) : MeasurableSet (shellBall n r) :=
  measurableSet_closedBall

attribute [local instance] Measure.Subtype.measureSpace

private instance (n r : ℕ) : CompactSpace (shellBall n r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private instance (n r : ℕ) : IsFiniteMeasure (volume : Measure (shellBall n r)) where
  measure_univ_lt_top := by
    rw [Measure.Subtype.volume_univ (shellBall_measurable n r).nullMeasurableSet]
    exact (isCompact_closedBall (0 : Shell n) (r : ℝ)).measure_lt_top

private def shellCoordinate (n : ℕ) (i : ShellIndex n) : C(Shell n, ℝ) :=
  ⟨fun k => k i.1 i.2,
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i.2).comp (continuous_apply i.1)⟩

private def ballCoordinate (n r : ℕ) (i : ShellIndex n) : C(shellBall n r, ℝ) :=
  (shellCoordinate n i).comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem ballCoordinate_separates (n r : ℕ) (x y : shellBall n r) (hxy : x ≠ y) :
    ∃ i, ballCoordinate n r i x ≠ ballCoordinate n r i y := by
  by_contra! h
  apply hxy
  apply Subtype.ext
  funext i
  apply PiLp.ext
  intro a
  exact h (i,a)

private def shellPolynomialFunction (n r : ℕ) (p : ShellPolynomial n) : Shell n → ℂ :=
  (shellBall n r).indicator (compactPolynomialEvaluation (shellCoordinate n) p)

private theorem shellPolynomialFunction_memLp (n r : ℕ) (p : ShellPolynomial n) :
    MemLp (shellPolynomialFunction n r p) 2 (volume : Measure (Shell n)) := by
  let f := compactPolynomialEvaluation (shellCoordinate n) p
  let g := compactPolynomialEvaluation (ballCoordinate n r) p
  let μ := (volume : Measure (Shell n)).restrict (shellBall n r)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Shell n) (r : ℝ)).measure_lt_top⟩
  rw [shellPolynomialFunction, memLp_indicator_iff_restrict (shellBall_measurable n r).nullMeasurableSet]
  apply MemLp.of_bound f.continuous.aestronglyMeasurable ‖g‖
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Shell n))) (s := shellBall n r)
    measurableSet_closedBall] with k hk
  have he : f k = g ⟨k,hk⟩ := by simp [f, g, compactPolynomialEvaluation_apply, ballCoordinate]
  rw [he]
  exact ContinuousMap.norm_coe_le_norm _ _

/-- The complex polynomial on a centred Cartesian product ball, extended
by zero, interpreted in Lebesgue shell L². -/
def shellPolynomialLp (n r : ℕ) : ShellPolynomial n →ₗ[ℂ] ShellL2 n where
  toFun p := (shellPolynomialFunction_memLp n r p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(shellPolynomialFunction_memLp n r (p + q)).coeFn_toLp,
      (shellPolynomialFunction_memLp n r p).coeFn_toLp,
      (shellPolynomialFunction_memLp n r q).coeFn_toLp,
      Lp.coeFn_add ((shellPolynomialFunction_memLp n r p).toLp _)
        ((shellPolynomialFunction_memLp n r q).toLp _)] with k h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    by_cases hk : k ∈ shellBall n r <;> simp [shellPolynomialFunction, hk]
  map_smul' a p := by
    apply Lp.ext
    filter_upwards [(shellPolynomialFunction_memLp n r (a • p)).coeFn_toLp,
      (shellPolynomialFunction_memLp n r p).coeFn_toLp,
      Lp.coeFn_smul a ((shellPolynomialFunction_memLp n r p).toLp _)] with k h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    by_cases hk : k ∈ shellBall n r <;> simp [shellPolynomialFunction, hk]

theorem shellPolynomialLp_ae (n r : ℕ) (p : ShellPolynomial n) :
    shellPolynomialLp n r p =ᵐ[volume] shellPolynomialFunction n r p :=
  (shellPolynomialFunction_memLp n r p).coeFn_toLp

private def shellRestricted (n r : ℕ) (u : ShellL2 n) :
    Lp ℂ 2 (volume : Measure (shellBall n r)) :=
  Lp.compMeasurePreserving Subtype.val (measurePreserving_subtype_coe measurableSet_closedBall)
    (((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u)

private theorem shellRestricted_ae (n r : ℕ) (u : ShellL2 n) :
    shellRestricted n r u =ᵐ[volume] fun k : shellBall n r => u k.val := by
  let h : MeasurePreserving (Subtype.val : shellBall n r → Shell n) volume
      ((volume : Measure (Shell n)).restrict (shellBall n r)) :=
    measurePreserving_subtype_coe measurableSet_closedBall
  let hu := (Lp.memLp u).mono_measure (Measure.restrict_le_self (s := shellBall n r))
  exact (Lp.coeFn_compMeasurePreserving (hu.toLp u) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp)

private theorem inner_shellPolynomialLp (n r : ℕ) (p : ShellPolynomial n) (u : ShellL2 n) :
    ⟪shellPolynomialLp n r p, u⟫_ℂ =
      ⟪ContinuousMap.toLp 2 volume ℂ (compactPolynomialEvaluation (ballCoordinate n r) p),
        shellRestricted n r u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ k in shellBall n r, ⟪compactPolynomialEvaluation (shellCoordinate n) p k, u k⟫_ℂ := by
      rw [← integral_indicator (shellBall_measurable n r)]
      apply integral_congr_ae
      filter_upwards [shellPolynomialLp_ae n r p] with k hk
      rw [hk]
      by_cases h : k ∈ shellBall n r <;> simp [shellPolynomialFunction, h]
    _ = ∫ k : shellBall n r, ⟪compactPolynomialEvaluation (ballCoordinate n r) p k, u k.val⟫_ℂ := by
      rw [← integral_subtype (shellBall_measurable n r)]
      apply integral_congr_ae
      exact Eventually.of_forall fun k => by
        simp only [compactPolynomialEvaluation_apply, ballCoordinate, ContinuousMap.comp_apply]
        rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume
        (compactPolynomialEvaluation (ballCoordinate n r) p), shellRestricted_ae n r u]
        with k h₁ h₂
      rw [h₁, h₂]

/-- Polynomial tests on bounded Cartesian balls are total in each original
Lebesgue shell. The radius and degree have no fixed global cutoff. -/
theorem eq_zero_of_shellPolynomialLp_orthogonal (n : ℕ) (u : ShellL2 n)
    (hu : ∀ r p, ⟪shellPolynomialLp n r p, u⟫_ℂ = 0) : u = 0 := by
  have hzero (r : ℕ) : shellRestricted n r u = 0 := by
    apply (compactPolynomialLp_dense volume (ballCoordinate n r) (ballCoordinate_separates n r)).eq_zero_of_inner_right ℂ
    intro p
    rw [← inner_shellPolynomialLp]
    exact hu r p
  have hae (r : ℕ) : ∀ᵐ k ∂(volume : Measure (Shell n)), k ∈ shellBall n r → u k = 0 := by
    apply (ae_restrict_iff' measurableSet_closedBall).mp
    apply (ae_restrict_iff_subtype measurableSet_closedBall).mpr
    have hz := shellRestricted_ae n r u
    rw [hzero] at hz
    filter_upwards [hz, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (shellBall n r)))]
      with k hk h₀
    exact hk.symm.trans h₀
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hae, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
    with k hk h₀
  obtain ⟨r, hr⟩ := exists_nat_ge ‖k‖
  exact (hk r (by simpa [shellBall, Metric.mem_closedBall, dist_zero_right] using hr)).trans
    h₀.symm

end QG.Scalar.Scattering.AnnularFrame
