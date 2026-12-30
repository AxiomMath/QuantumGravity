import QG.Scalar.Fields.Energy.Traces.RegularCoherentIntegral
import QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
import QG.Scalar.Fields.Energy.Traces.RegularPlateauAbsorption
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact translated energy-fit form once its cut pair-removal analysis maps are supplied. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Scalar.Geometry.PriorGaussian

variable {H : Hilbert} (S : Sectors H) (P : DS.Modes)

/-- One quarter of the real Laplacian in the complex orthonormal coordinates,
with both real directions of each mode included. -/
def regularModeLaplacian (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (z : EuclideanSpace ℂ (Fin P.d)) : ℝ :=
  (1 / 4) * ∑ i : Fin P.d,
    let a : EuclideanSpace ℂ (Fin P.d) := WithLp.toLp 2 (Pi.single i 1)
    let b : EuclideanSpace ℂ (Fin P.d) := WithLp.toLp 2 (Pi.single i Complex.I)
    fderiv ℝ (fun q => fderiv ℝ B q a) z a +
      fderiv ℝ (fun q => fderiv ℝ B q b) z b

/-- The symbol `(1 - scale⁻² Δ_E) B` from the ordinary coherent prescription. -/
def regularFitLocalSymbol (scale : ℝ) (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (z : EuclideanSpace ℂ (Fin P.d)) : ℝ :=
  B z - (scale ^ 2)⁻¹ * regularModeLaplacian P B z


/-- A compactly supported (C^2) localization is enough to construct its
deconvolved coherent integral. -/
theorem regularFitLocalSymbol_integrable {scale : ℝ} (hs : scale ≠ 0)
    {B : EuclideanSpace ℂ (Fin P.d) → ℝ} (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B) :
    Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale B)) := by
  have hderiv : ContDiff ℝ 1 (fderiv ℝ B) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (by simpa only [one_add_one_eq_two] using hB) |>.2.2
  have hcont (a : EuclideanSpace ℂ (Fin P.d)) :
      Continuous fun z => fderiv ℝ (fun q => fderiv ℝ B q a) z a := by
    have h₁ : ContDiff ℝ 1 (fun q => fderiv ℝ B q a) :=
      hderiv.clm_apply contDiff_const
    exact (h₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply regularCoherentWeight_integrable P hs
  · exact hB.continuous.sub (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (hcont _).add (hcont _))))
  · apply hcomp.mono'
    intro z
    contrapose!
    intro hz
    have hzero (a : EuclideanSpace ℂ (Fin P.d)) :
        fderiv ℝ (fun q => fderiv ℝ B q a) z a = 0 := by
      have hz' : z ∉ tsupport (fun q => fderiv ℝ B q a) :=
        fun h => hz (tsupport_fderiv_apply_subset ℝ a h)
      rw [fderiv_of_notMem_tsupport ℝ hz']
      rfl
    rw [Function.notMem_support]
    simp [regularFitLocalSymbol, regularModeLaplacian, image_eq_zero_of_notMem_tsupport hz, hzero]

/-- Bundle the two removal factors, the incoming active-energy cutoff, and the
spatial translate into an analysis map. Its target has Lebesgue measure in (y). -/
abbrev RegularCutPairAnalysis (H : Hilbert) (ι : Type*) :=
  ι → ι → H.E →L[ℂ] Lp H.E 2 (volume : Measure Space3)

variable {ι : Type*} [Fintype ι]

private def translatedPairFit (M : Op H) (A : H.E →L[ℂ] Lp H.E 2 (volume : Measure Space3)) :
    Op H :=
  A.adjoint.comp ((M.compLpL 2 volume).comp A)

private theorem translatedPairFit_entry (M : Op H)
    (A : H.E →L[ℂ] Lp H.E 2 (volume : Measure Space3)) (u v : H.E) :
    ⟪u, translatedPairFit M A v⟫_ℂ = ∫ y : Space3, ⟪A u y, M (A v y)⟫_ℂ := by
  change ⟪u, A.adjoint (M.compLpL 2 volume (A v))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_compLpL (p := 2) (μ := volume) (A v)] with y hy
  rw [hy]

private theorem translatedPairFit_selfAdjoint (M : Op H) (hM : IsSelfAdjoint M)
    (A : H.E →L[ℂ] Lp H.E 2 (volume : Measure Space3)) :
    IsSelfAdjoint (translatedPairFit M A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (translatedPairFit M A u),
    translatedPairFit_entry, translatedPairFit_entry, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      hM.adjoint_eq]

/-- The cut free multiplier plus the sum of exact translated coherent pair
forms. Each supplied analysis map must implement the normalized cut removal
`[L_ik]_y η` on the installed sectors. -/
def regularCoherentFitSeed (scale : ℝ) (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale B)))
    (free : Op H) (A : RegularCutPairAnalysis H ι) : Op H :=
  free + ∑ i : ι, ∑ k : ι,
    translatedPairFit (regularCoherentIntegral S P _ hB) (A i k)

theorem regularCoherentFitSeed_entry (scale : ℝ) (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale B)))
    (free : Op H) (A : RegularCutPairAnalysis H ι) (u v : H.E) :
    ⟪u, regularCoherentFitSeed S P scale B hB free A v⟫_ℂ = ⟪u, free v⟫_ℂ +
      ∑ i : ι, ∑ k : ι, ∫ y : Space3,
        ⟪A i k u y, regularCoherentIntegral S P _ hB (A i k v y)⟫_ℂ := by
  simp only [regularCoherentFitSeed, add_apply, sum_apply,
    inner_add_right, inner_sum, translatedPairFit_entry]

theorem regularCoherentFitSeed_selfAdjoint (scale : ℝ) (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale B)))
    (free : Op H) (hfree : IsSelfAdjoint free) (A : RegularCutPairAnalysis H ι) :
    IsSelfAdjoint (regularCoherentFitSeed S P scale B hB free A) := by
  refine hfree.add ?_
  apply isSelfAdjoint_sum
  intro i _
  apply isSelfAdjoint_sum
  intro k _
  exact translatedPairFit_selfAdjoint _ (regularCoherentIntegral_selfAdjoint S P hB) (A i k)


private theorem translatedPairFit_comp (M : Op H)
    (A : H.E →L[ℂ] Lp H.E 2 (volume : Measure Space3)) (T : Op H)
    (hT : IsSelfAdjoint T) :
    translatedPairFit M (A.comp T) = T * translatedPairFit M A * T := by
  simp only [translatedPairFit, ContinuousLinearMap.adjoint_comp, hT.adjoint_eq,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- Applying a narrower energy cutoff to the complete bounded seed composes the
same cutoff with both cut removal analyses and sandwiches the free term. -/
theorem regularCoherentFitSeed_sandwich (scale : ℝ) (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale B)))
    (free T : Op H) (hT : IsSelfAdjoint T) (A : RegularCutPairAnalysis H ι) :
    T * regularCoherentFitSeed S P scale B hB free A * T =
      regularCoherentFitSeed S P scale B hB (T * free * T) (fun i k => (A i k).comp T) := by
  simp only [regularCoherentFitSeed, translatedPairFit_comp _ _ _ hT,
    mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]


/-- The coherent energy seed on the installed carrier, including the exact
cut free term. The analysis maps are indexed by the annular probes, which
may be a different finite family from the orthonormal coherent modes. -/
def regularInstalledEnergyFitSeed (c : Constants) (s : Schedule) (j : ℕ)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : EuclideanSpace ℂ (Fin P.d) → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) : Op H :=
  regularCoherentFitSeed S P (r j) B (regularFitLocalSymbol_integrable P
    (by unfold r; positivity) hB hcomp)
    (regularCoherentFitFree S c (s.band j) (r j) taper htaper wide j) A

theorem regularInstalledEnergyFitSeed_selfAdjoint (c : Constants) (s : Schedule) (j : ℕ)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : EuclideanSpace ℂ (Fin P.d) → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    IsSelfAdjoint (regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A) :=
  regularCoherentFitSeed_selfAdjoint S P _ _ _ _
    (regularCoherentFitFree_selfAdjoint ..) A


/-- The native narrow energy fit is obtained from the same wide seed by the
exact sandwich on the installed active-energy spectrum. -/
theorem regularInstalledEnergyFitSeed_narrow (c : Constants) (s : Schedule) (j : ℕ)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (small wide : Plateau)
    (hedge : 2 * small.edge j ≤ wide.edge j)
    (hunit : ∀ u, 0 ≤ taper u ∧ taper u ≤ 1)
    (hband : ∀ u, (s.band j) ^ 2 < r j * u → taper u = 0)
    (B : EuclideanSpace ℂ (Fin P.d) → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    let T := small.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    T * regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A * T =
      regularInstalledEnergyFitSeed S P c s j taper htaper small B hB hcomp
        (fun i k => (A i k).comp T) := by
  let D := (activeObservable c (s.band j) (r j)).spectral S
  let T := small.window D j 1
  have hT := (plateauWindow_spec small D j 1).1
  have hR : 0 < r j := by unfold r; positivity
  have hleg := regularCoherentFitFree_leg_bounds c hR taper hunit hband
  change T * regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A * T = _
  simp only [regularInstalledEnergyFitSeed]
  rw [regularCoherentFitSeed_sandwich S P _ _ _ _ T hT,
    regularCoherentFitFree_narrow S c _ _ taper htaper small wide j hedge
      (fun k => (hleg k).1) (fun k => (hleg k).2)]

end QG.Scalar.Fields
