import QG.Scalar.Scattering.Collision.Generators.OrdinaryJetBound
import Mathlib.Analysis.Analytic.Uniqueness

/-! Transfer a nonzero action to an open part of an analytic family of
on-shell momenta. Squaring the common denominator gives a regular evaluation
of each cleared propagator even at the crossing points. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open private ClearedTreeVariable clearedTreePolynomial assignClearedTree eval_clearedTreePolynomial
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryJetBound

private theorem analytic_eval_at {σ : Type} {f : ℝ → σ → ℂ} {t : ℝ}
    (h : ∀ i, AnalyticAt ℝ (fun b => f b i) t) (P : MvPolynomial σ ℂ) :
    AnalyticAt ℝ (fun b => eval (f b) P) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (h i)

private theorem analytic_minkowski_at {f g : ℝ → Four} {t : ℝ} (hf : AnalyticAt ℝ f t)
    (hg : AnalyticAt ℝ g t) : AnalyticAt ℝ (fun b => minkowski (f b) (g b)) t := by
  have u : AnalyticAt ℝ (fun b => (f b).2) t := analyticAt_snd.comp hf
  have v : AnalyticAt ℝ (fun b => (g b).2) t := analyticAt_snd.comp hg
  have h := ((innerSL ℝ (E := Space3)).analyticAt_bilinear ((f t).2, (g t).2)).comp
    (f := fun b => ((f b).2, (g b).2)) (u.prod v)
  exact ((analyticAt_fst.comp hf).neg.mul (analyticAt_fst.comp hg)).add h

private theorem analytic_complex_at {f : ℝ → ℝ} {t : ℝ} (h : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun b => (f b : ℂ)) t :=
  (Complex.ofRealCLM.analyticAt _).comp h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def crossingScale (k : ι → Four) : ℝ :=
  ∏ A ∈ internal ι, squareMass k A ^ 2

omit [DecidableEq ι] in
private theorem crossingScale_ne {k : ι → Four} :
    crossingScale k ≠ 0 ↔ ∀ A ∈ internal ι, squareMass k A ≠ 0 := by
  simp [crossingScale, Finset.prod_ne_zero_iff]

private theorem analytic_crossing_scale (k : ℝ → ι → Four) {t : ℝ}
    (hk : ∀ i, AnalyticAt ℝ (fun b => k b i) t)
    (A : Finset ι) (ha : A ∈ internal ι) :
    AnalyticAt ℝ (fun b => crossingScale (k b) * (squareMass (k b) A)⁻¹) t := by
  have h (B : Finset ι) : AnalyticAt ℝ (fun b => squareMass (k b) B) t := by
    have hs := Finset.analyticAt_fun_sum B (fun i _ => hk i)
    exact analytic_minkowski_at hs hs
  have e (b : ℝ) : crossingScale (k b) * (squareMass (k b) A)⁻¹ =
      squareMass (k b) A * ∏ B ∈ (internal ι).erase A, squareMass (k b) B ^ 2 := by
    rw [crossingScale, ← Finset.mul_prod_erase _ _ ha]
    by_cases hn : squareMass (k b) A = 0
    · simp [hn]
    · field_simp
  simp_rw [e]
  exact (h A).mul (Finset.analyticAt_fun_prod _ fun B _ => (h B).pow 2)

/-- Given analytic momentum and polarization paths, a nonzero regular
value forces a nonzero regular value on every open parameter interval.
The paths can meet the singular locus between the two channels. -/
theorem tree_crossing (c : Constants) (k : ℝ → ι → Four) (u : ℝ → ι → Mode)
    (hk : ∀ t i, AnalyticAt ℝ (fun b => k b i) t)
    (hu : ∀ t i a d, AnalyticAt ℝ (fun b => (u b i).1 a d) t)
    (hs : ∀ t i, AnalyticAt ℝ (fun b => (u b i).2) t)
    {r : ℝ} (hr : ∀ A ∈ internal ι, squareMass (k r) A ≠ 0)
    (hn : tree c (k r) (u r) ≠ 0) {a d : ℝ} (had : a < d) :
    ∃ b ∈ Ioo a d, (∀ A ∈ internal ι, squareMass (k b) A ≠ 0) ∧
      tree c (k b) (u b) ≠ 0 := by
  let D (b : ℝ) := crossingScale (k b)
  let P (b : ℝ) := (D b : ℂ) * eval (assignClearedTree (k b) (u b) (D b))
    (clearedTreePolynomial ι c)
  have hP (b : ℝ) : P b ≠ 0 ↔ (∀ A ∈ internal ι, squareMass (k b) A ≠ 0) ∧
      tree c (k b) (u b) ≠ 0 := by
    unfold P
    rw [eval_clearedTreePolynomial, mul_ne_zero_iff, mul_ne_zero_iff]
    exact ⟨fun he => ⟨crossingScale_ne.mp (Complex.ofReal_ne_zero.mp he.1), he.2.2⟩,
      fun ⟨hz,ht⟩ => by
        have hD : (D b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (crossingScale_ne.mpr hz)
        exact ⟨hD,pow_ne_zero _ hD,ht⟩⟩
  have hA : AnalyticOnNhd ℝ P univ := by
    intro t _
    have sum (B : Finset ι) : AnalyticAt ℝ (fun b => ∑ i ∈ B, k b i) t :=
      Finset.analyticAt_fun_sum B fun i _ => hk t i
    have hD : AnalyticAt ℝ (fun b => (D b : ℂ)) t := analytic_complex_at
      (Finset.analyticAt_fun_prod _ fun B _ => (analytic_minkowski_at (sum B) (sum B)).pow 2)
    refine hD.mul (analytic_eval_at (f := fun b => assignClearedTree (k b) (u b) (D b)) ?_ _)
    intro i
    cases i with
    | scale => exact hD
    | momentum B j => exact analyticAt_const.mul (analytic_complex_at
        (analytic_minkowski_at (sum B) (g := fun _ => unit4 j) analyticAt_const))
    | propagator B =>
      by_cases hB : B ∈ internal ι
      · simp only [assignClearedTree, ite_eq_left hB]
        exact analytic_complex_at (analytic_crossing_scale k (hk t) B hB)
      · simp only [assignClearedTree, ite_eq_right hB]
        exact analyticAt_const
    | tensor i j l => exact hD.mul (hu t i j l)
    | scalar i => exact hD.mul (hs t i)
  by_contra h
  obtain ⟨s,hs'⟩ := nonempty_Ioo.mpr had
  have heq : P =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with b hb
    exact Classical.byContradiction fun hne => h ⟨b,hb,(hP b).mp hne⟩
  have hz := hA.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) heq
  exact (hP r).mpr ⟨hr,hn⟩ (congrFun hz r)

end QG.Scalar.Scattering
