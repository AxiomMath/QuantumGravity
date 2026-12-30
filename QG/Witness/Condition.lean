import QG.Witness.HistoryBounds

/-! Condition on any positive event of the final record, retaining
the whole record or forgetting it and reading only the joint state. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {D : Set X}

namespace Ensemble
variable (V : Ensemble H X)

/-- Forget the classical record, even for a non-atomic law. -/
theorem averageExists :
    ∃ ρ : State H, ∀ T, ρ.read T = V.read Set.univ T := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  let Q := fun x => Matrix.of fun i j => (V.state x).read (matrixUnit b i j)
  have hi (i j) : Integrable (fun x => Q x i j) V.law := V.integrable _
  have hp (x) : (Q x).PosSemidef := entryPositive b (V.state x).trace_one.summable
  have ht (x) : HasSum (fun i => (Q x i i).re) 1 := traceAtBasis b (V.state x).trace_one
  have hb (s : Finset ι) (x : X) : ‖∑ i ∈ s, (Q x i i).re‖ ≤ 1 := by
    have hn (i) : 0 ≤ (Q x i i).re := (Complex.le_def.mp ((hp x).diag_nonneg (i := i))).1
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hn i))]
    exact ((ht x).summable.sum_le_tsum _ (fun i _ => hn i)).trans_eq (ht x).tsum_eq
  have hs : HasSum (fun i => (matrixIntegral V.law Q i i).re) 1 := by
    have h := boundedIntegralSum (μ := V.law) (F := fun i x => (Q x i i).re)
      (fun i => (V.readings (matrixUnit b i i)).re) hb ht
    simpa only [matrixIntegral,Matrix.of_apply,← RCLike.re_eq_complex_re,integral_re (hi _ _),
      integral_const,probReal_univ,one_smul] using h
  obtain ⟨ρ,hρ⟩ := densityOfMatrix b (positiveIntegral hi hp) hs
  have he (i j) : V.read Set.univ (matrixUnit b i j) = ρ.read (matrixUnit b i j) := by
    rw [read,setIntegral_univ,hρ]
    rfl
  refine ⟨ρ,fun T => tendsto_nhds_unique (densityLimit b ρ T) ?_⟩
  simpa only [compressRead,he] using V.sections b Set.univ T

def average : State H := V.averageExists.choose

theorem averageRead (T : Op H) : V.average.read T = V.read Set.univ T :=
  V.averageExists.choose_spec T

def condition (D : Set X) (hp : 0 < V.law.real D) : Ensemble H X where
  law := ProbabilityTheory.cond V.law D
  normalized := ProbabilityTheory.cond_isProbabilityMeasure
    (fun he => hp.ne' (by rw [measureReal_def,he,ENNReal.toReal_zero]))
  state := V.state
  readings := V.readings

theorem conditionRead (hp : 0 < V.law.real D) (hd : MeasurableSet D) (A : X → Op H) :
    V.law.real D • (V.condition D hp).evaluate A = V.evaluate (D.indicator A) := by
  have he (x) : (V.state x).read (D.indicator A x) =
      D.indicator (fun y => (V.state y).read (A y)) x := by
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    simp [Set.indicator_of_notMem hx,Density.read]
  simp only [evaluate,condition,ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,he,integral_indicator hd]
  exact smul_inv_smul₀ hp.ne' _

theorem conditionalAverage (hp : 0 < V.law.real D) (hd : MeasurableSet D) (T : Op H) :
    V.read D T = V.law.real D • (V.condition D hp).average.read T := by
  rw [← V.evaluateOn hd,← V.conditionRead hp hd,averageRead,read,setIntegral_univ]
  rfl

theorem evaluateBound {A : X → Op H} (hb : ∀ x, ‖A x‖ ≤ 1) : ‖V.evaluate A‖ ≤ 1 := by
  simpa only [evaluate,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := V.law) (f := fun x => (V.state x).read (A x))
      (ae_of_all _ fun x => (readBound _ _).trans (hb x)))

end Ensemble

namespace ReadingBound
variable {V W : Ensemble H X} {δ p : ℝ} (h : ReadingBound V W δ)
include h

theorem average : predual V.average W.average ≤ δ := by
  apply csSup_le (Set.nonempty_of_mem (zeroReading _ _))
  rintro _ ⟨T,_,ht,rfl⟩
  rw [Ensemble.averageRead,Ensemble.averageRead]
  exact h.event .univ ht

theorem condition (hd : MeasurableSet D) (hp : 0 < p)
    (hv : p ≤ V.law.real D) (hw : p ≤ W.law.real D) :
    ReadingBound (V.condition D (hp.trans_le hv)) (W.condition D (hp.trans_le hw)) (2*δ/p) := by
  intro A ha hb
  have hi : ‖V.evaluate (D.indicator A) - W.evaluate (D.indicator A)‖ ≤ δ := by
    apply h _ _ (fun x => (norm_indicator_le_norm_self _ _).trans (hb x))
    intro u v
    have he (x) : ⟪u,D.indicator A x v⟫_ℂ = D.indicator (fun y => ⟪u,A y v⟫_ℂ) x := by
      by_cases hx : x ∈ D <;> simp [hx]
    simp_rw [he]
    exact (ha u v).indicator hd
  rw [← V.conditionRead (hp.trans_le hv) hd,← W.conditionRead (hp.trans_le hw) hd] at hi
  rw [le_div_iff₀ hp,mul_comm]
  apply (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
  conv_lhs => lhs; rw [← Real.norm_of_nonneg (hp.le.trans hv)]
  rw [← norm_smul,smul_sub,two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (W.law.real D • (W.condition D (hp.trans_le hw)).evaluate A) _).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  have hm := h.records hd
  exact add_le_add hi ((mul_le_of_le_one_right (abs_nonneg _)
    (Ensemble.evaluateBound _ hb)).trans (by linarith [abs_nonneg (V.law.real D - W.law.real D)]))

end ReadingBound
end QG.Witness
