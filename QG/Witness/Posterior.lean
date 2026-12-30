import QG.Witness.MatrixState
import QG.Witness.MatrixDerivative

/-! A normal state over a classical record. Realize any sigma-additive
positive output matrix of the specified trace by measurable conditional
densities. The formula always integrates the unnormalized readings. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexOrder InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

structure Ensemble (K : Hilbert) (X : Type) [MeasurableSpace X] where
  law : Measure X
  normalized : IsProbabilityMeasure law
  state : X → Density K.E
  readings : ∀ T, Measurable fun x => (state x).read T

attribute [instance] Ensemble.normalized

variable {K : Hilbert} {X ι : Type} [MeasurableSpace X]

namespace Ensemble

variable (W : Ensemble K X)

def read (D : Set X) (T : Op K) : ℂ := ∫ x in D, (W.state x).read T ∂W.law

theorem readUnit (D : Set X) : W.read D 1 = (W.law.real D : ℂ) := by
  simp only [read, readOne, setIntegral_const, Complex.real_smul, mul_one]

theorem integrable (T : Op K) : Integrable (fun x => (W.state x).read T) W.law :=
  .of_bound (W.readings T).aestronglyMeasurable ‖T‖ (ae_of_all _ fun _ => readBound _ _)

theorem sections (b : HilbertBasis ι ℂ K.E) (D : Set X) (T : Op K) :
    Tendsto (fun s : Finset ι => ∑ i ∈ s, ∑ j ∈ s, ⟪b i,T (b j)⟫_ℂ * W.read D (matrixUnit b i j))
      atTop (𝓝 (W.read D T)) := by
  let _ := Registration.countableBasisIndex b
  apply (boundedIntegralLimit (μ := W.law.restrict D)
    (F := fun s x => (W.state x).read (compress b s T))
    (f := fun x => (W.state x).read T) (c := ‖T‖) (fun _ => W.readings _)
    (fun s _ => (readBound _ _).trans (compressBound b s T))
    (fun _ => densityLimit b _ _)).congr
  intro s
  have hi (i j) := ((W.integrable (matrixUnit b i j)).integrableOn (s := D)).const_mul
    ⟪b i,T (b j)⟫_ℂ
  simp only [compressRead]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun _ _ => hi i _]
  simp only [integral_const_mul,read]

end Ensemble

variable (b : HilbertBasis ι ℂ K.E) {μ : Measure X} [IsProbabilityMeasure μ]

/-- A single measurable exception, independent of the test. On that set
use any one value already attained on the conull set. -/
private theorem chooseDensities {Q : X → Matrix ι ι ℂ}
    (hm : ∀ i j, Measurable (fun x => Q x i j))
    (hq : ∀ᵐ x ∂μ, (Q x).PosSemidef ∧ HasSum (fun i => (Q x i i).re) 1) :
    ∃ σ : X → Density K.E, (∀ T, Measurable fun x => (σ x).read T) ∧
      ∀ᵐ x ∂μ, ∀ i j, (σ x).read (matrixUnit b i j) = Q x i j := by
  classical
  obtain ⟨x₀,h₀⟩ := hq.exists
  obtain ⟨E,hsub,hE,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  let t : X → X := E.piecewise (fun _ => x₀) id
  have ht : Measurable t := measurable_const.piecewise hE measurable_id
  have he (x) : (Q (t x)).PosSemidef ∧ HasSum (fun i => (Q (t x) i i).re) 1 := by
    by_cases hx : x ∈ E
    · rw [show t x = x₀ from Set.piecewise_eq_of_mem _ _ _ hx]
      exact h₀
    rw [show t x = x from Set.piecewise_eq_of_notMem _ _ _ hx]
    exact Classical.byContradiction fun h => hx (hsub h)
  choose σ hs using fun x => densityOfMatrix b (he x).1 (he x).2
  refine ⟨σ,fun T => measurableAtBasis b (fun i j => ?_)
    (A := fun _ => T) (fun _ _ => measurable_const), ?_⟩
  · simp only [hs]
    exact (hm i j).comp ht
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ E by simpa [ae_iff] using hnull] with x hx i j
  rw [hs, show t x = x from Set.piecewise_eq_of_notMem _ _ _ hx]

/-- No absolute continuity or conditional kernels are needed from the
caller. The trace relation forces absolute continuity on each entry. -/
theorem posterior (C : Set X → Matrix ι ι ℂ)
    (ha : ∀ i j, SigmaAdditive (fun D => C D i j))
    (hp : ∀ D, MeasurableSet D → (C D).PosSemidef)
    (ht : ∀ D, MeasurableSet D → HasSum (fun i => (C D i i).re) (μ.real D)) :
    ∃ W : Ensemble K X, W.law = μ ∧
      ∀ D, MeasurableSet D → ∀ i j, W.read D (matrixUnit b i j) = C D i j := by
  let _ := Registration.countableBasisIndex b
  have hn (i j) (D : Set X) (hd : MeasurableSet D) (hz : μ D = 0) : C D i j = 0 := by
    let A : QG.Kernel ι := ⟨C D,hp D hd⟩
    have hl : ‖A.vector i‖ ^ 2 ≤ μ.real D := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), QG.Kernel.inner_vector]
      exact ((ht D hd).summable.le_tsum i fun k _ =>
        (Complex.le_def.mp ((hp D hd).diag_nonneg (i := k))).1).trans_eq (ht D hd).tsum_eq
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hl
    have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _)))
    change A.matrix i j = 0
    rw [← QG.Kernel.inner_vector,hv,inner_zero_left]
  choose f hm hi he using fun i j => scalarDerivative (ha i j) (hn i j)
  let Q := fun x => Matrix.of fun i j => f i j x
  have hq (D) (hd : MeasurableSet D) : matrixIntegral (μ.restrict D) Q = C D :=
    Matrix.ext (fun i j => he i j D hd)
  have hpos := positiveMatrixDerivative (Q := Q) hi
    (fun D hd => (hq D hd).symm ▸ hp D hd)
  have htr : ∀ᵐ x ∂μ, HasSum (fun i => (Q x i i).re) 1 := by
    apply traceDerivative (g := fun i x => (f i i x).re) (fun i => (hi i i).re)
    · intro i
      exact hpos.mono fun x hx => (Complex.le_def.mp (hx.diag_nonneg (i := i))).1
    intro D hd
    apply (ht D hd).congr_fun
    intro i
    simp_rw [← RCLike.re_eq_complex_re]
    rw [integral_re (hi i i).integrableOn, he _ _ D hd]
  obtain ⟨σ,hs,heq⟩ := chooseDensities b (Q := Q) hm (hpos.and htr)
  refine ⟨⟨μ,inferInstance,σ,hs⟩,rfl,fun D hd i j => ?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae (heq.mono fun x hx => hx i j))).trans (he i j D hd)

end QG.Witness
