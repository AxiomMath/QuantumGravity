import QG.Witness.Histories

/-! A bounded test on the joint classical and quantum output can vary
weakly measurably with the entire record. Finite sections let us test
the full unit ball using finite partitions of the record. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H : Hilbert} {X ι : Type} [MeasurableSpace X]

def Ensemble.evaluate (V : Ensemble H X) (A : X → Op H) : ℂ :=
  ∫ x, (V.state x).read (A x) ∂V.law

def ReadingBound (V W : Ensemble H X) (δ : ℝ) : Prop :=
  ∀ A : X → Op H, (∀ u v, Measurable fun x => ⟪u,A x v⟫_ℂ) →
    (∀ x, ‖A x‖ ≤ 1) → ‖V.evaluate A - W.evaluate A‖ ≤ δ

private theorem finiteApprox (b : HilbertBasis ι ℂ H.E) (t : Finset ι)
    {A : X → Op H} (ha : ∀ u v, Measurable fun x => ⟪u,A x v⟫_ℂ) (hb : ∀ x, ‖A x‖ ≤ 1) :
    ∃ U : ℕ → SimpleFunc X (Op H), (∀ n x, ‖U n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (compress b t (A x))) := by
  let a := fun i j => SimpleFunc.approxOn _ (ha (b i) (b j)) Set.univ 0 (Set.mem_univ _)
  let F := fun n => ∑ i ∈ t, ∑ j ∈ t, (a i j n).map (fun c => c • matrixUnit b i j)
  let r := fun T : Op H => (max 1 ‖T‖)⁻¹ • T
  have hr : Continuous r := by
    exact ((continuous_const.max continuous_norm).inv₀
      (fun T => (zero_lt_one.trans_le (le_max_left _ ‖T‖)).ne')).smul continuous_id
  refine ⟨fun n => (F n).map r, fun n x => ?_, fun x => ?_⟩
  · rw [SimpleFunc.map_apply]
    unfold r
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_max_right _ _
  have h (i j) : Tendsto (fun n => a i j n x • matrixUnit b i j) atTop
      (𝓝 (⟪b i,A x (b j)⟫_ℂ • matrixUnit b i j)) :=
    (SimpleFunc.tendsto_approxOn (ha _ _) (Set.mem_univ _) (subset_closure
      (Set.mem_univ _))).smul_const _
  let eval : SimpleFunc X (Op H) →+ Op H := ⟨⟨fun f => f x,rfl⟩,fun _ _ => rfl⟩
  have hF : Tendsto (fun n => F n x) atTop (𝓝 (compress b t (A x))) := by
    change Tendsto (fun n => eval (F n)) _ _
    simp only [compressed,F,map_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => h i j
  have he : r (compress b t (A x)) = compress b t (A x) := by
    simp only [r,max_eq_left ((compressBound _ _ _).trans (hb x)), inv_one,one_smul]
  exact he ▸ (hr.tendsto _).comp hF

variable {V W : Ensemble H X} {δ : ℝ}

theorem readingBoundOfSimple (hs : ∀ A : SimpleFunc X (Op H),
    (∀ x, ‖A x‖ ≤ 1) → ‖V.evaluate A - W.evaluate A‖ ≤ δ) : ReadingBound V W δ := by
  intro A ha hb
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  let F := fun t x => compress b t (A x)
  have hl (B : Ensemble H X) : Tendsto (fun t => B.evaluate (F t)) atTop (𝓝 (B.evaluate A)) := by
    apply boundedIntegralLimit (c := 1)
    · intro t
      simp only [F,compressRead]
      exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
        (ha _ _).mul (B.readings _)
    · exact fun t x => (readBound _ _).trans ((compressBound _ _ _).trans (hb x))
    exact fun _ => densityLimit b _ _
  apply le_of_tendsto ((hl V).sub (hl W)).norm
  refine Eventually.of_forall fun t => ?_
  obtain ⟨U,hU,h⟩ := finiteApprox b t ha hb
  have hv (B : Ensemble H X) : Tendsto (fun n => B.evaluate (U n)) atTop (𝓝 (B.evaluate (F t))) := by
    apply boundedIntegralLimit (c := 1)
    · intro n
      apply measurableRead B.readings
      exact fun u v => ((U n).map (fun T : Op H => ⟪u,T v⟫_ℂ)).measurable
    · exact fun n x => (readBound _ _).trans (hU n x)
    exact fun x => ((readFunctional (B.state x)).continuous.tendsto _).comp (h x)
  exact le_of_tendsto ((hv V).sub (hv W)).norm (Eventually.of_forall fun n => hs (U n) (hU n))

end QG.Witness
