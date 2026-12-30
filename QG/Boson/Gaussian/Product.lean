import QG.Boson.Cylinder
import QG.Boson.Cyclic
import Mathlib.Probability.Independence.InfinitePi

/-! Countable product of the standard real Gaussian laws. The total
family consists of bounded Borel functions of finitely many coordinates. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson.Gaussian
open ScalarModel Recognition

def law : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure law := by unfold law; infer_instance

def coords (n : ℕ) (x : ℕ → ℝ) (i : Fin n) : ℝ := x i.val

theorem preserving (n : ℕ) : MeasurePreserving (coords n) law (gaussLaw 0) where
  measurable := Measurable.of_eval fun i => measurable_pi_apply _
  map_eq := by
    unfold law coords
    rw [Measure.map_infinitePi_infinitePi_of_inj (Fin.val_injective (n := n)),
      Measure.infinitePi_eq_pi]
    rfl

theorem integral_coords {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} (hf : AEStronglyMeasurable f (gaussLaw 0)) :
    (∫ x, f (coords n x) ∂law) = ∫ x, f x ∂gaussLaw 0 := by
  have hp := preserving n
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

abbrev Tests := Σ n : ℕ, {f : (Fin n → ℝ) → ℂ // IsBoundedBorel f}

def vector (u : Tests) : Lp ℂ 2 law := sqRep law (u.2.val ∘ coords u.1)

theorem vector_ae (u : Tests) : ⇑(vector u) =ᵐ[law] u.2.val ∘ coords u.1 :=
  sqCoe (bbLp law (bb_comp u.2.property (preserving u.1).measurable))

private theorem zero_on_cylinders {g : Lp ℂ 2 law} (hg : ∀ u, ⟪vector u,g⟫_ℂ = 0)
    (n : ℕ) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    (∫ x in coords n ⁻¹' B, g x ∂law) = 0 := by
  let u : Tests := ⟨n,ind B,indBB hB⟩
  rw [← integral_indicator ((preserving n).measurable hB), ← hg u, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae u] with x hx
  rw [hx, RCLike.inner_apply]
  by_cases h : coords n x ∈ B <;> simp [u,ind,h]

theorem total : Total vector := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro g hg
  have hi : Integrable (fun x => g x) law := (Lp.memLp g).integrable (by norm_num)
  have hz (u : Tests) : ⟪vector u,g⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨u,rfl⟩))
  have h0 : (∫ x, g x ∂law) = 0 := by
    simpa using zero_on_cylinders hz 0 Set.univ MeasurableSet.univ
  apply Lp.ext
  refine EventuallyEq.trans (hi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_) (Lp.coeFn_zero _ _ _).symm
  intro s hs _
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => (∫ x in t, g x ∂law) = 0)
    (generateFrom_measurableCylinders (α := fun _ : ℕ => ℝ)).symm
    isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_ s hs
  · intro t ht
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp ht
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range I
    let r (x : Fin n → ℝ) (i : I) := x ⟨i.val, Finset.mem_range.mp (hn i.property)⟩
    have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
    exact zero_on_cylinders hz n (r ⁻¹' B) (hr hB)
  · intro t ht h
    rw [setIntegral_compl ht hi, h0, h, sub_zero]
  · intro f hd hm h
    rw [integral_iUnion hm hd hi.integrableOn]
    simp only [h, tsum_zero]

end QG.Boson.Gaussian
