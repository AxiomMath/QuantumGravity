import QG.Scalar.Scattering.Trees.Vertices.FiveBasis
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private theorem spatialPolarization_entry_real (T : Mat3) (i j : Index) :
    conj ((spatialPolarization T).1 i j) = (spatialPolarization T).1 i j := by
  induction i using Fin.cases with
  | zero => simp [spatialPolarization]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [spatialPolarization]
    | succ j => simp [spatialPolarization]

/-- The outgoing packet's trace factor is real at every momentum. -/
theorem fiveTrace_real (η : ℝ) (l : Fin 3) (k : Space3) (a : Component) :
    conj (traceWith (basisMode k a).1 (fiveScreen η (.inr l)).1) =
      traceWith (basisMode k a).1 (fiveScreen η (.inr l)).1 := by
  have hb (i j : Index) : conj ((basisMode k a).1 i j) = (basisMode k a).1 i j := by
    rcases a with ⟨b, c⟩ | a
    · exact spatialPolarization_entry_real _ i j
    · simp [basisMode, scalarMode]
  have hs (i j : Index) : conj ((fiveScreen η (.inr l)).1 i j) =
      (fiveScreen η (.inr l)).1 i j := by
    fin_cases l <;> exact spatialPolarization_entry_real _ i j
  simp only [traceWith, map_sum, map_mul, hb, hs]

/-- The ordered tree contraction against the two packet profiles with
their scalar envelopes removed. -/
def fiveKernel (c : Constants) (η : ℝ) : Shell 2 × Shell 3 → ℂ :=
  contraction (treeEntry c) (fun _ i => if allScalar i then 1 else 0)
    (fun q j => ∏ l, traceWith (basisMode (q l) (j l)).1 (fiveScreen η (.inr l)).1)

/-- The packets in `aroundFive` contribute their envelopes as one
nonnegative real factor multiplying the kernel. -/
theorem contraction_fiveKernel (c : Constants) {d η δ : ℝ} {u : Sector 2} {v : Sector 3}
    (h : aroundFive d η δ u v) :
    ∃ (A : Shell 2 → ℝ) (B : Shell 3 → ℝ), (∀ p, 0 ≤ A p) ∧ (∀ q, 0 ≤ B q) ∧
      0 < A (fiveIn d η) ∧ 0 < B (fiveOut d η) ∧
      ∀ z, contraction (treeEntry c) u v z =
        ((A z.1 * B z.2 : ℝ) : ℂ) * fiveKernel c η z := by
  obtain ⟨A, B, hu, hv, hA, hB, hAc, hBc⟩ := h.2.2.2.2
  refine ⟨A, B, hA, hB, hAc, hBc, fun z => ?_⟩
  simp only [fiveKernel, contraction, hu, hv, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : allScalar i
  · simp only [ite_eq_left hi, mul_one]
    ac_rfl
  · simp only [ite_eq_right hi, mul_zero]

/-- The central kernel value is the tree amplitude of the prescribed
incoming scalar modes and outgoing screen modes. -/
theorem fiveKernel_centre (c : Constants) (d η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    fiveKernel c η (fiveIn d η, fiveOut d η) =
      tree c (fiveShape d η) (fiveScreen η) := by
  let a : Fin 2 → Component → ℝ := fun _ t => if t = sc then 1 else 0
  let b : Fin 3 → Component → ℝ := fun l t =>
    (traceWith (basisMode (fiveOut d η l) t).1 (fiveScreen η (.inr l)).1).re
  have hb (l : Fin 3) (t : Component) :
      (b l t : ℂ) = traceWith (basisMode (fiveOut d η l) t).1 (fiveScreen η (.inr l)).1 :=
    Complex.conj_eq_iff_re.mp (fiveTrace_real η l (fiveOut d η l) t)
  have ha (i : Spins 2) : ((∏ l, a l (i l) : ℝ) : ℂ) =
      if allScalar i then 1 else 0 := by
    by_cases hi : allScalar i
    · simp [a, hi, show ∀ l, i l = sc from hi]
    · obtain ⟨l, hl⟩ := not_forall.mp (show ¬∀ l, i l = sc from hi)
      have hzero : (∏ l, a l (i l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (by simp [a, hl])
      simp only [hzero, Complex.ofReal_zero, ite_eq_right hi]
  have hin (l : Fin 2) :
      (∑ t : Component, a l t • basisMode (fiveIn d η l) t) = fiveScreen η (.inl l) := by
    simp [a, sc, basisMode, fiveScreen]
  have hout (l : Fin 3) :
      (∑ t : Component, b l t • basisMode (fiveOut d η l) t) = fiveScreen η (.inr l) := by
    calc
      _ = ∑ t : Component, conj (traceWith (basisMode (fiveOut d η l) t).1
          (fiveScreen η (.inr l)).1) • basisMode (fiveOut d η l) t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), fiveTrace_real]
        exact congrArg (fun w : ℂ => w • basisMode (fiveOut d η l) t) (hb l t)
      _ = _ := reconstruct_five d η hη l
  have hInput :
      Sum.elim (fun l => ∑ t : Component, a l t • basisMode (fiveIn d η l) t)
        (fun l => ∑ t : Component, b l t • basisMode (fiveOut d η l) t) = fiveScreen η := by
    funext l
    rcases l with l | l
    · exact hin l
    · exact hout l
  have hKernel : fiveKernel c η (fiveIn d η, fiveOut d η) =
      ∑ i : Spins 2, ∑ j : Spins 3,
        ((∏ l, b l (j l) : ℝ) : ℂ) * treeEntry c (fiveIn d η) (fiveOut d η) i j *
          ((∏ l, a l (i l) : ℝ) : ℂ) := by
    simp only [fiveKernel, contraction, map_prod, fiveTrace_real]
    simp_rw [ha, Complex.ofReal_prod, hb]
  rw [hKernel, ← tree_spin_expansion, fiveShape_signed, hInput]

end QG.Scalar.Scattering
