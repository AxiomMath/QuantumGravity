import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit
import QG.Scalar.Geometry.Dirichlet.SpatialLpJets

/-! Uniform scalar gradient estimates from a smooth family of translation operators. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private spatialWordParameter spatialWordParameter_contDiffOn spatialWordParameter_slice
  from QG.Scalar.Geometry.Radial.Regularity.RadialRateOrbitWords
open private spatialWord_of_shift from QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryPhysicalWords

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_frame_time_scalar_words {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {I K : Set E} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (U : E × Space3 → A →L[ℝ] ScalarCompletion 2)
    (hu : ContDiffOn ℝ 13 U (I ×ˢ univ)) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ v : A, ∀ f : Function3, ContDiff ℝ ∞ f →
      (∀ x r : Space3, scalarDerivativeBCF [] (by simp) (U (q,x) v) r = f (r+x)) →
      (∀ i, SpatialLpJets 2 13 (partialD f i)) ∧
      ∀ i : Axis, ∀ a : List Axis, a.length ≤ 13 →
        lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ C * ‖v‖ := by
  classical
  let V : Set (Space3 × E) := univ ×ˢ I
  have hV : IsOpen V := isOpen_univ.prod hI
  let G (p : Space3 × E) := U (p.2, p.1)
  have hSwap : ContDiff ℝ 13 (fun p : Space3 × E => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hG : ContDiffOn ℝ 13 G V :=
    hu.comp hSwap.contDiffOn (fun _ hp => ⟨hp.2, mem_univ _⟩)
  let W (l : List Axis) (q : E) := spatialWordParameter G l (0, q)
  have hOrder (l : List Axis) (hl : l.length ≤ 13) :
      ContDiffOn ℝ (l.length : ℕ) G V := hG.of_le (by exact_mod_cast hl)
  have hCont (l : List Axis) (hl : l.length ≤ 13) : ContinuousOn (W l) K := by
    have hWord : ContDiffOn ℝ 0 (spatialWordParameter G l) V :=
      spatialWordParameter_contDiffOn hV l 0 (by simpa only [Nat.zero_add] using hOrder l hl)
    have hPoint : Continuous (fun q : E => ((0 : Space3), q)) := continuous_const.prodMk continuous_id
    exact hWord.continuousOn.comp hPoint.continuousOn (fun q hq => ⟨mem_univ _, hKI hq⟩)
  let word (o : Orders 13) := List.ofFn o.2
  have hLen (o : Orders 13) : (word o).length ≤ 13 := by
    simpa only [word, List.length_ofFn, Nat.lt_succ_iff] using o.1.isLt
  choose B hB using fun o : Orders 13 =>
    hK.exists_bound_of_continuousOn (f := W (word o)) (hCont (word o) (hLen o))
  let C : ℝ := ∑ o : Orders 13, max 0 (B o)
  have hC : 0 ≤ C := Finset.sum_nonneg fun o _ => le_max_left 0 (B o)
  have hBound (l : List Axis) (hl : l.length ≤ 13) (q : E) (hq : q ∈ K) : ‖W l q‖ ≤ C := by
    let o : Orders 13 := ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩
    have ho : word o = l := List.ofFn_get l
    rw [← ho]
    exact ((hB o q hq).trans (le_max_right 0 (B o))).trans
      (Finset.single_le_sum (fun p _ => le_max_left 0 (B p)) (Finset.mem_univ o))
  refine ⟨C, hC, ?_⟩
  intro q hq v f hf he
  have hqI := hKI hq
  have hqV : ((0 : Space3), q) ∈ V := ⟨mem_univ _, hqI⟩
  let H (x : Space3) := G (x, q)
  have hRep (l : List Axis) (hl : l.length ≤ 13) :
      spatialDerivative f l = ⇑(scalarDerivativeBCF [] (by simp) (W l q v)) := by
    have hSection : ContDiff ℝ (l.length : ℕ) (fun x : Space3 => (x, q)) :=
      contDiff_id.prodMk contDiff_const
    have hH : ContDiff ℝ (l.length : ℕ) H :=
      contDiffOn_univ.mp ((hOrder l hl).comp hSection.contDiffOn (fun x _ => ⟨mem_univ x, hqI⟩))
    have hSlice : spatialDifferentialWord H l 0 = W l q :=
      spatialWordParameter_slice l hV (hOrder l hl) q 0 hqV
    funext r
    let L : (A →L[ℝ] ScalarCompletion 2) →L[ℝ] ℝ :=
      ((BoundedContinuousFunction.evalCLM ℝ r).comp (scalarDerivativeBCF [] (by simp))).comp
        (ContinuousLinearMap.apply ℝ (ScalarCompletion 2) v)
    have hFn : L ∘ H = fun x => f (r+x) := funext fun x => he x r
    change spatialDerivative f l r = L (W l q)
    calc
      _ = spatialDifferentialWord (L ∘ H) l 0 := by
        rw [hFn, spatialWord_of_shift]
        simp only [add_zero]
      _ = L (spatialDifferentialWord H l 0) := spatialDifferentialWord_clm_at L l hH.contDiffAt
      _ = _ := congrArg L hSlice
  have hDerivative (i : Axis) (a : List Axis) (ha : a.length ≤ 13) :
      MemLp (spatialDerivative (partialD f i) a) 2 volume ∧
      lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ C * ‖v‖ := by
    have hAppend : spatialDerivative (partialD f i) a = spatialDerivative f (a ++ [i]) := by
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    obtain ⟨j, l, hCons⟩ := List.exists_cons_of_ne_nil (l := a ++ [i]) (by simp)
    have hl : l.length ≤ 13 := by
      have hlen := congrArg List.length hCons
      simp at hlen
      omega
    have hRead : spatialDerivative f (j :: l) = ⇑(scalarDerivativeBCF [j] (by simp) (W l q v)) := by
      change partialD (spatialDerivative f l) j = _
      rw [hRep l hl, scalarDerivativeBCF_partialD]
    rw [hAppend, hCons, hRead]
    have hAE := scalarDerivativeBCF_ae_L2 [j] (by simp) (by simp) (W l q v)
    refine ⟨(Lp.memLp _).ae_eq hAE.symm, ?_⟩
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hAE, ← Lp.norm_def]
    exact (scalarDerivativeL2_bound [j] (by simp) (by simp) (W l q v)).trans
      (((W l q).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hBound l hl q hq) (norm_nonneg v)))
  refine ⟨fun i => ⟨fun n => partialD_smooth (hf.of_le (by simp)) i, ?_⟩, ?_⟩
  · exact fun a ha => (hDerivative i a ha).1
  · exact fun i a ha => (hDerivative i a ha).2

end QG.Scalar.Fields
