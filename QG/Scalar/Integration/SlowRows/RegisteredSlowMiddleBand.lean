import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleCut

/-! The occupation cutoff fixes the exact annular sector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Oscillator Fields
open private wickOccupation_total wickOccupationCut wickOccupationCut_apply wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private slowMiddleSum_comp_cut from QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleCut

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ} (S : Sectors H) (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (hpair : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  {ann : Set Space3} (ha : MeasurableSet ann) (hs : ∀ i, ∀ᵐ p ∂volume, p ∉ ann → e i p = 0)

include hs

private theorem slowMiddle_cut_comp_annular (M : ℕ) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)}
    (wickOccupationCut T M).comp P = P := by
  intro T P
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let K := wickOccupationCut T M
  have hPK : P.comp K = P := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change P (wickOccupationCut T M (T.V a w)) = P (T.V a w)
    rw [wickOccupationCut_apply]
    by_cases hCap : level a ≤ M
    · rw [ite_eq_left hCap]
    · rw [ite_eq_right hCap, map_zero]
      let Q := N.P (Ici (level a : ℝ))
      have hQ : Q (T.V a w) = T.V a w :=
        relativeEntry_wickOccupation_band_support S e he hpair ha hs a w
      have hEmpty : {(M : ℝ)} ∩ Ici (level a : ℝ) = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ici, notMem_empty, iff_false]
        rintro ⟨rfl, hp⟩
        exact hCap (by exact_mod_cast hp)
      symm
      calc
        _ = (P * Q) (T.V a w) := by
          change P (T.V a w) = P (Q (T.V a w))
          rw [hQ]
        _ = N.P ∅ (T.V a w) := by
          change (N.P {(M : ℝ)} * N.P (Ici (level a : ℝ))) (T.V a w) = _
          rw [← N.inter _ _ (measurableSet_singleton _) measurableSet_Ici, hEmpty]
        _ = 0 := (lawZero N MeasurableSet.empty _).mp measure_empty
  have hK : K.adjoint = K := wickOccupationCut_adjoint T M
  have hP : P.adjoint = P := N.symm _ (measurableSet_singleton _)
  have h := congrArg ContinuousLinearMap.adjoint hPK
  change (P.comp K).adjoint = P.adjoint at h
  rw [ContinuousLinearMap.adjoint_comp, hK, hP] at h
  exact h

/-- Equality of the two bounded operators after right compression to the
exact physical annular count. -/
theorem slowMiddle_sum_comp_annular (k M : ℕ) (i j l : Fin d) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)}
    (slowMiddleSum T k M i j l).comp P =
      ((slowThreeCreatorOp T M i j l).comp (slowMiddleDiagonal T k M)).comp P := by
  intro T P
  let K := wickOccupationCut T M
  have hKP : K.comp P = P := slowMiddle_cut_comp_annular S e he hpair ha hs M
  calc
    _ = (slowMiddleSum T k M i j l).comp (K.comp P) := by rw [hKP]
    _ = ((slowMiddleSum T k M i j l).comp K).comp P := rfl
    _ = _ := by rw [slowMiddleSum_comp_cut]

/-- The summed removal reads back the three ordinary creators on every
vector of the sharp annular sector, including those with no local quanta. -/
theorem slowMiddle_read_annular (k M : ℕ) (i j l : Fin d) (u : H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} u = u) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    (∑ q : Fin d, relativeEntry_countMiddle T (M+2) i (fun _ => 1)
      (slowMiddle T k M q j l ((relativeEntry_countMiddle T M q (fun _ => 1)).adjoint u))) =
      relativeEntry_countMiddle T (M+2) i (fun _ => 1)
        (relativeEntry_countMiddle T (M+2) j (fun _ => 1)
          (relativeEntry_countMiddle T (M+2) l (fun _ => 1) (slowMiddleDiagonal T k M u))) := by
  intro T
  have h := DFunLike.congr_fun (slowMiddle_sum_comp_annular S e he hpair ha hs k M i j l) u
  simpa only [ContinuousLinearMap.comp_apply, hu, slowMiddleSum_apply, slowThreeCreatorOp] using h

end QG.Scalar.Integration.RegisteredSplitting
