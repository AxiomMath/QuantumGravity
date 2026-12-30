import QG.Scalar.Scattering.DatedPackets.DatedGapContact

/-! Square integrability and daughter screening for the complete dated gap row. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_fst_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private orderedPlaneCoefficient planeCoefficient_left planeCoefficient_right
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

private theorem gapBlock_memLp (K : SplitPlane → ℂ)
    (B : Lp ℂ 2 (incidentMeasure spectator) →L[ℂ] Lp ℂ 2 (splitMeasure spectator))
    (hB : ∀ f : Lp ℂ 2 (incidentMeasure spectator),
      B f =ᵐ[splitMeasure spectator] fun z => K z.1 * f (z.1.1 + z.1.2, z.2))
    {g : Space3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun k : Shell 2 => K (k 0, k 1) * g (k 0 + k 1)) 2 volume := by
  have hg' := hg.comp_measurePreserving unitIncident_fst_preserving
  let f := hg'.toLp (g ∘ Prod.fst)
  have hf := (splitIncident_quasiPreserving spectator).ae_eq_comp hg'.coeFn_toLp
  have hRow : B f =ᵐ[splitMeasure spectator] fun z => K z.1 * g (z.1.1 + z.1.2) := by
    filter_upwards [hB f, hf] with z hz h
    change f (z.1.1 + z.1.2, z.2) = g (z.1.1 + z.1.2) at h
    exact hz.trans (congrArg (K z.1 * ·) h)
  have hUnit : MeasurePreserving (fun z : SplitPlane => (z, ())) volume (splitMeasure spectator) :=
    ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac ()).symm⟩
  exact ((Lp.memLp (B f)).ae_eq hRow).comp_measurePreserving (hUnit.comp pairMomenta_preserving)

private theorem planeTerm_memLp (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (x y t : Component) {g : Space3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun k : Shell 2 => orderedPlaneCoefficient c cut D n (k 0, k 1) x y t *
      g (k 0 + k 1)) 2 volume := by
  rcases x with ⟨u,v⟩ | ⟨⟩ <;> rcases y with ⟨w,b⟩ | ⟨⟩ <;> rcases t with ⟨i,j⟩ | ⟨⟩
  all_goals try
    simp only [orderedPlaneCoefficient, zero_mul]
    exact MemLp.zero
  · obtain ⟨C, hC, hV⟩ := rareReturn_tensorTensorScreened_bound c
    exact gapBlock_memLp _ _
      (rareReturn_gapVertexBlock_ae spectator cut D n _
        (rareReturn_tensorTensorScreened_measurable c i j (tt u v) (tt w b))
        C hC (hV cut D n i j (tt u v) (tt w b))) hg
  · exact gapBlock_memLp _ _ (rareReturn_gapMixedBlock_ae spectator c cut D n u v) hg
  · exact gapBlock_memLp _ _ (rareReturn_tensorScalarBlock_ae spectator c cut D n i j) hg

/-- The full incident wave produces a square-integrable ordered row on both
daughter legs at every shell index. -/
theorem datedGap_ordered {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    Ordered (datedGapRow c cut D n (S.wave 1 v)) := by
  refine ⟨fun b => ?_, ae_of_all _ fun k b j => ?_⟩
  · let g (t : Component) (p : Space3) := S.wave 1 v (fun _ => p) (fun _ => t)
    have hOne := (volume_preserving_funUnique (Fin 1) Space3).symm
      (MeasurableEquiv.funUnique (Fin 1) Space3)
    have hg (t : Component) : MemLp (g t) 2 volume :=
      ((S.valid 1 v).1 (fun _ => t)).comp_measurePreserving hOne
    exact (memLp_finsetSum Finset.univ fun t _ =>
      planeTerm_memLp c cut D n (b 0) (b 1) t (hg t)).const_mul (Real.sqrt 2 : ℂ)
  · let z : SplitPlane := (k 0, k 1)
    let f (t : Component) := S.wave 1 v (fun _ => k 0 + k 1) (fun _ => t)
    have hne : (0 : Fin 2) ≠ 1 := by decide
    fin_cases j
    · change Screen (k 0) (fun x => datedGapRow c cut D n (S.wave 1 v) k (Function.update b 0 x))
      have h := screen_smul (Real.sqrt 2 : ℂ)
        (tensorScreen_finset_sum (k 0) Finset.univ
          (fun t x => f t * orderedPlaneCoefficient c cut D n z x (b 1) t)
          (fun t _ => screen_smul (f t) (planeCoefficient_left c cut D n z (b 1) t)))
      convert h using 1
      funext x
      simp only [datedGapRow, Function.update_self, Function.update_of_ne hne.symm,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, z, f]
      congr 1
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    · change Screen (k 1) (fun y => datedGapRow c cut D n (S.wave 1 v) k (Function.update b 1 y))
      have h := screen_smul (Real.sqrt 2 : ℂ)
        (tensorScreen_finset_sum (k 1) Finset.univ
          (fun t y => f t * orderedPlaneCoefficient c cut D n z (b 0) y t)
          (fun t _ => screen_smul (f t) (planeCoefficient_right c cut D n z (b 0) t)))
      convert h using 1
      funext y
      simp only [datedGapRow, Function.update_self, Function.update_of_ne hne,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, z, f]
      congr 1
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end QG.Scalar.Scattering
