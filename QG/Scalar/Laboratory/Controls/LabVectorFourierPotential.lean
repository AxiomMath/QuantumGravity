import QG.Scalar.Laboratory.Controls.LabVectorFourier

/-! Bounded pointwise clock potential on the same normalized Haar carrier. -/

noncomputable section
open AddCircle Filter MeasureTheory Set
namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : ℝ} [Fact (0 < T)]

private theorem labVectorPotential_memLp (B : C(AddCircle T, E →L[ℂ] E))
    (f : Lp E 2 (@haarAddCircle T _)) :
    MemLp (fun z => B z (f z)) 2 (@haarAddCircle T _) :=
  (Lp.memLp f).of_le_mul
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (F := E)).continuous.comp_aestronglyMeasurable
       (B.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun z => ((B z).le_opNorm (f z)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm B z) (norm_nonneg _)))

/-- Multiplication by the operator-valued potential is bounded by its
uniform operator norm on the original circle. -/
def labVectorPotential (B : C(AddCircle T, E →L[ℂ] E)) :
    Lp E 2 (@haarAddCircle T _) →L[ℂ] Lp E 2 (@haarAddCircle T _) := by
  let U (f : Lp E 2 (@haarAddCircle T _)) :=
    (labVectorPotential_memLp B f).toLp (fun z => B z (f z))
  have hU (f : Lp E 2 (@haarAddCircle T _)) :
      U f =ᵐ[haarAddCircle] (fun z => B z (f z)) := (labVectorPotential_memLp B f).coeFn_toLp
  let L : Lp E 2 (@haarAddCircle T _) →ₗ[ℂ] Lp E 2 (@haarAddCircle T _) :=
    { toFun := U
      map_add' := fun f g => Lp.ext <| by
        filter_upwards [hU (f+g), hU f, hU g, Lp.coeFn_add f g, Lp.coeFn_add (U f) (U g)]
          with z hfg hf hg hs ht
        simp only [hfg, hs, ht, hf, hg, Pi.add_apply, map_add]
      map_smul' := fun a f => Lp.ext <| by
        filter_upwards [hU (a • f), hU f, Lp.coeFn_smul a f, Lp.coeFn_smul a (U f)]
          with z haf hf hs ht
        simp only [haf, hs, ht, hf, Pi.smul_apply, RingHom.id_apply, map_smul] }
  exact L.mkContinuous ‖B‖ (fun f => Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [hU f] with z hz
    exact (congrArg norm hz).le.trans (((B z).le_opNorm (f z)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm B z) (norm_nonneg _))))

theorem labVectorPotential_apply_ae (B : C(AddCircle T, E →L[ℂ] E))
    (f : Lp E 2 (@haarAddCircle T _)) :
    labVectorPotential B f =ᵐ[haarAddCircle] fun z => B z (f z) :=
  (labVectorPotential_memLp B f).coeFn_toLp

theorem labVectorPotential_norm_le (B : C(AddCircle T, E →L[ℂ] E))
    (f : Lp E 2 (@haarAddCircle T _)) : ‖labVectorPotential B f‖ ≤ ‖B‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [labVectorPotential_apply_ae B f] with z hz
  rw [hz]
  exact ((B z).le_opNorm (f z)).trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm B z) (norm_nonneg _))

variable [CompleteSpace E]

/-- The potential residual is controlled by the sum of the angular and
stock truncation errors, uniformly in the frequency count. -/
theorem labVectorFourierPotential_error (B : C(AddCircle T, E →L[ℂ] E))
    (Q : E →L[ℂ] E) (hQ : ‖Q‖ ≤ 1) (s : Finset ℤ) (f : Lp E 2 (@haarAddCircle T _)) :
    ‖labVectorPotential B f - labVectorPotential B (Q.compLp (labVectorFourierCut s f))‖ ≤
      ‖B‖ * (‖f - Q.compLp f‖ + ‖f - labVectorFourierCut s f‖) := by
  rw [← map_sub]
  apply (labVectorPotential_norm_le B _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  have h := norm_sub_le_norm_sub_add_norm_sub f (Q.compLp f) (Q.compLp (labVectorFourierCut s f))
  apply h.trans
  apply add_le_add_right
  change ‖Q.compLpL 2 haarAddCircle f - Q.compLpL 2 haarAddCircle (labVectorFourierCut s f)‖ ≤ _
  rw [← map_sub]
  exact (Q.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)

end QG.Scalar.Laboratory
