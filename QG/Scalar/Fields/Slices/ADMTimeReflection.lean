import QG.Scalar.Fields.Reconstruction.CausalCone

/-! Exact time reversal of the certified ADM causal relation. -/

noncomputable section

open Set Matrix
open scoped ContDiff Matrix

namespace QG.Scalar.Fields
open ScalarModel

def reflectADML : Four →L[ℝ] Four :=
  (-ContinuousLinearMap.fst ℝ ℝ Space3).prod (ContinuousLinearMap.snd ℝ ℝ Space3)

@[simp] theorem reflectADML_apply (p : Four) : reflectADML p = (-p.1,p.2) := rfl

/-- Reversing coordinate time reverses the shift sign in the ADM metric. -/
def reflectADMMetric (h : Four → Mat3) (N : Function4) (V : Four → Space3) : Metric4 :=
  fun p => assemble (h (reflectADML p)) (N (reflectADML p)) (fun j => -V (reflectADML p) j)

theorem adm_metricPair_time_reversal {h : Mat3} (hh : h.IsSymm)
    (N : ℝ) (V : Space3) (v : Four) :
    metricPair (assemble h N (fun j => V j)) (-reflectADML v) (-reflectADML v) =
      metricPair (assemble h N (fun j => -V j)) v v := by
  rw [adm_metricPair h N _ hh, adm_metricPair h N _ hh]
  simp only [reflectADML_apply, Prod.fst_neg, Prod.snd_neg, neg_neg]
  let U := (fun j => v.2 j) + v.1 • (fun j => -V j)
  have hneg : (fun j => (-v.2) j) + v.1 • (fun j => V j) = -U := by
    funext j
    change -v.2 j + v.1 * V j = -(v.2 j + v.1 * -V j)
    ring
  rw [hneg]
  change -(N^2) * v.1 * v.1 + admSpatialPair h (-U) (-U) =
    -(N^2) * v.1 * v.1 + admSpatialPair h U U
  simp only [admSpatialPair, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Reversal of a causal piece preserves the increasing time orientation in
the reflected metric and exchanges its endpoints in the original metric. -/
theorem causalPiece_of_reflected_ADM
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3} {J : Set ℝ}
    (hmetric : ∀ z : Four, z.1 ∈ J → g z = assemble (h z) (N z) (fun j => V z j))
    (hh : ∀ z : Four, z.1 ∈ J → (h z).IsSymm) {p q : Four}
    (hpq : causalPiece (reflectADMMetric h N V) ((fun t : ℝ => -t) ⁻¹' J) p q) :
    causalPiece g J (reflectADML q) (reflectADML p) := by
  obtain ⟨f, hf0, hf1, hf, hc⟩ := hpq
  let a (t : ℝ) := 1-t
  let F (t : ℝ) := reflectADML (f (a t))
  have ha : ContDiff ℝ 1 a := by dsimp [a]; fun_prop
  refine ⟨F, ?_, ?_, reflectADML.contDiff.comp (hf.comp ha), ?_⟩
  · simp [F, a, hf1]
  · simp [F, a, hf0]
  · intro t ht
    have ht' : a t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [a]; linarith [ht.2], by dsimp [a]; linarith [ht.1]⟩
    have hda : HasDerivAt a (-1) t := by
      simpa [a] using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hdf := (hf.differentiable one_ne_zero (a t)).hasDerivAt.scomp t hda
    have hF : HasDerivAt F (-reflectADML (deriv f (a t))) t := by
      simpa [F, Function.comp_def] using reflectADML.hasFDerivAt.comp_hasDerivAt t hdf
    have hj : (F t).1 ∈ J := (hc _ ht').1
    refine ⟨hj, ?_, ?_⟩
    · rw [hF.deriv]
      simpa using (hc _ ht').2.1
    · rw [hF.deriv, hmetric _ hj, adm_metricPair_time_reversal (hh _ hj)]
      exact (hc _ ht').2.2

/-- Convert a retarded support certificate for reflected ADM data into the
advanced certificate on the original strip. -/
theorem reaches_of_reflected_ADM
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3} {J : Set ℝ}
    (hmetric : ∀ z : Four, z.1 ∈ J → g z = assemble (h z) (N z) (fun j => V z j))
    (hh : ∀ z : Four, z.1 ∈ J → (h z).IsSymm) {p q : Four}
    (hpq : Reaches (reflectADMMetric h N V) ((fun t : ℝ => -t) ⁻¹' J) p q) :
    Reaches g J (reflectADML q) (reflectADML p) := by
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (causalPiece_of_reflected_ADM hmetric hh he)).trans ih

end QG.Scalar.Fields
