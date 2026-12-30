import QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
import QG.Scalar.Measurements.Area.Modular.AreaFrameAction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Strongly integrated exterior Weyl trials on the literal physical interval. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open QG.ScalarModel QG.Recognition QG.Witness QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Laboratory

open private adjoint_commute_left amplitude_limit from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

variable {H : Hilbert}

/-- Column integrability uses strong measurability of the unitary orbit, with
no operator-norm measurability assumption. -/
private theorem areaWeightedOrbit_integrable (U : ℝ → Unitary H H)
    {k : ℝ → ℂ} (hk : Integrable k volume) (u : H.E)
    (hU : AEStronglyMeasurable (fun t => U t u) volume) :
    Integrable (fun t => k t • U t u) volume := by
  refine hk.norm.mul_const ‖u‖ |>.mono' (hk.aestronglyMeasurable.smul hU) ?_
  exact ae_of_all _ fun t => by rw [norm_smul, (U t).norm_map]

/-- Columnwise integration against an integrable kernel gives a bounded operator. -/
def areaWeightedOrbit (U : ℝ → Unitary H H)
    (hU : ∀ u : H.E, AEStronglyMeasurable (fun t => U t u) volume)
    (k : ℝ → ℂ) (hk : Integrable k volume) : Op H :=
  let A : H.E →ₗ[ℂ] H.E :=
    { toFun := fun u => ∫ t, k t • U t u
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (areaWeightedOrbit_integrable U hk u (hU u))
          (areaWeightedOrbit_integrable U hk v (hU v))
      map_smul' := fun a u => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (k _) a]
        exact integral_smul a _ }
  A.mkContinuous (∫ t, ‖k t‖) fun u => by
    change ‖∫ t, k t • U t u‖ ≤ (∫ t, ‖k t‖) * ‖u‖
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, (U _).norm_map, integral_mul_const]

@[simp] theorem areaWeightedOrbit_apply (U : ℝ → Unitary H H) (hU)
    (k : ℝ → ℂ) (hk) (u : H.E) :
    areaWeightedOrbit U hU k hk u = ∫ t, k t • U t u := rfl

theorem areaWeightedOrbit_norm_le (U : ℝ → Unitary H H) (hU)
    (k : ℝ → ℂ) (hk) :
    ‖areaWeightedOrbit U hU k hk‖ ≤ ∫ t, ‖k t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro u
  rw [areaWeightedOrbit_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, (U _).norm_map, integral_mul_const]

/-- Real-time integrals of commuting unitary Weyls stay in the same
commutant, on the original Hilbert carrier. -/
theorem areaWeightedOrbit_commute (U : ℝ → Unitary H H) (hU)
    (k : ℝ → ℂ) (hk) (T : Op H)
    (h : ∀ t, Commute (unitaryOp (U t)) T) :
    Commute (areaWeightedOrbit U hU k hk) T := by
  ext u
  change areaWeightedOrbit U hU k hk (T u) = T (areaWeightedOrbit U hU k hk u)
  rw [areaWeightedOrbit_apply, areaWeightedOrbit_apply,
    ← T.integral_comp_comm (areaWeightedOrbit_integrable U hk u (hU u))]
  congr 1
  funext t
  rw [map_smul]
  exact congrArg (fun y : H.E => k t • y) (DFunLike.congr_fun (h t).eq u)

theorem areaWeightedOrbit_adjoint_apply (U : ℝ → Unitary H H) (hU)
    (k : ℝ → ℂ) (hk : Integrable k volume) (u : H.E)
    (hInv : AEStronglyMeasurable (fun t => (U t).symm u) volume) :
    (areaWeightedOrbit U hU k hk).adjoint u = ∫ t, conj (k t) • (U t).symm u := by
  have hc : Integrable (fun t => conj (k t)) volume :=
    hk.norm.mono' ((Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)) <|
      ae_of_all _ fun t => by simp
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, areaWeightedOrbit_apply]
  change ⟪∫ t, k t • U t v,u⟫_ℂ = ⟪v,∫ t, conj (k t) • (U t).symm u⟫_ℂ
  rw [← inner_conj_symm (∫ t, k t • U t v) u]
  change conj ((innerSL ℂ u) (∫ t, k t • U t v)) =
    (innerSL ℂ v) (∫ t, conj (k t) • (U t).symm u)
  rw [← (innerSL ℂ u).integral_comp_comm (areaWeightedOrbit_integrable U hk v (hU v)),
    ← integral_conj, ← (innerSL ℂ v).integral_comp_comm (areaWeightedOrbit_integrable
      (fun t => (U t).symm) hc u hInv)]
  congr 1
  funext t
  have hU' : (unitaryOp (U t)).adjoint = unitaryOp (U t).symm := (U t).adjoint_eq_symm
  have he : ⟪U t v,u⟫_ℂ = ⟪v,(U t).symm u⟫_ℂ := by
    have hi := (ContinuousLinearMap.adjoint_inner_right (unitaryOp (U t)) v u).symm
    rw [hU'] at hi
    exact hi
  simp only [innerSL_apply_apply, inner_smul_right, map_mul, inner_conj_symm, he]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : QG.ScalarModel.Null.Band} {A : QG.ScalarModel.Null.Harmonics}

theorem areaExteriorWeyl_strong_continuous (w : Field x) {L : ℝ} (hL : 0 < L)
    (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t))
    (hc : Continuous fun t => ampLp (f t)) (u : x.H.E) :
    Continuous fun t => w.W (dilate L (f t)) u := by
  have hg (t : ℝ) := dilate_valid hL (hf t)
  have hnorm (s t : ℝ) : dist (ampLp (dilate L (f s))) (ampLp (dilate L (f t))) =
      dist (ampLp (f s)) (ampLp (f t)) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), ampLp_inner (hg s) (hg s),
      ampLp_inner (hg s) (hg t), ampLp_inner (hg t) (hg t),
      ampLp_inner (hf s) (hf s), ampLp_inner (hf s) (hf t),
      ampLp_inner (hf t) (hf t), dilate_pair hL]
  refine continuous_iff_seqContinuous.mpr fun s t ht => ?_
  apply w.strong
  refine amplitude_limit (hg t) (fun n => hg (s n)) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hnorm]
  exact tendsto_iff_dist_tendsto_zero.mp ((hc.tendsto t).comp ht)

/-- A real symplectic exterior label gives a physical Weyl in the
commutant of the full interval generated by the original profiles. -/
theorem areaExteriorWeyl_mem_commutant (w : Field x) (B : FlatInverse e A I)
    (S : Set QG.ScalarModel.Null.Species) {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f)
    (h : ∀ Y, QG.ScalarModel.Null.chosen S Y → QG.ScalarModel.Null.smoothList Y I.range →
      (pairAmp f (B.test Y)).im = 0) :
    unitaryOp (w.W (dilate L f)) ∈ commutant (intervalAlgebra w B S L) := by
  let G : Algebra x.H := {T | ∃ Y, QG.ScalarModel.Null.chosen S Y ∧
    QG.ScalarModel.Null.smoothList Y I.range ∧ T = intervalRead w B L Y}
  have hG : unitaryOp (w.W (dilate L f)) ∈ commutant
      (G ∪ (fun T => T.adjoint) '' G) := by
    have hbasic : ∀ T ∈ G, Commute (unitaryOp (w.W (dilate L f))) T := by
      rintro T ⟨Y, hYS, hY, rfl⟩
      apply fixed_mark_commute w (dilate_valid hL hf) (dilate_valid hL (B.finite Y hY).1)
      rw [dilate_pair hL]
      exact h Y hYS hY
    intro T hT
    rcases hT with hT | ⟨V, hV, rfl⟩
    · exact hbasic T hT
    · have hInv := adjoint_commute_left (w.W (dilate L f)) V (hbasic V hV)
      have hs := congrArg star hInv.eq
      unfold Commute SemiconjBy
      simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_adjoint] using hs.symm
  intro T hT
  have ht : T ∈ generated G := hT
  exact (ht _ hG).symm

end QG.Scalar.Laboratory
