import QG.Scalar.Fields.Slices.SliceAdjointInverse
import QG.Scalar.Fields.Slices.SliceAuxiliaryCoefficient
import QG.Scalar.Geometry.Dirichlet.ResidualLinear

/-! Invert the multiplier-to-potential-test block of the represented
flat gauge operator on the actual stationary energy chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical Canonical.SmallBranch Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private abbrev P := Potential 2
private abbrev Load := Auxiliary 2 →L[ℝ] ℝ

private def potentialTest : Auxiliary 2 →L[ℝ] Auxiliary 2 :=
  ContinuousLinearMap.inl ℝ P P ∘L ContinuousLinearMap.fst ℝ P P

private def multiplierInput : P →L[ℝ] FieldInput :=
  ContinuousLinearMap.inr ℝ Phase (Auxiliary 2) ∘L ContinuousLinearMap.inr ℝ P P

/-- The vacuum inverse on the first test component, normalized to give
the multiplier rather than the conformal and longitudinal potential. -/
def flatGaugeNormalizeLoad (c : Constants) : Load →L[ℝ] P :=
  let restrict : Load →L[ℝ] Load :=
    { toFun := fun L => L.comp potentialTest
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.clm_comp_const potentialTest }
  ContinuousLinearMap.snd ℝ P P ∘L (flatInverse c 2) ∘L restrict

private theorem potential_represent_second_zero (L : Load) :
    (representFunctional 2 (L.comp potentialTest)).2 = 0 := by
  let p := representFunctional 2 (L.comp potentialTest)
  apply Prod.ext
  · change p.2.1 = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h := pairing_represent (L.comp potentialTest) (0,p.2.1,0)
    change pairing p (0,p.2.1,0) = L 0 at h
    simpa only [pairing, Prod.fst_zero, Prod.snd_zero,
      inner_zero_right, zero_add, add_zero, map_zero] using h
  · change p.2.2 = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h := pairing_represent (L.comp potentialTest) (0,0,p.2.2)
    change pairing p (0,0,p.2.2) = L 0 at h
    simpa only [pairing, Prod.fst_zero, Prod.snd_zero,
      inner_zero_right, zero_add, add_zero, map_zero] using h

private theorem flatGaugeNormalizeLoad_zero (c : Constants) (L : Load)
    (h : flatGaugeNormalizeLoad c L = 0) : L.comp potentialTest = 0 := by
  let p := representFunctional 2 (L.comp potentialTest)
  have h₂ : p.2 = 0 := potential_represent_second_zero L
  have hp : ((flatOperator c 2).symm p).2 = 0 := h
  rw [flatOperator_inverse, h₂] at hp
  have h₁₁ : p.1.1 = 0 := by
    have e := congrArg Prod.fst hp
    change (-c.gamma/2) • p.1.1 + (c.gamma/4) • (0 : ScalarCompletion 2) = 0 at e
    rw [smul_zero, add_zero, smul_eq_zero] at e
    exact e.resolve_left (div_ne_zero (neg_ne_zero.mpr (gamma_pos c).ne') (by norm_num))
  have h₁₂ : p.1.2 = 0 := by
    have e := congrArg Prod.snd hp
    change p.1.2 - (2*c.gamma) • (0 : VectorField 2) = 0 at e
    simpa only [smul_zero, sub_zero] using e
  have hp0 : p = 0 := Prod.ext (Prod.ext h₁₁ h₁₂) h₂
  apply ContinuousLinearMap.ext
  intro a
  rw [← pairing_represent, show representFunctional 2 (L.comp potentialTest) = 0 from hp0]
  simp [pairing]

private theorem flatGaugeNormalizeLoad_eq_flatInverse_snd (c : Constants) (L : Load) (u : P)
    (h : flatInverse c 2 L = (0,u)) : flatGaugeNormalizeLoad c L = u := by
  have hpair := (flatInverse_iff c L (0,u)).mp h
  have hD (b : TestAux) : potentialTest (includeAux 2 b) = includeAux 2 (b.1,0) := by
    change (((includeAux 2) b).1, (0 : P)) = _
    simp only [includeAux_apply, Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero]
  have h' : flatInverse c 2 (L.comp potentialTest) = (0,u) := by
    apply (flatInverse_iff c _ _).mpr
    intro b
    rw [ContinuousLinearMap.comp_apply, hD, hpair, flatOperator_apply]
    simp only [pairing, includeAux_apply, Prod.fst_zero,
      Prod.snd_zero, smul_zero, zero_add, map_zero, inner_zero_left, add_zero]
  exact congrArg Prod.snd h'

/-- The projected Dirichlet multiplier block is invertible on a common
vacuum neighborhood. Its inverse acts on any bounded elliptically
tested load and preserves the potential-test equation. -/
theorem flatGaugeInverse_near {c : Constants}
    {F : FieldInput → Load} (hF : AnalyticAt ℝ F 0)
    (hflat : ∀ a b : TestAux, fderiv ℝ F 0 (0,includeAux 2 a) (includeAux 2 b) =
      ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
        (differentiate (List.ofFn i.2) b)) :
    ∃ A : FieldInput → P →L[ℝ] P, ∀ᶠ p in 𝓝 (0 : FieldInput),
      ContDiffAt ℝ ∞ A p ∧
      (∀ L : Load, let u := A p (flatGaugeNormalizeLoad c L)
        ∀ v : P, fderiv ℝ F p (0,0,u) (v,0) = L (v,0)) ∧
      ∀ u : P, A p (flatGaugeNormalizeLoad c (fderiv ℝ F p (0,0,u))) = u := by
  let D (p : FieldInput) : P →L[ℝ] P :=
    (flatGaugeNormalizeLoad c).comp ((fderiv ℝ F p).comp multiplierInput)
  have hFlat (a : Auxiliary 2) : flatInverse c 2 (fderiv ℝ F 0 (0,a)) = a :=
    (dense_aux 2).induction_on a (isClosed_eq (by fun_prop) continuous_id) fun b =>
      (flatInverse_iff c _ _).mpr fun d => (hflat b d).trans (flatOperator_test c 2 b d).symm
  have hD0 : D 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact flatGaugeNormalizeLoad_eq_flatInverse_snd c _ u (hFlat (0,u))
  have hUnit : (D 0).IsInvertible := by
    rw [hD0]
    exact ⟨ContinuousLinearEquiv.refl ℝ P, rfl⟩
  have hCont : ContinuousAt D 0 :=
    continuousAt_const.clm_comp (hF.fderiv.continuousAt.clm_comp continuousAt_const)
  let A (p : FieldInput) : P →L[ℝ] P := (D p).inverse
  refine ⟨A,?_⟩
  filter_upwards [hCont.eventually hUnit.eventually_nhds, hF.eventually_analyticAt] with p hp hFp
  have hD : ContDiffAt ℝ ∞ D p :=
    contDiffAt_const.clm_comp (hFp.fderiv.contDiffAt.clm_comp contDiffAt_const)
  have hA : ContDiffAt ℝ ∞ A p := (hp.contDiffAt_map_inverse (n := ∞)).comp p hD
  refine ⟨hA,?_,?_⟩
  · intro L u v
    have hSol : D p u = flatGaugeNormalizeLoad c L := by
      change D p ((D p).inverse (flatGaugeNormalizeLoad c L)) = _
      obtain ⟨E,hE⟩ := hp
      rw [← hE, ContinuousLinearMap.inverse_equiv]
      exact E.apply_symm_apply _
    have hS : flatGaugeNormalizeLoad c (fderiv ℝ F p (0,0,u) - L) = 0 := by
      rw [map_sub, ← hSol]
      change D p u - D p u = 0
      exact sub_self _
    have he := congrArg (fun L : Load => L (v,0)) (flatGaugeNormalizeLoad_zero c _ hS)
    exact sub_eq_zero.mp he
  · intro u
    change (D p).inverse (D p u) = u
    obtain ⟨E,hE⟩ := hp
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    exact E.symm_apply_apply _

/-- Solve the normalized gauge equation smoothly in time on a matched
signed wait. The load is the negative flat-gauge defect in the
potential-test representation of the residual. -/
theorem stationaryWait_flatGaugeInverse {c : Constants} (B : StationaryEnergy c)
    {F : FieldInput → Load} (hF : AnalyticAt ℝ F 0)
    (hflat : ∀ a b : TestAux, fderiv ℝ F 0 (0,includeAux 2 a) (includeAux 2 b) =
      ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
        (differentiate (List.ofFn i.2) b)) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x),
      e.radius ≤ r → e.lift = B.lift →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      let I := interior d i
      let y := Canonical.segment e d i
      ContDiffOn ℝ ∞ (coordinates 2 ∘ y) I →
      ∀ L : ℝ → Load, ContDiffOn ℝ ∞ L I →
        ∃ u : ℝ → P, ContDiffOn ℝ ∞ u I ∧
          (∀ t, L t = 0 → u t = 0) ∧
          ∀ t ∈ I, ∀ v : P,
            fderiv ℝ F (coordinates 2 (y t),B.w (coordinates 2 (y t)))
              (0,0,u t) (v,0) = L t (v,0) := by
  obtain ⟨A,hA⟩ := flatGaugeInverse_near (c := c) hF hflat
  let G (q : Phase) : FieldInput := (q,B.w q)
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_id.prod (B.graph_analytic 0 (Metric.mem_ball_self B.positive))).continuousAt.tendsto
    simpa only [G, id_eq, B.graph_zero, Prod.mk_zero_zero] using h
  obtain ⟨a,ha,hNear⟩ := Metric.eventually_nhds_iff.mp (hG.eventually hA)
  let r := min a B.radius
  refine ⟨r,lt_min ha B.positive,min_le_right ..,?_⟩
  intro x e he _ d i hd hi I y hy L hL
  let q : ℝ → Phase := coordinates 2 ∘ y
  have hsmall (t : ℝ) (ht : t ∈ I) : dist (q t) 0 < r := by
    have h := segment_branch e hd hi ht
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm h.ball.1).trans_lt (h.ball.2.trans_le he)
  have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun u hu => (B.graph_analytic u hu).contDiffAt.contDiffWithinAt
  have hG' : ContDiffOn ℝ ∞ (G ∘ q) I :=
    hy.prodMk (hW.comp hy (fun t ht => (hsmall t ht).trans_le (min_le_right ..)))
  have hAc : ContDiffOn ℝ ∞ A ((G ∘ q) '' I) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ((hNear ((hsmall t ht).trans_le (min_le_left ..))).1).contDiffWithinAt
  have hA' : ContDiffOn ℝ ∞ (A ∘ G ∘ q) I :=
    hAc.comp hG' (fun t ht => mem_image_of_mem _ ht)
  let u := fun t => A (G (q t)) (flatGaugeNormalizeLoad c (L t))
  have hL' : ContDiffOn ℝ ∞ (fun t => flatGaugeNormalizeLoad c (L t)) I := by
    have hN : ContDiff ℝ ∞ (flatGaugeNormalizeLoad c : Load → P) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Load) (F := P) (flatGaugeNormalizeLoad c)
    change ContDiffOn ℝ ∞ ((flatGaugeNormalizeLoad c : Load → P) ∘ L) I
    exact hN.comp_contDiffOn hL
  refine ⟨u, hA'.clm_apply hL', ?_, ?_⟩
  · intro t ht
    simp only [u, ht, map_zero]
  · intro t ht v
    exact (hNear ((hsmall t ht).trans_le (min_le_left ..))).2.1 (L t) v

end QG.Scalar.Fields
