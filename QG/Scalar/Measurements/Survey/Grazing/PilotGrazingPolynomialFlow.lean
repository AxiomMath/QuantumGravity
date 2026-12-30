import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPolynomialTransport
import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! Bounded-degree polynomial evolution after conjugation by the grazing Gaussian. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MvPolynomial QG.Scalar.Laboratory QG.Scalar.Fields
open scoped NNReal

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

set_option autoImplicit false
set_option maxHeartbeats 2000000

private def FlowExponent (ι : Type) (n : ℕ) := {m : ι →₀ ℕ // m.degree ≤ n}

private noncomputable instance {ι : Type} [Fintype ι] {n : ℕ} :
    Fintype (FlowExponent ι n) := (Finsupp.finite_of_degree_le n).fintype

private abbrev FlowCoordinates (ι τ : Type) (n : ℕ) := τ → FlowExponent ι n → ℂ

private def flowEncode {ι τ : Type} {n : ℕ} (p : τ → MvPolynomial ι ℂ) :
    FlowCoordinates ι τ n := fun a m => coeff m.val (p a)

private def flowDecode {ι τ : Type} [Fintype ι] {n : ℕ} (v : FlowCoordinates ι τ n)
    (a : τ) : MvPolynomial ι ℂ := ∑ m : FlowExponent ι n, monomial m.val (v a m)

private theorem flowCoeff_decode {ι τ : Type} [Fintype ι] {n : ℕ}
    (v : FlowCoordinates ι τ n) (a : τ) (m : FlowExponent ι n) :
    coeff m.val (flowDecode v a) = v a m := by
  classical
  rw [flowDecode, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    rw [coeff_monomial, ite_eq_right]
    exact fun h => hj (Subtype.ext h)
  · simp

private theorem flowDecode_degree {ι τ : Type} [Fintype ι] {n : ℕ}
    (v : FlowCoordinates ι τ n) (a : τ) : (flowDecode v a).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro m _
  exact (totalDegree_monomial_le _ _).trans m.property

private theorem flowCoeff_zero {ι : Type} {n : ℕ} {p : MvPolynomial ι ℂ}
    (hp : p.totalDegree ≤ n) {m : ι →₀ ℕ} (hm : ¬ m.degree ≤ n) : coeff m p = 0 :=
  notMem_support_iff.mp fun h => hm ((le_totalDegree h).trans hp)

private theorem flowDecode_encode {ι τ : Type} [Fintype ι] {n : ℕ}
    (p : τ → MvPolynomial ι ℂ) (hp : ∀ a, (p a).totalDegree ≤ n) :
    flowDecode (flowEncode (n := n) p) = p := by
  funext a
  ext m
  by_cases hm : m.degree ≤ n
  · exact flowCoeff_decode (flowEncode (n := n) p) a ⟨m, hm⟩
  · rw [flowCoeff_zero (flowDecode_degree _ _) hm, flowCoeff_zero (hp a) hm]

private def flowLift {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (L : (τ → MvPolynomial ι ℂ) →ₗ[ℂ] (τ → MvPolynomial ι ℂ)) :
    FlowCoordinates ι τ n →L[ℂ] FlowCoordinates ι τ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => flowEncode (L (flowDecode v))
      map_add' := by
        intro v w
        have h : flowDecode (v + w) = flowDecode v + flowDecode w := by
          funext a
          simp [flowDecode, map_add, Finset.sum_add_distrib]
        rw [h, map_add]
        funext a m
        rfl
      map_smul' := by
        intro c v
        have h : flowDecode (c • v) = c • flowDecode v := by
          funext a
          simp only [flowDecode, Pi.smul_apply, Finset.smul_sum, map_smul]
        rw [h, map_smul]
        funext a m
        rfl }

private def flowDiffusion {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (i j : ι) : FlowCoordinates ι τ n →L[ℂ] FlowCoordinates ι τ n :=
  flowLift <| LinearMap.pi fun a =>
    (pderiv i).toLinearMap.comp ((pderiv j).toLinearMap.comp (LinearMap.proj a))

private def flowDrift {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (i j : ι) : FlowCoordinates ι τ n →L[ℂ] FlowCoordinates ι τ n :=
  flowLift <| LinearMap.pi fun a =>
    (Algebra.lmul ℂ (MvPolynomial ι ℂ) (X i)).comp
      ((pderiv j).toLinearMap.comp (LinearMap.proj a))

private def flowMix {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (b c : τ) : FlowCoordinates ι τ n →L[ℂ] FlowCoordinates ι τ n := by
  classical
  exact flowLift <| LinearMap.pi fun a => if a = b then LinearMap.proj c else 0

private def flowOperator {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (A B : Matrix ι ι ℂ) (d : Matrix τ τ ℂ) :
    FlowCoordinates ι τ n →L[ℂ] FlowCoordinates ι τ n :=
  (∑ i, ∑ j, A i j • flowDiffusion i j) + (∑ i, ∑ j, B i j • flowDrift i j) +
    ∑ b, ∑ c, d b c • flowMix b c

private theorem flowOperator_apply {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ}
    (A B : Matrix ι ι ℂ) (d : Matrix τ τ ℂ) (v : FlowCoordinates ι τ n)
    (a : τ) (m : FlowExponent ι n) :
    flowOperator A B d v a m =
      coeff m.val (grazingPolynomialTransport A B 0 (flowDecode v a) +
        ∑ b, d a b • flowDecode v b) := by
  classical
  have hDiff (i j : ι) : flowDiffusion i j v a m =
      coeff m.val (pderiv i (pderiv j (flowDecode v a))) := rfl
  have hDrift (i j : ι) : flowDrift i j v a m =
      coeff m.val (X i * pderiv j (flowDecode v a)) := rfl
  have hMix (b c : τ) : flowMix b c v a m =
      if a = b then coeff m.val (flowDecode v c) else 0 := by
    change coeff m.val ((if a = b then LinearMap.proj c else 0) (flowDecode v)) = _
    split_ifs <;> rfl
  simp only [flowOperator, add_apply, sum_apply, smul_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, grazingPolynomialTransport, zero_smul, add_zero,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_smul, hDiff, hDrift, hMix]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem flowDoubleSum_bound {σ E : Type} [Fintype σ] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (L : σ → σ → E) (c : σ → σ → ℂ) {R : ℝ}
    (hc : ∀ i j, ‖c i j‖ ≤ R) :
    ‖∑ i, ∑ j, c i j • L i j‖ ≤ R * ∑ i, ∑ j, ‖L i j‖ := by
  simp_rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  intro j _
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _))

private theorem flowGronwall_initial {u R K : ℝ} (hu : u ≤ R) (T : ℝ) :
    gronwallBound u K R T ≤ gronwallBound R K R T := by
  by_cases hK : K = 0
  · simp [hK, gronwallBound_K0, hu]
  · simp only [gronwallBound_of_K_ne_0 hK]
    gcongr

/-- Solve the forced coupled polynomial system on the prescribed slab. -/
theorem pilotGrazingPolynomialFlow (ι τ : Type) [Fintype ι] [Fintype τ] (n : ℕ)
    {T R : ℝ} (hT : 0 < T) (hR : 1 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ (A B : ℝ → Matrix ι ι ℂ) (d : ℝ → Matrix τ τ ℂ)
      (f : ℝ → τ → MvPolynomial ι ℂ) (u : τ → MvPolynomial ι ℂ),
    (∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T) ∧
      ContinuousOn (fun t => B t i j) (Icc 0 T)) →
    (∀ a b, ContinuousOn (fun t => d t a b) (Icc 0 T)) →
    (∀ a m, ContinuousOn (fun t => coeff m (f t a)) (Icc 0 T)) →
    (∀ t ∈ Icc 0 T, (∀ i j, ‖A t i j‖ ≤ R ∧ ‖B t i j‖ ≤ R) ∧
      (∀ a b, ‖d t a b‖ ≤ R) ∧
      ∀ a, (f t a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (f t a)‖ ≤ R) →
    (∀ a, (u a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (u a)‖ ≤ R) →
    ∃ p : ℝ → τ → MvPolynomial ι ℂ, p 0 = u ∧ ∀ t ∈ Icc 0 T, ∀ a,
      (p t a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (p t a)‖ ≤ C ∧
        HasDerivAt (fun s => coeff m (p s a)) (coeff m
          (grazingPolynomialTransport (A t) (B t) 0 (p t a) +
            (∑ b, d t a b • p t b) + f t a)) t := by
  classical
  let E := FlowCoordinates ι τ n
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let K : ℝ≥0 := ⟨R * (∑ i : ι, ∑ j : ι, ‖flowDiffusion (τ := τ) (n := n) i j‖) +
      R * (∑ i : ι, ∑ j : ι, ‖flowDrift (τ := τ) (n := n) i j‖) +
      R * (∑ b : τ, ∑ c : τ, ‖flowMix (ι := ι) (n := n) b c‖), by positivity⟩
  refine ⟨max 1 (gronwallBound R K R T), le_max_left _ _, ?_⟩
  intro A B d f u hAB hd hf hBounds hu
  let s := projIcc 0 T hT.le
  have hClamp (t : ℝ) : (s t : ℝ) ∈ Icc 0 T := (s t).property
  have contClamp (g : ℝ → ℂ) (hg : ContinuousOn g (Icc 0 T)) :
      Continuous (fun t => g (s t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_projIcc
  let G (t : ℝ) : E →L[ℂ] E := flowOperator (A (s t)) (B (s t)) (d (s t))
  have hG : Continuous G := by
    unfold G flowOperator
    exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (contClamp _ (hAB i j).1).smul continuous_const).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (contClamp _ (hAB i j).2).smul continuous_const)).add
      (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
        (contClamp _ (hd b c)).smul continuous_const)
  have hGnorm (t : ℝ) : ‖G t‖ ≤ K := by
    obtain ⟨hABt, hdt, _⟩ := hBounds (s t) (hClamp t)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (flowDoubleSum_bound _ _ (fun i j => (hABt i j).1))
      (flowDoubleSum_bound _ _ (fun i j => (hABt i j).2)))) (flowDoubleSum_bound _ _ hdt))
  let F (t : ℝ) : E := flowEncode (f (s t))
  have hF : Continuous F := continuous_pi fun a => continuous_pi fun m => contClamp _ (hf a m.val)
  have coordBound (g : τ → MvPolynomial ι ℂ) (hg : ∀ a m, ‖coeff m (g a)‖ ≤ R) :
      ‖(flowEncode g : E)‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro a
    rw [pi_norm_le_iff_of_nonneg hR0]
    exact fun m => hg a m.val
  have hU : ‖(flowEncode u : E)‖ ≤ R := coordBound u fun a => (hu a).2
  have hFnorm (t : ℝ) : ‖F t‖ ≤ R := coordBound _ fun a => ((hBounds (s t) (hClamp t)).2.2 a).2
  obtain ⟨v, hv, hDeriv, hVnorm⟩ := boundedLinearODE_on_Icc
    (fun t => (G t).restrictScalars ℝ) F hT.le (flowEncode u) K ⟨R, hR0⟩
    (fun x => hG.clm_apply continuous_const) hF
    (fun t => by simpa only [ContinuousLinearMap.norm_restrictScalars] using hGnorm t) hFnorm
  refine ⟨fun t => flowDecode (v t), ?_, ?_⟩
  · change flowDecode (v 0) = u
    rw [hv]
    exact flowDecode_encode u (fun a => (hu a).1)
  intro t ht a
  let q := grazingPolynomialTransport (A t) (B t) 0 (flowDecode (v t) a) +
    (∑ b, d t a b • flowDecode (v t) b) + f t a
  have hq : q.totalDegree ≤ n := by
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ((hBounds t ht).2.2 a).1
    · exact grazingPolynomialTransport_degree _ _ _ (flowDecode_degree _ _)
    · apply totalDegree_finsetSum_le
      intro b _
      exact (totalDegree_smul_le _ _).trans (flowDecode_degree _ _)
  refine ⟨flowDecode_degree _ _, fun m => ?_⟩
  by_cases hm : m.degree ≤ n
  · let k : FlowExponent ι n := ⟨m, hm⟩
    rw [show m = k.val from rfl, flowCoeff_decode]
    constructor
    · have htime := gronwallBound_mono (norm_nonneg (flowEncode u : E)) hR0 K.coe_nonneg
        (show t - 0 ≤ T from (sub_zero t).trans_le ht.2)
      exact (norm_le_pi_norm (v t a) k).trans ((norm_le_pi_norm (v t) a).trans
        ((hVnorm t ht).trans (htime.trans ((flowGronwall_initial hU T).trans (le_max_right _ _)))))
    · let ea : E →L[ℝ] (FlowExponent ι n → ℂ) :=
        ContinuousLinearMap.proj (φ := fun _ : τ => FlowExponent ι n → ℂ) a
      let em : (FlowExponent ι n → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (φ := fun _ : FlowExponent ι n => ℂ) k
      let ev := em.comp ea
      have he := ev.hasFDerivAt.comp_hasDerivAt t (hDeriv t ht)
      change HasDerivAt (fun x => v x a k) (G t (v t) a k + F t a k) t at he
      have hs : (s t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le ht)
      have hOp : G t (v t) a k =
          coeff k.val (grazingPolynomialTransport (A t) (B t) 0 (flowDecode (v t) a) +
            ∑ b, d t a b • flowDecode (v t) b) := by
        change flowOperator (A (s t)) (B (s t)) (d (s t)) (v t) a k = _
        rw [hs]
        exact flowOperator_apply (A t) (B t) (d t) (v t) a k
      rw [hOp] at he
      simpa only [F, flowEncode, hs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        flowCoeff_decode] using he
  · have hz (s : ℝ) : coeff m (flowDecode (v s) a) = 0 :=
        flowCoeff_zero (flowDecode_degree _ _) hm
    change ‖coeff m (flowDecode (v t) a)‖ ≤ _ ∧ HasDerivAt _ (coeff m q) t
    rw [hz, flowCoeff_zero hq hm, norm_zero]
    refine ⟨zero_le_one.trans (le_max_left _ _), ?_⟩
    simp_rw [hz]
    exact hasDerivAt_const t (0 : ℂ)

end QG.Scalar.Measurements.Stations
