import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryBasisGraph
import QG.Scalar.Fields.Operators.Lines
import QG.Spectral.Weights
import QG.Spectral.Compact

/-! Weyl coefficient estimates from finite quadrature iterates. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Fields

set_option autoImplicit false

/-- Moving a fixed quadrature repeatedly across a Weyl coefficient pays the
sum of the two graph iteration bounds at each step. -/
theorem newton_hit_weyl_iterates {H : Hilbert} (S : Sectors H) {e g : Amp}
    (he : Amplitude e) (hg : Amplitude g) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • e))) (q : ℕ)
    (u v : ℕ → H.E) {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hu : ∀ i < q, Graph X.operator (u i) (u (i+1)))
    (hv : ∀ j < q, Graph X.operator (v j) (v (j+1)))
    (huN : ∀ i ≤ q, ‖u i‖ ≤ A^i * ‖u 0‖)
    (hvN : ∀ j ≤ q, ‖v j‖ ≤ B^j * ‖v 0‖) :
    |2 * (pairAmp g e).im|^q * ‖⟪u 0, S.displacement g (v 0)⟫_ℂ‖ ≤
      (A+B)^q * ‖u 0‖ * ‖v 0‖ := by
  let c := 2 * (pairAmp g e).im
  let W := S.displacement g
  have hs : X.operator.IsFormalAdjoint X.operator :=
    symmetricOfSelfAdjoint (X.real id measurable_id)
  have hrec (i j : ℕ) (hi : i < q) (hj : j < q) :
      |c| * ‖⟪u i, W (v j)⟫_ℂ‖ ≤
        ‖⟪u (i+1), W (v j)⟫_ℂ‖ + ‖⟪u i, W (v (j+1))⟫_ℂ‖ := by
    have h := symmetricPair hs (hu i hi)
      (weyl_graph (fun ha hb z => S.displacement_mul ha hb z)
        S.displacement_zero hX he hg (hv j hj))
    change ⟪u (i+1), W (v j)⟫_ℂ = ⟪u i, W (v (j+1) + c • v j)⟫_ℂ at h
    rw [← Complex.coe_smul, map_add, map_smul, inner_add_right, inner_smul_right] at h
    have heq := eq_sub_of_add_eq' h.symm
    have hn := norm_sub_le (⟪u (i+1), W (v j)⟫_ℂ) (⟪u i, W (v (j+1))⟫_ℂ)
    rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  have hb (r i j : ℕ) (hij : i+j+r ≤ q) :
      |c|^r * ‖⟪u i, W (v j)⟫_ℂ‖ ≤
        (A+B)^r * (A^i * ‖u 0‖) * (B^j * ‖v 0‖) := by
    induction r generalizing i j with
    | zero =>
      simp only [pow_zero, one_mul]
      exact (norm_inner_le_norm (𝕜 := ℂ) (u i) (W (v j))).trans (by
        rw [W.norm_map]
        exact mul_le_mul (huN i (by omega)) (hvN j (by omega)) (norm_nonneg _)
          (mul_nonneg (pow_nonneg hA _) (norm_nonneg _)))
    | succ r ih =>
      have hpos : 0 ≤ |c|^r := pow_nonneg (abs_nonneg _) _
      rw [pow_succ]
      calc
        _ = |c|^r * (|c| * ‖⟪u i, W (v j)⟫_ℂ‖) := by ring
        _ ≤ |c|^r * (‖⟪u (i+1), W (v j)⟫_ℂ‖ + ‖⟪u i, W (v (j+1))⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left (hrec i j (by omega) (by omega)) hpos
        _ ≤ (A+B)^r * (A^(i+1) * ‖u 0‖) * (B^j * ‖v 0‖) +
            (A+B)^r * (A^i * ‖u 0‖) * (B^(j+1) * ‖v 0‖) := by
          rw [mul_add]
          exact add_le_add (ih (i+1) j (by omega)) (ih i (j+1) (by omega))
        _ = _ := by rw [pow_succ (A+B), pow_succ A, pow_succ B]; ring
  simpa only [c, W, pow_zero, one_mul] using hb q 0 0 (by omega)

section Occupations

open Oscillator QG.Scalar.Microscopic

open private faceAuxiliary_occupation_deriv faceAuxiliary_occupation_succ
  from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryBasisGraph
open private modeInclusion modeInclusion_coherent_finite occupationProduct occupationCoefficient
  remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupationIndex from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

variable {H : Hilbert} (S : Sectors H) {d : ℕ} (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev hitColumns := relativeEntry_wickOccupationColumns S e he ho

private def hitOccupationProduct (b : Fin d → ℂ) (a : Occupation d) : ℂ :=
  ∏ j, occupationCoefficient (b j) (a j)

private theorem hitOccupationProduct_conj (b : Fin d → ℂ) (a : Occupation d) :
    conj (hitOccupationProduct b a) = hitOccupationProduct (fun j => conj (b j)) a := by
  simp only [hitOccupationProduct, occupationCoefficient, map_prod, map_div₀, map_pow,
    Complex.conj_ofReal]

private theorem hitOccupationProduct_deriv (b : Fin d → ℂ) (a : Occupation d)
    (j : Fin d) (z : ℂ) :
    HasDerivAt (fun t : ℝ => hitOccupationProduct (Function.update b j ((t : ℂ) * z + b j)) a)
      (z * (Real.sqrt (a j : ℝ) : ℂ) * hitOccupationProduct b (faceAuxiliaryPrevious a j)) 0 := by
  have h (t : ℝ) : hitOccupationProduct (Function.update b j ((t : ℂ) * z + b j)) a =
      occupationCoefficient ((t : ℂ) * z + b j) (a j) *
        ∏ i ∈ Finset.univ.erase j, occupationCoefficient (b i) (a i) := by
    rw [hitOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hprev : hitOccupationProduct b (faceAuxiliaryPrevious a j) =
      occupationCoefficient (b j) (a j - 1) *
        ∏ i ∈ Finset.univ.erase j, occupationCoefficient (b i) (a i) := by
    rw [hitOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), faceAuxiliaryPrevious_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [faceAuxiliaryPrevious_of_ne a (Finset.ne_of_mem_erase hi)]
  simp_rw [h, hprev, ← mul_assoc]
  exact (faceAuxiliary_occupation_deriv (b j) z (a j)).mul_const _

private theorem hitOccupationProduct_raise (b : Fin d → ℂ) (a : Occupation d) (j : Fin d) :
    (Real.sqrt ((a j : ℝ) + 1) : ℂ) * hitOccupationProduct b (a + step j) =
      b j * hitOccupationProduct b a := by
  have h : a + step j = Function.update a j (a j + 1) := by
    funext i
    by_cases hi : i = j <;> simp [step, hi]
  rw [h, hitOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, ← mul_assoc, faceAuxiliary_occupation_succ, mul_assoc]
  congr 1
  rw [hitOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem hit_column_coherent (a : Occupation d) (w : (hitColumns S e he ho).rem.E)
    (b : Fin d →₀ ℂ) (r : RemainderAmplitude e) :
    ⟪physicalCoherent e S (b,r), (hitColumns S e he ho).V a w⟫_ℂ =
      hitOccupationProduct (fun j => conj (b j)) a * ⟪remainderCoherent e S r,w⟫_ℂ := by
  rw [← inner_conj_symm]
  change conj ⟪modeInclusion e he ho S (wickOccupationIndex a) w, physicalCoherent e S (b,r)⟫_ℂ = _
  have h := modeInclusion_coherent_finite e he ho S b r (wickOccupationIndex a) w
  rw [h, occupationProduct, Finsupp.prod_fintype]
  · change conj (hitOccupationProduct (fun j => b j) a * _) = _
    rw [map_mul, hitOccupationProduct_conj]
    have hc : conj ⟪w, remainderCoherent e S r⟫_ℂ = ⟪remainderCoherent e S r, w⟫_ℂ :=
      inner_conj_symm _ _
    exact congrArg (fun z => hitOccupationProduct (fun j => conj (b j)) a * z) hc
  · intro i
    simp [occupationCoefficient]

include he ho in
private theorem hit_coherent_weyl (j : Fin d) (z : ℂ) (t : ℝ) (b : Fin d →₀ ℂ)
    (r : RemainderAmplitude e) :
    S.displacement (t • (z • e j)) (physicalCoherent e S (b,r)) =
      Complex.exp (-(t : ℂ)^2 * (z * conj z) / 2 - (t : ℂ) * conj z * b j) •
        physicalCoherent e S (Finsupp.single j ((t : ℂ) * z) + b,r) := by
  let f := portSum e b + r.val.val
  have hf := amplitude_add (portSum_valid e he b) r.val.property
  have ht := amplitude_smul ((t : ℂ) * z) (he j)
  have hp : pairAmp (e j) f = b j := by
    rw [show f = portSum e b + r.val.val from rfl,
      pair_add_right (portSum_valid e he b) r.val.property (he j),
      pairAmp_portSum_right e he ho, r.property, add_zero]
  change S.displacement ((t : ℂ) • (z • e j)) (S.expVec f) = _
  rw [smul_smul]
  rw [S.ordinary ht hf, shiftCoeff, pair_smul_left, pair_smul_left, pair_smul_right,
    hp, ho, ite_eq_left rfl, map_mul, Complex.conj_ofReal]
  change Complex.exp _ • S.expVec (_ + f) = Complex.exp _ •
    S.expVec (portSum e (Finsupp.single j ((t : ℂ) * z) + b) + r.val.val)
  rw [map_add, Finsupp.linearCombination_single, ← add_assoc]
  congr 2
  ring

set_option maxHeartbeats 800000 in
/-- A quadrature in one listed mode has its two ladder rows on every
physical occupation column, with the same unrestricted spectator in both. -/
theorem newton_hit_weyl_column_graph (j : Fin d) (z : ℂ) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (z • e j))))
    (a : Occupation d) (w : (hitColumns S e he ho).rem.E) :
    let V := (hitColumns S e he ho).V
    Graph X.operator (V a w)
      ((-Complex.I) • ((z * (Real.sqrt ((a j : ℝ) + 1) : ℂ)) • V (a + step j) w -
        (conj z * (Real.sqrt (a j : ℝ) : ℂ)) • V (faceAuxiliaryPrevious a j) w)) := by
  intro V
  let U (t : ℝ) := S.displacement (t • (z • e j))
  have hez : Amplitude (z • e j) := amplitude_smul z (he j)
  apply faceStone_graph_of_invariant_tests X hX (ordinary_line S hez) (ordinary_continuous S hez)
    (physicalCoherent e S) (physicalCoherent_total e he S)
  · rintro t ⟨b,r⟩
    exact ⟨_, _, hit_coherent_weyl S e he ho j z t b r⟩
  rintro ⟨b,r⟩
  let β (i : Fin d) := conj (b i)
  let k := ⟪remainderCoherent e S r, w⟫_ℂ
  have hs (t : ℝ) : ⟪physicalCoherent e S (b,r), U t (V a w)⟫_ℂ =
      Complex.exp (-(t : ℂ)^2 * (z * conj z) / 2 + (t : ℂ) * z * β j) *
        (hitOccupationProduct (Function.update β j ((t : ℂ) * (-conj z) + β j)) a * k) := by
    have hShift : U t (U (-t) (physicalCoherent e S (b,r))) = physicalCoherent e S (b,r) := by
      rw [show ∀ s t x, U s (U t x) = U (s+t) x from ordinary_line S hez, add_neg_cancel]
      simp [U, S.displacement_zero]
    nth_rw 1 [← hShift]
    rw [LinearIsometryEquiv.inner_map_map]
    change ⟪S.displacement ((-t) • (z • e j)) (physicalCoherent e S (b,r)), V a w⟫_ℂ = _
    rw [hit_coherent_weyl S e he ho j z (-t) b r, inner_smul_left,
      hit_column_coherent S e he ho, ← Complex.exp_conj]
    have hb : (fun i => conj ((Finsupp.single j ((↑(-t) : ℂ) * z) + b) i)) =
        Function.update β j ((t : ℂ) * (-conj z) + β j) := by
      funext i
      by_cases hi : i = j <;> simp [hi, β, mul_neg, neg_mul]
    rw [hb]
    congr 2
    push_cast
    simp only [map_sub, map_div₀, map_mul, map_pow, map_neg, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat, β]
    ring
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hPhase : HasDerivAt (fun t : ℝ =>
      Complex.exp (-(t : ℂ)^2 * (z * conj z) / 2 + (t : ℂ) * z * β j)) (z * β j) 0 := by
    simpa using ((((ht.pow 2).neg.mul_const (z * conj z)).div_const 2).add
      ((ht.mul_const z).mul_const (β j))).cexp
  have hDeriv := hPhase.mul ((hitOccupationProduct_deriv β a j (-conj z)).mul_const k)
  change HasDerivAt (fun t => ⟪physicalCoherent e S (b,r), U t (V a w)⟫_ℂ) _ 0
  rw [show (fun t => ⟪physicalCoherent e S (b,r), U t (V a w)⟫_ℂ) = _ from funext hs]
  convert hDeriv using 1
  simp only [inner_smul_right, inner_sub_right, Complex.ofReal_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_mul, zero_div, zero_add, Complex.exp_zero,
    one_mul, Function.update_eq_self, neg_mul]
  dsimp only [V]
  rw [hit_column_coherent S e he ho, hit_column_coherent S e he ho]
  have hRaise := hitOccupationProduct_raise β a j
  rw [show z * (Real.sqrt ((a j : ℝ)+1) : ℂ) * (hitOccupationProduct β (a+step j) * k) =
      z * (β j * hitOccupationProduct β a) * k by rw [← hRaise]; ring]
  rw [mul_neg, ← mul_assoc, show Complex.I * Complex.I = -1 by simpa only [pow_two] using Complex.I_sq]
  dsimp only [β, k]
  ring

open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupationCut wickOccupationCut_apply wickOccupationCut_adjoint wickOccupation_total
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

/-- Orthogonal projection onto the columns of selected occupations at most
`m`, tensoring with the identity on the whole orthogonal factor. -/
def newton_hit_occupation_cut (m : ℕ) : Op H :=
  wickOccupationCut (hitColumns S e he ho) m

private theorem hit_previous_add (a : Occupation d) (j : Fin d) (h : 0 < a j) :
    faceAuxiliaryPrevious a j + step j = a := by
  funext i
  by_cases hi : i = j
  · subst i
    change faceAuxiliaryPrevious a j j + step j j = a j
    rw [faceAuxiliaryPrevious_self]
    simp [step]
    omega
  · change faceAuxiliaryPrevious a j i + step j i = a i
    rw [faceAuxiliaryPrevious_of_ne a hi]
    simp [step, hi]

private theorem hit_middle_adjoint_column (T : Columns H (Occupation d)) {m : ℕ}
    (j : Fin d) (a : Occupation d) (ha : level a ≤ m) (w : T.rem.E) :
    (relativeEntry_countMiddle T m j (fun _ => 1)).adjoint (T.V a w) =
      (Real.sqrt (a j : ℝ) : ℂ) • T.V (faceAuxiliaryPrevious a j) w := by
  classical
  by_cases h : 0 < a j
  · let b := faceAuxiliaryPrevious a j
    have hba : b + step j = a := hit_previous_add a j h
    have hb : level b ≤ m := by
      rw [← hba, level_add_step] at ha
      omega
    have hbj : (b j : ℝ) + 1 = (a j : ℝ) := by
      have ht := congrFun hba j
      change b j + step j j = _ at ht
      simp only [step, Pi.single_eq_same] at ht
      exact_mod_cast ht
    simp only [relativeEntry_countMiddle, map_sum, one_mul, ContinuousLinearMap.adjoint_comp,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_adjoint,
      sum_apply, smul_apply, ContinuousLinearMap.comp_apply, countMiddleEmbedding_adjoint]
    rw [Finset.sum_eq_single_of_mem b ((mem_countMiddleOccupations m b).mpr hb)]
    · rw [ite_eq_left hba, hbj]
      rfl
    · intro k _ hkb
      have hk : k + step j ≠ a := fun hk => hkb (add_right_cancel (hk.trans hba.symm))
      simp [hk]
  · have hz : a j = 0 := by omega
    rw [hz, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    simp only [relativeEntry_countMiddle, map_sum, one_mul, ContinuousLinearMap.adjoint_comp,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_adjoint,
      sum_apply, smul_apply, ContinuousLinearMap.comp_apply, countMiddleEmbedding_adjoint]
    apply Finset.sum_eq_zero
    intro k _
    have hk : k + step j ≠ a := by
      intro heq
      have ht := congrFun heq j
      change k j + step j j = _ at ht
      simp [step, hz] at ht
    simp [hk]

set_option maxHeartbeats 600000 in
/-- Each quadrature costs at most twice the square root of the next
occupation, and increases the selected occupation cutoff by at most one. -/
theorem newton_hit_weyl_occupation_step (j : Fin d) (z : ℂ) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (z • e j)))) (m : ℕ) {v : H.E}
    (hv : newton_hit_occupation_cut S e he ho m v = v) :
    ∃ w, Graph X.operator v w ∧ newton_hit_occupation_cut S e he ho (m+1) w = w ∧
      ‖w‖ ≤ (2 * ‖z‖ * Real.sqrt ((m : ℝ) + 1)) * ‖v‖ := by
  let T := hitColumns S e he ho
  let M := relativeEntry_countMiddle T m j (fun _ => 1)
  let R := newton_hit_occupation_cut S e he ho (m+1)
  let D : Op H := (-Complex.I) • (z • M - conj z • M.adjoint)
  have hM : ‖M‖ ≤ Real.sqrt ((m : ℝ) + 1) :=
    relativeEntry_countMiddle_norm T m j (fun _ => 1) (by simp)
  have hCol (a : Occupation d) (ha : level a ≤ m) (u : T.rem.E) :
      Graph X.operator (T.V a u) (D (T.V a u)) ∧ R (D (T.V a u)) = D (T.V a u) := by
    have hD : D (T.V a u) = (-Complex.I) •
        ((z * (Real.sqrt ((a j : ℝ) + 1) : ℂ)) • T.V (a + step j) u -
          (conj z * (Real.sqrt (a j : ℝ) : ℂ)) • T.V (faceAuxiliaryPrevious a j) u) := by
      simp only [D, smul_apply, sub_apply, M, relativeEntry_countMiddle_apply,
        hit_middle_adjoint_column T j a ha, ite_eq_left ha, one_mul, smul_smul]
    rw [hD]
    refine ⟨newton_hit_weyl_column_graph S e he ho j z hX a u, ?_⟩
    have hUp : level (a + step j) ≤ m+1 := by rw [level_add_step]; omega
    have hDown : level (faceAuxiliaryPrevious a j) ≤ m+1 := by
      apply (level_mono (k := a) ?_).trans (by omega)
      intro i
      by_cases hi : i = j
      · subst i
        rw [faceAuxiliaryPrevious_self]
        exact Nat.sub_le _ _
      · rw [faceAuxiliaryPrevious_of_ne a hi]
    simp only [map_smul, map_sub]
    have h₁ := wickOccupationCut_apply T (m+1) (a + step j) u
    have h₂ := wickOccupationCut_apply T (m+1) (faceAuxiliaryPrevious a j) u
    change R (T.V (a + step j) u) = _ at h₁
    change R (T.V (faceAuxiliaryPrevious a j) u) = _ at h₂
    rw [h₁, h₂, ite_eq_left hUp, ite_eq_left hDown]
  refine ⟨D v, ?_, ?_, ?_⟩
  · have hSum : ∀ a, Graph X.operator
        (if a ∈ countMiddleOccupations m then T.V a ((countMiddleEmbedding T a).adjoint v) else 0)
        (D (if a ∈ countMiddleOccupations m then T.V a ((countMiddleEmbedding T a).adjoint v) else 0)) := by
      intro a
      by_cases ha : a ∈ countMiddleOccupations m
      · rw [ite_eq_left ha]
        exact (hCol a ((mem_countMiddleOccupations m a).mp ha) _).1
      · rw [ite_eq_right ha, map_zero]
        exact graphMem.mpr X.operator.graph.zero_mem
    have h := graphSum (countMiddleOccupations m) (fun _ => (1 : ℂ)) hSum
    have hv' : (∑ a ∈ countMiddleOccupations m, T.V a ((countMiddleEmbedding T a).adjoint v)) = v := by
      simpa only [newton_hit_occupation_cut, wickOccupationCut, sum_apply,
        ContinuousLinearMap.comp_apply, countMiddleEmbedding, LinearIsometry.coe_toContinuousLinearMap]
        using hv
    simp only [one_smul, Finset.sum_congr rfl (fun a ha => ite_eq_left ha), ← map_sum, hv'] at h
    exact h
  · have hp : (R.comp D).comp (newton_hit_occupation_cut S e he ho m) =
        D.comp (newton_hit_occupation_cut S e he ho m) := by
      apply onTotal (wickOccupation_total T)
      rintro ⟨a,u⟩
      change R (D (wickOccupationCut T m (T.V a u))) = D (wickOccupationCut T m (T.V a u))
      rw [wickOccupationCut_apply]
      by_cases ha : level a ≤ m
      · rw [ite_eq_left ha]
        exact (hCol a ha u).2
      · simp [ha]
    have hh := DFunLike.congr_fun hp v
    simp only [ContinuousLinearMap.comp_apply, hv] at hh
    exact hh
  · calc
      ‖D v‖ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
      _ ≤ (2 * ‖z‖ * Real.sqrt ((m : ℝ) + 1)) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [D]
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_conj, ContinuousLinearMap.adjoint.norm_map]
        linarith [mul_le_mul_of_nonneg_left hM (norm_nonneg z)]

/-- On each original occupation column, the detector acts by the
indicator of the selected count bound. -/
theorem newton_hit_occupation_cut_apply (m : ℕ) (a : Occupation d)
    (w : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    newton_hit_occupation_cut S e he ho m (V a w) =
      if level a ≤ m then V a w else 0 :=
  wickOccupationCut_apply _ m a w

private theorem hit_cut_idem (m : ℕ) :
    let R := newton_hit_occupation_cut S e he ho m
    R.comp R = R := by
  intro R
  apply onTotal (wickOccupation_total (hitColumns S e he ho))
  rintro ⟨a,w⟩
  change R (R ((hitColumns S e he ho).V a w)) = _
  have h := newton_hit_occupation_cut_apply S e he ho m a w
  change R ((hitColumns S e he ho).V a w) = _ at h
  by_cases ha : level a ≤ m
  · rw [ite_eq_left ha] at h
    rw [h]
    exact h
  · rw [ite_eq_right ha] at h
    rw [h, map_zero]

/-- Total number at most `n` implies selected number at most `n`
for any of the physical orthonormal mode lists. -/
theorem newton_hit_occupation_cut_of_number (n : ℕ) {v : H.E}
    (hv : (ShellObservable.number.spectral S).P (Iic (n : ℝ)) v = v) :
    newton_hit_occupation_cut S e he ho n v = v := by
  let T := hitColumns S e he ho
  let P := (ShellObservable.number.spectral S).P (Iic (n : ℝ))
  let R := newton_hit_occupation_cut S e he ho n
  have hPR : P.comp R = P := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change P (R (T.V a w)) = P (T.V a w)
    have hR := wickOccupationCut_apply T n a w
    change R (T.V a w) = _ at hR
    rw [hR]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha]
    rw [ite_eq_right ha, map_zero]
    let A := relativeEntry_countBandNumber (Set.univ : Set Space3) MeasurableSet.univ
    let x := T.V a w
    have hA : (A.spectral S).P (Ici (level a : ℝ)) x = x :=
      relativeEntry_wickOccupation_band_support S e he ho MeasurableSet.univ
        (fun _ => ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim) a w
    symm
    apply S.ext
    intro k
    have hp := ShellObservable.number.spectral_event S (Iic (n : ℝ)) measurableSet_Iic k x
    have hz := S.wave_smul k (0 : ℂ) x
    simp only [zero_smul] at hz
    by_cases hk : k ≤ n
    · have hk' : (k : ℝ) < level a := by exact_mod_cast (show k < level a by omega)
      filter_upwards [hp, hz, A.spectral_event S (Ici (level a : ℝ)) measurableSet_Ici k x]
        with p hp hz hc
      rw [hA] at hc
      have hCount : A.value k p = k := by simp [A, relativeEntry_countBandNumber]
      rw [hCount, ite_eq_right (show (k : ℝ) ∉ Ici (level a : ℝ) from not_le.mpr hk')] at hc
      change S.wave k (P x) p = S.wave k 0 p
      rw [hp, hz, hc, ite_self]
      rfl
    · filter_upwards [hp, hz] with p hp hz
      have hk' : (k : ℝ) ∉ Iic (n : ℝ) := by simpa only [mem_Iic, Nat.cast_le] using hk
      change S.wave k (P x) p = S.wave k 0 p
      rw [hp, hz, ite_eq_right (show ShellObservable.number.value k p ∉ Iic (n : ℝ) from hk')]
      rfl
  have hRP := congrArg ContinuousLinearMap.adjoint hPR
  have hP : P.adjoint = P :=
    (((ShellObservable.number.spectral S).symm _ measurableSet_Iic).adjoint_eq)
  have hR : R.adjoint = R := wickOccupationCut_adjoint T n
  rw [ContinuousLinearMap.adjoint_comp, hP, hR] at hRP
  have hh := DFunLike.congr_fun hRP v
  change R (P v) = P v at hh
  have hvP : P v = v := hv
  rwa [hvP] at hh

private theorem hit_cut_iterates (j : Fin d) (z : ℂ) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (z • e j)))) (m q : ℕ)
    {v : H.E} (hv : newton_hit_occupation_cut S e he ho m v = v) :
    ∃ u : ℕ → H.E, u 0 = v ∧ (∀ i, Graph X.operator (u i) (u (i+1))) ∧
      ∀ i ≤ q, ‖u i‖ ≤ (2 * ‖z‖ * Real.sqrt ((m : ℝ) + q))^i * ‖u 0‖ := by
  let Occ (i : ℕ) := {x : H.E // newton_hit_occupation_cut S e he ho (m+i) x = x}
  have step (i : ℕ) (x : Occ i) := newton_hit_weyl_occupation_step S e he ho j z hX (m+i) x.property
  let f : ∀ i, Occ i := Nat.rec (motive := Occ) ⟨v,hv⟩
    (fun i x => ⟨(step i x).choose, (step i x).choose_spec.2.1⟩)
  refine ⟨fun i => (f i).val, rfl, fun i => (step i (f i)).choose_spec.1, ?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := (step i (f i)).choose_spec.2.2
    change ‖(f (i+1)).val‖ ≤ (2 * ‖z‖ * Real.sqrt ((m+i : ℕ) + 1)) * ‖(f i).val‖ at hstep
    have hsqrt : Real.sqrt ((m+i : ℕ) + 1) ≤ Real.sqrt ((m : ℝ) + q) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast (show m+i+1 ≤ m+q by omega)
    calc
      _ ≤ (2 * ‖z‖ * Real.sqrt ((m : ℝ) + q)) * ‖(f i).val‖ := hstep.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (norm_nonneg _))
      _ ≤ (2 * ‖z‖ * Real.sqrt ((m : ℝ) + q)) *
          ((2 * ‖z‖ * Real.sqrt ((m : ℝ) + q))^i * ‖(f 0).val‖) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = _ := by rw [pow_succ']; ring

/-- Finite total input count and finite selected output occupation give
arbitrary-order decay in the real overlap with any listed mode. This
is a norm bound on the physical displaced vector after the detector,
uniform in the displacement and the incident vector. -/
theorem newton_hit_weyl_low_occupation (j : Fin d) {g : Amp} (hg : Amplitude g)
    (m n q : ℕ) (v : H.E)
    (hv : (ShellObservable.number.spectral S).P (Iic (n : ℝ)) v = v) :
    |2 * (pairAmp g (e j)).re|^q *
        ‖newton_hit_occupation_cut S e he ho m (S.displacement g v)‖ ≤
      (2 * Real.sqrt ((m : ℝ) + q) + 2 * Real.sqrt ((n : ℝ) + q))^q * ‖v‖ := by
  let R := newton_hit_occupation_cut S e he ho m
  let w := S.displacement g v
  let y := R w
  have hy : R y = y := DFunLike.congr_fun (hit_cut_idem S e he ho m) w
  have hR : R.adjoint = R := wickOccupationCut_adjoint _ m
  have hf : Amplitude (Complex.I • e j) := amplitude_smul Complex.I (he j)
  obtain ⟨X,hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨u,hu₀,hu,huN⟩ := hit_cut_iterates S e he ho j Complex.I hX m q hy
  obtain ⟨f,hf₀,hfG,hfN⟩ := hit_cut_iterates S e he ho j Complex.I hX n q
    (newton_hit_occupation_cut_of_number S e he ho n hv)
  have h := newton_hit_weyl_iterates S hf hg hX q u f
    (by positivity) (by positivity) (fun i _ => hu i) (fun i _ => hfG i) huN hfN
  simp only [hu₀, hf₀, Complex.norm_I, mul_one, pair_smul_right, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h
  change |2 * (pairAmp g (e j)).re|^q * ‖⟪y,w⟫_ℂ‖ ≤ _ at h
  have hpair : ⟪y,w⟫_ℂ = ⟪y,y⟫_ℂ := by
    simpa only [hR, hy] using R.adjoint_inner_left w y
  rw [hpair, ← inner_self_re_eq_norm, ← norm_sq_eq_re_inner] at h
  change |2 * (pairAmp g (e j)).re|^q * ‖y‖ ≤ _
  by_cases hzero : ‖y‖ = 0
  · rw [hzero, mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hzero))
    convert h using 1 <;> ring

end Occupations

end QG.Scalar.Laboratory
