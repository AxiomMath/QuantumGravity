import QG.Scalar.BlackHoles.Records.OpticalTransport.NearPacketOccupation
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedFreeGraph
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Operator-norm control of the forcing of a normalized physical occupation word. -/

noncomputable section

set_option maxHeartbeats 2000000

open Filter MeasureTheory
open scoped Classical InnerProductSpace TensorProduct Topology

namespace QG.Scalar.Records

open ScalarModel Boson Recognition
open QG.Scalar.Geometry (amplitudeSpace)
open private InnerSpace InnerSpace.E tensorPower tensorMap tensorIso tensorIso_map
  tensorMap_occupationTensor occupationTensor coefficientSpace from
  QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private occupationProductAt_inner screenedSpace from QG.Scalar.BlackHoles.Records.OpticalTransport.NearPacketOccupation
open private occupationList occupationList_get_mem occupationNormalization from
  QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private theorem tensorMap_norm_le_pow {X Y : InnerSpace} {R : ℝ}
    {V : InnerSpace.E X →L[ℂ] InnerSpace.E Y} (hR : 0 ≤ R) (hV : ‖V‖ ≤ R) (n : ℕ) :
    ‖tensorMap V n‖ ≤ R ^ n := by
  induction n with
  | zero => simp [tensorMap]
  | succ n ih =>
    rw [tensorMap, pow_succ']
    exact (TensorProduct.norm_mapL_le _ _).trans
      (mul_le_mul hV ih (norm_nonneg _) hR)

private theorem tensorMap_sub_norm_le_pow {X Y : InnerSpace} {R : ℝ}
    {V W : InnerSpace.E X →L[ℂ] InnerSpace.E Y}
    (hR : 0 ≤ R) (hV : ‖V‖ ≤ R) (hW : ‖W‖ ≤ R) (n : ℕ) :
    ‖tensorMap V n - tensorMap W n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖V - W‖ := by
  induction n with
  | zero => simp [tensorMap]
  | succ n ih =>
    let A := tensorMap V n
    let B := tensorMap W n
    change ‖TensorProduct.mapL V A - TensorProduct.mapL W B‖ ≤ _
    have h₁ : TensorProduct.mapL (V - W) A =
        TensorProduct.mapL V A - TensorProduct.mapL W A := by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_left, sub_add_cancel]
    have h₂ : TensorProduct.mapL W (A - B) =
        TensorProduct.mapL W A - TensorProduct.mapL W B := by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
    have hs : TensorProduct.mapL V A - TensorProduct.mapL W B =
        TensorProduct.mapL (V - W) A + TensorProduct.mapL W (A - B) := by
      rw [h₁, h₂]
      abel
    rw [hs]
    calc
      _ ≤ ‖TensorProduct.mapL (V - W) A‖ + ‖TensorProduct.mapL W (A - B)‖ :=
        norm_add_le (TensorProduct.mapL (V - W) A) (TensorProduct.mapL W (A - B))
      _ ≤ ‖V - W‖ * ‖A‖ + ‖W‖ * ‖A - B‖ :=
        add_le_add (TensorProduct.norm_mapL_le _ _) (TensorProduct.norm_mapL_le _ _)
      _ ≤ ‖V - W‖ * R ^ n + R * ((n : ℝ) * R ^ (n - 1) * ‖V - W‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (tensorMap_norm_le_pow hR hV n) (norm_nonneg _))
          (mul_le_mul hW ih (norm_nonneg _) hR)
      _ = _ := by
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ']; ring

variable {c : Constants} {ι : Type} [Fintype ι]

private theorem coefficientOccupation_norm (x : Realized c)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] amplitudeSpace) (a : ι →₀ ℕ) :
    ‖occupationTensor (V := coefficientSpace ι) (EuclideanSpace.basisFun ι ℂ) a‖ = 1 := by
  let B : ι → EuclideanSpace ℂ ι := EuclideanSpace.basisFun ι ℂ
  let u := occupationTensor (V := coefficientSpace ι) B a
  let I := tensorIso (V := coefficientSpace ι) (W := screenedSpace) U (occupationList a).length
  have hI : ‖I.toContinuousLinearMap u‖ = ‖u‖ := I.norm_map u
  change ‖(tensorIso (V := coefficientSpace ι) (W := screenedSpace) U
    (occupationList a).length).toContinuousLinearMap u‖ = ‖u‖ at hI
  rw [tensorIso_map, tensorMap_occupationTensor] at hI
  change ‖u‖ = 1
  rw [← hI]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hO : Orthonormal ℂ (U ∘ B) := (EuclideanSpace.basisFun ι ℂ).orthonormal.comp_linearIsometry U
  have hP : ⟪occupationProductAt x (U ∘ B) a, occupationProductAt x (U ∘ B) a⟫_ℂ = 1 :=
    (normalizedOccupiedProduct_inner x (U ∘ B) hO a a).trans (ite_eq_left rfl)
  change ‖occupationTensor (V := screenedSpace) (U ∘ B) a‖ ^ 2 = (1 : ℝ) ^ 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), occupationProductAt_inner x, hP, RCLike.one_re, one_pow]

private theorem occupationProductAt_sub_norm_le_pow (x : Realized c)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] amplitudeSpace)
    (V W : EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace) (a : ι →₀ ℕ)
    {R : ℝ} (hR : 0 ≤ R) (hV : ‖V‖ ≤ R) (hW : ‖W‖ ≤ R) :
    let n := (occupationList a).length
    let B := EuclideanSpace.basisFun ι ℂ
    ‖occupationProductAt x (V ∘ B) a - occupationProductAt x (W ∘ B) a‖ ≤
      (n : ℝ) * R ^ (n - 1) * ‖V - W‖ := by
  let B : ι → EuclideanSpace ℂ ι := EuclideanSpace.basisFun ι ℂ
  let n := (occupationList a).length
  let u := occupationTensor (V := coefficientSpace ι) B a
  let v := occupationTensor (V := screenedSpace) (V ∘ B) a
  let w := occupationTensor (V := screenedSpace) (W ∘ B) a
  have hcompare : ‖occupationProductAt x (V ∘ B) a - occupationProductAt x (W ∘ B) a‖ = ‖v - w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hvv : ⟪v, v⟫_ℂ = ⟪occupationProductAt x (V ∘ B) a, occupationProductAt x (V ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (V ∘ B) (V ∘ B) a
    have hvw : ⟪v, w⟫_ℂ = ⟪occupationProductAt x (V ∘ B) a, occupationProductAt x (W ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (V ∘ B) (W ∘ B) a
    have hww : ⟪w, w⟫_ℂ = ⟪occupationProductAt x (W ∘ B) a, occupationProductAt x (W ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (W ∘ B) (W ∘ B) a
    simp only [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hvv, hvw, hww]
  dsimp only
  rw [hcompare, ← show tensorMap (V := coefficientSpace ι) (W := screenedSpace) V n u = v from
      tensorMap_occupationTensor (V := coefficientSpace ι) (W := screenedSpace) V B a,
    ← show tensorMap (V := coefficientSpace ι) (W := screenedSpace) W n u = w from
      tensorMap_occupationTensor (V := coefficientSpace ι) (W := screenedSpace) W B a]
  let D := tensorMap (V := coefficientSpace ι) (W := screenedSpace) V n -
    tensorMap (V := coefficientSpace ι) (W := screenedSpace) W n
  change ‖D u‖ ≤ _
  refine (D.le_opNorm u).trans ?_
  rw [show ‖u‖ = 1 from coefficientOccupation_norm x U a, mul_one]
  exact tensorMap_sub_norm_le_pow hR hV hW n

/-- Replace exactly one ordered leg at a time and retain the reference
occupation factorial outside the sum. Repeated labels occur with their
full multiplicities. -/
def occupationSubstitution (x : Realized c) (v e : ι → amplitudeSpace) (a : ι →₀ ℕ) : x.H.E :=
  occupationNormalization a •
    ∑ j : Fin (occupationList a).length, occupiedProduct x (occupationList a).length
      (Function.update (v ∘ (occupationList a).get) j (e ((occupationList a).get j)))

omit [Fintype ι] in
private theorem occupationProductAt_hasDerivAt (x : Realized c) (a : ι →₀ ℕ)
    {v : ℝ → ι → amplitudeSpace} {e : ι → amplitudeSpace} {q : ℝ}
    (hd : ∀ i ∈ a.support, HasDerivAt (fun t => v t i) (e i) q) :
    HasDerivAt (fun t => occupationProductAt x (v t) a) (occupationSubstitution x (v q) e a) q := by
  let n := (occupationList a).length
  let l := (occupationList a).get
  let P := occupiedProduct x n
  let p := fun t : ℝ => fun j : Fin n => v t (l j)
  let e' := fun j : Fin n => e (l j)
  have hv : HasDerivAt p e' q := hasDerivAt_pi.mpr fun j => hd (l j) (occupationList_get_mem a j)
  have h := ((P.restrictScalars ℝ).hasFDerivAt (p q)).comp_hasDerivAt q hv
  rw [ContinuousMultilinearMap.linearDeriv_apply] at h
  exact h.const_smul (occupationNormalization a)

/-- A bound in the physical Lebesgue Fock Hilbert norm, uniform in
the occupation word at fixed degree and in the two synthesis maps.
The error is measured in the one-particle operator norm. -/
theorem occupationSubstitution_norm_le (x : Realized c)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] amplitudeSpace)
    (V E : EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace) (a : ι →₀ ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hV : ‖V‖ ≤ 1 + ε) :
    let B := EuclideanSpace.basisFun ι ℂ
    let N := a.sum (fun _ k => k)
    ‖occupationSubstitution x (V ∘ B) (E ∘ B) a‖ ≤
      (N : ℝ) * (1 + ε) ^ (N - 1) * ‖E‖ := by
  let B := EuclideanSpace.basisFun ι ℂ
  let n := (occupationList a).length
  let R := fun t : ℝ => 1 + ε + ‖t‖ * ‖E‖
  let F := fun t : ℝ => occupationProductAt x ((V + (t : ℂ) • E) ∘ B) a
  let z := occupationSubstitution x (V ∘ B) (E ∘ B) a
  have hd : HasDerivAt F z 0 := by
    have h := occupationProductAt_hasDerivAt x a
      (v := fun t : ℝ => (V + (t : ℂ) • E) ∘ B) (q := 0) (e := E ∘ B) (by
        intro i _
        have hpath : (fun t : ℝ => (V + (t : ℂ) • E) (B i)) =
            fun t : ℝ => V (B i) + t • E (B i) := by
          funext t
          change V (B i) + (t : ℂ) • E (B i) = V (B i) + t • E (B i)
          exact congrArg (V (B i) + ·) (RCLike.real_smul_eq_coe_smul (K := ℂ) t (E (B i))).symm
        change HasDerivAt (fun t : ℝ => (V + (t : ℂ) • E) (B i)) (E (B i)) 0
        rw [hpath]
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id (0 : ℝ)).smul_const (E (B i))).const_add (V (B i))))
    simpa [F, z] using h
  have hcont : ContinuousAt (fun t => (n : ℝ) * R t ^ (n - 1) * ‖E‖) (0 : ℝ) := by
    fun_prop
  have hlim : Tendsto (fun t => (n : ℝ) * R t ^ (n - 1) * ‖E‖) (𝓝[≠] (0 : ℝ))
      (𝓝 ((n : ℝ) * (1 + ε) ^ (n - 1) * ‖E‖)) := by
    simpa [R] using hcont.mono_left nhdsWithin_le_nhds
  have hb : ‖z‖ ≤ (n : ℝ) * (1 + ε) ^ (n - 1) * ‖E‖ := by
    apply le_of_tendsto_of_tendsto hd.tendsto_slope.norm hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    have hR : 0 ≤ R t := by dsimp [R]; positivity
    have hVR : ‖V‖ ≤ R t := hV.trans (le_add_of_nonneg_right (by positivity))
    have hsmul : ‖(t : ℂ) • E‖ ≤ ‖t‖ * ‖E‖ := by
      rw [← Complex.norm_real t]
      exact ContinuousLinearMap.opNorm_smul_le (t : ℂ) E
    have hTR : ‖V + (t : ℂ) • E‖ ≤ R t :=
      (norm_add_le V ((t : ℂ) • E)).trans (add_le_add hV hsmul)
    have hdiff := occupationProductAt_sub_norm_le_pow x U (V + (t : ℂ) • E) V a hR hTR hVR
    dsimp only at hdiff
    have hcancel : V + (t : ℂ) • E - V = (t : ℂ) • E := by abel
    rw [hcancel] at hdiff
    rw [slope_def_module, sub_zero, norm_smul, norm_inv]
    have hF : F 0 = occupationProductAt x (V ∘ B) a := by simp [F]
    rw [hF]
    calc
      _ ≤ ‖t‖⁻¹ * ((n : ℝ) * R t ^ (n - 1) * (‖t‖ * ‖E‖)) :=
        mul_le_mul_of_nonneg_left
          (hdiff.trans (mul_le_mul_of_nonneg_left hsmul (by positivity))) (by positivity)
      _ = _ := by
        have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht₀
        field_simp
  have hdegree : n = a.sum (fun _ k => k) := by
    change (occupationList a).length = _
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  dsimp only
  rw [← hdegree]
  exact hb

omit [Fintype ι] in
/-- The normalized sum of occupied frequency substitutions lies on the
realized free-frequency graph when every occupied column has its true
Lebesgue one-particle frequency image. -/
theorem occupationProductAt_energy_graph (x : Realized c) (v w : ι → amplitudeSpace)
    (a : ι →₀ ℕ)
    (hw : ∀ i ∈ a.support, ∀ᵐ k ∂volume, frameRep (w i) k =
      ((c.hbar * ‖k‖ : ℝ) : ℂ) • frameRep (v i) k) :
    Graph x.F.energy.operator (occupationProductAt x v a) (occupationSubstitution x v w a) := by
  have h := occupiedProduct_energy_graph x (v ∘ (occupationList a).get)
    (w ∘ (occupationList a).get) (fun j => hw _ (occupationList_get_mem a j))
  exact graphMem.mpr (x.F.energy.operator.graph.smul_mem (occupationNormalization a) (graphMem.mp h))

/-- The occupied derivative splits into the free graph image and the
reference-factorial error sum. The hypotheses are at the specified date
and on the occupied labels for the Lebesgue frequency relation. -/
theorem occupationProductAt_derivative_forcing (x : Realized c)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] amplitudeSpace)
    {V : ℝ → EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace}
    {W E : EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace} (a : ι →₀ ℕ)
    {q ε : ℝ} (hε : 0 ≤ ε) (hV : ‖V q‖ ≤ 1 + ε)
    (hd : ∀ i ∈ a.support,
      HasDerivAt (fun t => V t (EuclideanSpace.basisFun ι ℂ i))
        (-Complex.I • W (EuclideanSpace.basisFun ι ℂ i) + E (EuclideanSpace.basisFun ι ℂ i)) q)
    (hw : ∀ i ∈ a.support, ∀ᵐ k ∂volume,
      frameRep (W (EuclideanSpace.basisFun ι ℂ i)) k =
      ((c.hbar * ‖k‖ : ℝ) : ℂ) • frameRep (V q (EuclideanSpace.basisFun ι ℂ i)) k) :
    let B := EuclideanSpace.basisFun ι ℂ
    let u := fun t => occupationProductAt x (V t ∘ B) a
    let y := occupationSubstitution x (V q ∘ B) (W ∘ B) a
    let r := occupationSubstitution x (V q ∘ B) (E ∘ B) a
    let N := a.sum (fun _ k => k)
    Graph x.F.energy.operator (u q) y ∧
      HasDerivAt u (-Complex.I • y + r) q ∧
      ‖r‖ ≤ (N : ℝ) * (1 + ε) ^ (N - 1) * ‖E‖ := by
  let B := EuclideanSpace.basisFun ι ℂ
  refine ⟨occupationProductAt_energy_graph x _ _ a hw, ?_,
    occupationSubstitution_norm_le x U (V q) E a hε hV⟩
  have hv := occupationProductAt_hasDerivAt x a (v := fun t => V t ∘ B)
    (e := fun i => -Complex.I • W (B i) + E (B i)) (q := q) hd
  convert hv using 1
  unfold occupationSubstitution
  simp only [ContinuousMultilinearMap.map_update_add, ContinuousMultilinearMap.map_update_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm (occupationNormalization a) (-Complex.I),
    Function.comp_apply, B]

end QG.Scalar.Records
