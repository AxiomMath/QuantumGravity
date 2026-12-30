import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
import QG.Boson.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Many-particle comparison of two matched orthonormal packet families. -/

noncomputable section

set_option maxHeartbeats 1000000

open MeasureTheory Filter Set
open scoped Classical ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Records

open ScalarModel Boson QG.Scalar.Microscopic

open private AmbientSector packWave sectorRep sectorInner_rep from QG.Boson.Completion
open private occupationList occupationNormalization occupationWave occupationWave_valid
  occupationWave_representatives from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {ι : Type} {n : ℕ}

private structure InnerSpace where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]

attribute [instance] InnerSpace.norm InnerSpace.inner

@[reducible] private def tensorPower (V : InnerSpace) : ℕ → InnerSpace
  | 0 => ⟨ℂ⟩
  | k + 1 => ⟨V.E ⊗[ℂ] (tensorPower V k).E⟩

private def tensorPoint {V : InnerSpace} : (k : ℕ) → (Fin k → V.E) → (tensorPower V k).E
  | 0, _ => (1 : ℂ)
  | k + 1, f => f 0 ⊗ₜ[ℂ] tensorPoint k (f ∘ Fin.succ)

private theorem tensorPoint_inner {V : InnerSpace} (k : ℕ) (f g : Fin k → V.E) :
    ⟪tensorPoint k f, tensorPoint k g⟫_ℂ = ∏ j, ⟪f j, g j⟫_ℂ := by
  induction k with
  | zero => change ⟪(1 : ℂ), 1⟫_ℂ = _; simp
  | succ k ih =>
    rw [tensorPoint, tensorPoint, TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]
    rfl

private def tensorMap {V W : InnerSpace} (f : V.E →L[ℂ] W.E) :
    (k : ℕ) → (tensorPower V k).E →L[ℂ] (tensorPower W k).E
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | k + 1 => TensorProduct.mapL f (tensorMap f k)

private theorem tensorMap_point {V W : InnerSpace} (f : V.E →L[ℂ] W.E)
    (k : ℕ) (v : Fin k → V.E) : tensorMap f k (tensorPoint k v) = tensorPoint k (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tensorMap, tensorPoint, TensorProduct.mapL_tmul, ih, tensorPoint]
    rfl

private def tensorIso {V W : InnerSpace} (f : V.E →ₗᵢ[ℂ] W.E) :
    (k : ℕ) → (tensorPower V k).E →ₗᵢ[ℂ] (tensorPower W k).E
  | 0 => LinearIsometry.id
  | k + 1 => TensorProduct.mapIsometry f (tensorIso f k)

private theorem tensorIso_map {V W : InnerSpace} (f : V.E →ₗᵢ[ℂ] W.E) (k : ℕ) :
    (tensorIso f k).toContinuousLinearMap = tensorMap f.toContinuousLinearMap k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tensorIso, tensorMap, TensorProduct.toContinuousLinearMap_mapIsometry, ih]

private theorem tensorMap_contraction {V W : InnerSpace} {f : V.E →L[ℂ] W.E} (hf : ‖f‖ ≤ 1)
    (k : ℕ) : ‖tensorMap f k‖ ≤ 1 := by
  induction k with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    change ‖TensorProduct.mapL f (tensorMap f k)‖ ≤ 1
    exact (TensorProduct.norm_mapL_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg f) ih).trans hf)

private theorem tensorMap_sub_norm {V W : InnerSpace} {f g : V.E →L[ℂ] W.E}
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (k : ℕ) :
    ‖tensorMap f k - tensorMap g k‖ ≤ (k : ℝ) * ‖f - g‖ := by
  induction k with
  | zero =>
    change ‖ContinuousLinearMap.id ℂ ℂ - ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    simp
  | succ k ih =>
    let F := tensorMap f k
    let G := tensorMap g k
    change ‖TensorProduct.mapL f F - TensorProduct.mapL g G‖ ≤ _
    have split : TensorProduct.mapL f F - TensorProduct.mapL g G =
        TensorProduct.mapL (f - g) F + TensorProduct.mapL g (F - G) := by
      have h₁ : TensorProduct.mapL (f - g) F =
          TensorProduct.mapL f F - TensorProduct.mapL g F := by
        rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_left, sub_add_cancel]
      have h₂ : TensorProduct.mapL g (F - G) =
          TensorProduct.mapL g F - TensorProduct.mapL g G := by
        rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
      rw [h₁, h₂]
      abel
    rw [split]
    calc
      _ ≤ ‖TensorProduct.mapL (f - g) F‖ + ‖TensorProduct.mapL g (F - G)‖ :=
        norm_add_le (TensorProduct.mapL (f - g) F) (TensorProduct.mapL g (F - G))
      _ ≤ ‖f - g‖ * ‖F‖ + ‖g‖ * ‖F - G‖ := add_le_add
        (TensorProduct.norm_mapL_le _ _) (TensorProduct.norm_mapL_le _ _)
      _ ≤ ‖f - g‖ + (k : ℝ) * ‖f - g‖ := add_le_add
        (mul_le_of_le_one_right (norm_nonneg _) (tensorMap_contraction hf k))
        ((mul_le_of_le_one_left (norm_nonneg _) hg).trans ih)
      _ = _ := by rw [Nat.cast_succ]; ring

private def ambientWave (f : Sector n) (hf : ∀ σ, MemLp (fun k => f k σ) 2 volume) :
    AmbientSector n :=
  ((EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval hf)).toLp (packWave f)

private theorem ambientWave_rep (f : Sector n) (hf : ∀ σ, MemLp (fun k => f k σ) 2 volume) :
    sectorRep (ambientWave f hf) =ᵐ[volume] f := by
  filter_upwards [MemLp.coeFn_toLp (f := packWave f)
    ((EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp'
      (MemLp.of_eval hf))] with k hk
  exact congrArg WithLp.ofLp hk

private theorem sectorRep_sum {κ : Type} (s : Finset κ) (f : κ → AmbientSector n) :
    sectorRep (∑ i ∈ s, f i) =ᵐ[volume] ∑ i ∈ s, sectorRep (f i) := by
  filter_upwards [Lp.coeFn_finsetSum s f] with k hk
  funext σ
  simpa only [sectorRep, Finset.sum_apply, WithLp.ofLp_sum] using
    congrFun (congrArg WithLp.ofLp hk) σ

private theorem sectorRep_smul (z : ℂ) (f : AmbientSector n) :
    sectorRep (z • f) =ᵐ[volume] z • sectorRep f := by
  filter_upwards [Lp.coeFn_smul z f] with k hk
  exact congrArg WithLp.ofLp hk

private theorem ambient_eq {u v : AmbientSector n} (h : sectorRep u =ᵐ[volume] sectorRep v) : u = v := by
  apply Lp.ext
  exact h.mono fun _ hk => WithLp.ofLp_injective 2 hk

private def orderedPoint (f : Fin n → Amp) (hf : ∀ j, Amplitude (f j)) : AmbientSector n :=
  ambientWave (productSector f) (product_mem hf)

private theorem orderedPoint_inner (f g : Fin n → Amp) (hf : ∀ j, Amplitude (f j))
    (hg : ∀ j, Amplitude (g j)) :
    ⟪orderedPoint f hf, orderedPoint g hg⟫_ℂ = ∏ j, pairAmp (f j) (g j) := by
  rw [orderedPoint, orderedPoint, ← sectorInner_rep,
    sectorInner_congr (ambientWave_rep _ _) (ambientWave_rep _ _), product_inner]

private def occupationTensor {V : InnerSpace} (e : ι → V.E) (a : ι →₀ ℕ) :
    (tensorPower V (occupationList a).length).E :=
  let z := occupationNormalization a / ((occupationList a).length.factorial : ℂ)
  z • ∑ π : Equiv.Perm (Fin (occupationList a).length),
    tensorPoint (occupationList a).length (e ∘ (occupationList a).get ∘ π.symm)

private theorem tensorMap_occupationTensor {V W : InnerSpace} (f : V.E →L[ℂ] W.E)
    (e : ι → V.E) (a : ι →₀ ℕ) :
    tensorMap f (occupationList a).length (occupationTensor e a) = occupationTensor (f ∘ e) a := by
  simp only [occupationTensor, map_smul, map_sum, tensorMap_point, Function.comp_assoc]

private abbrev amplitudeSpace : InnerSpace := ⟨RealFrameAmbient⟩

private theorem permuted_product (f : Fin n → Amp) (π : Equiv.Perm (Fin n))
    (k : Shell n) (σ : Spins n) : productSector f (k ∘ π) (σ ∘ π) =
      productSector (f ∘ π.symm) k σ := by
  simpa [productSector, Function.comp_apply] using
    Equiv.prod_comp π (fun j => f (π.symm j) (k j) (σ j))

private theorem ambientOccupation_sum (e : ι → Amp) (he : ∀ i, Amplitude (e i)) (a : ι →₀ ℕ) :
    ambientWave (occupationWave e a) (occupationWave_valid e he a).1 =
      (occupationNormalization a / ((occupationList a).length.factorial : ℂ)) •
        ∑ π : Equiv.Perm (Fin (occupationList a).length),
          orderedPoint (e ∘ (occupationList a).get ∘ π.symm) (fun _ => he _) := by
  let f := e ∘ (occupationList a).get
  let z := occupationNormalization a / ((occupationList a).length.factorial : ℂ)
  let g := fun π : Equiv.Perm (Fin (occupationList a).length) =>
    orderedPoint (f ∘ π.symm) (fun _ => he _)
  apply ambient_eq
  change sectorRep (ambientWave (occupationWave e a) (occupationWave_valid e he a).1) =ᵐ[volume]
    sectorRep (z • ∑ π, g π)
  have hRep (π : Equiv.Perm (Fin (occupationList a).length)) :
      sectorRep (g π) =ᵐ[volume] productSector (f ∘ π.symm) := ambientWave_rep _ _
  filter_upwards [ambientWave_rep _ _, sectorRep_smul z (∑ π, g π),
    sectorRep_sum Finset.univ g, ae_all_iff.mpr hRep] with k hk hs hsum hp
  funext σ
  rw [hk, hs]
  simp only [occupationWave, Pi.smul_apply, smul_eq_mul, symmetrize]
  rw [hsum]
  simp only [Finset.sum_apply, hp, z, mul_div_assoc', div_mul_eq_mul_div]
  congr 2
  exact Finset.sum_congr rfl fun π _ => permuted_product f π k σ

private theorem occupationTensor_inner {K : Hilbert} (S : Sectors K) [DecidableEq ι]
    (e g : ι → Amp) (he : ∀ i, Amplitude (e i)) (hg : ∀ i, Amplitude (g i))
    (hoe : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hog : ∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0) (a : ι →₀ ℕ) :
    ⟪occupationTensor (V := amplitudeSpace) (ampLp ∘ e) a,
      occupationTensor (V := amplitudeSpace) (ampLp ∘ g) a⟫_ℂ =
    ⟪visitOccupationVector S e he hoe a, visitOccupationVector S g hg hog a⟫_ℂ := by
  let v := visitOccupationVector S e he hoe a
  let w := visitOccupationVector S g hg hog a
  have hve := occupationWave_representatives S e he hoe a
  have hwg := occupationWave_representatives S g hg hog a
  change _ = ⟪v, w⟫_ℂ
  rw [← (S.inner v w).tsum_eq, tsum_eq_single (occupationList a).length]
  · rw [sectorInner_congr hve.1 hwg.1]
    have hL : sectorInner (occupationWave e a) (occupationWave g a) =
        ⟪ambientWave _ (occupationWave_valid e he a).1,
          ambientWave _ (occupationWave_valid g hg a).1⟫_ℂ := by
      rw [← sectorInner_rep, sectorInner_congr (ambientWave_rep _ _) (ambientWave_rep _ _)]
    rw [hL, ambientOccupation_sum e he a, ambientOccupation_sum g hg a]
    simp only [occupationTensor, inner_smul_left, inner_smul_right, inner_sum, sum_inner,
      tensorPoint_inner, orderedPoint_inner, Function.comp_apply, ampLp_inner (he _) (hg _)]
  · intro m hm
    rw [sectorInner_congr (hve.2 m hm) EventuallyEq.rfl]
    simp [sectorInner]

private abbrev coefficientSpace (ι : Type) [Fintype ι] : InnerSpace := ⟨EuclideanSpace ℂ ι⟩

variable [Fintype ι] [DecidableEq ι]

/-- The isometric one-particle synthesis in the physical Lebesgue Hilbert space. -/
def packetSynthesis (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] RealFrameAmbient := by
  let B := EuclideanSpace.basisFun ι ℂ
  let F := B.toBasis.constr ℂ (ampLp ∘ e)
  have hF (i : ι) : F (B.toBasis i) = ampLp (e i) := Module.Basis.constr_basis B.toBasis ℂ _ i
  have hB : Orthonormal ℂ (B.toBasis : ι → EuclideanSpace ℂ ι) := B.orthonormal
  have hOrtho : Orthonormal ℂ (F ∘ B.toBasis) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪F (B.toBasis i), F (B.toBasis j)⟫_ℂ = _
    rw [hF, hF, ampLp_inner (he i) (he j)]
    exact ho i j
  exact F.isometryOfOrthonormal (v := B.toBasis) hB hOrtho

@[simp] theorem packetSynthesis_basis (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i : ι) :
    packetSynthesis e he ho (EuclideanSpace.basisFun ι ℂ i) = ampLp (e i) := by
  exact Module.Basis.constr_basis (EuclideanSpace.basisFun ι ℂ).toBasis ℂ (ampLp ∘ e) i

set_option maxHeartbeats 2000000 in
/-- The same normalized word in two orthonormal families costs at most its
degree times the one-particle synthesis operator norm, uniformly over words. -/
theorem visitOccupationVector_sub_norm_le {K : Hilbert} (S : Sectors K)
    (e g : ι → Amp) (he : ∀ i, Amplitude (e i)) (hg : ∀ i, Amplitude (g i))
    (hoe : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hog : ∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0) (a : ι →₀ ℕ) :
    ‖visitOccupationVector S e he hoe a - visitOccupationVector S g hg hog a‖ ≤
      ((a.sum (fun _ k => k) : ℕ) : ℝ) *
        ‖(packetSynthesis e he hoe).toContinuousLinearMap -
          (packetSynthesis g hg hog).toContinuousLinearMap‖ := by
  let E := packetSynthesis e he hoe
  let F := packetSynthesis g hg hog
  let B : ι → (coefficientSpace ι).E := EuclideanSpace.basisFun ι ℂ
  let x := occupationTensor (V := coefficientSpace ι) B a
  let n := (occupationList a).length
  let ve := occupationTensor (V := amplitudeSpace) (ampLp ∘ e) a
  let vf := occupationTensor (V := amplitudeSpace) (ampLp ∘ g) a
  have heq : tensorMap (V := coefficientSpace ι) (W := amplitudeSpace) E.toContinuousLinearMap n x = ve := by
    rw [tensorMap_occupationTensor]
    congr 1
    funext i
    exact packetSynthesis_basis e he hoe i
  have hfq : tensorMap (V := coefficientSpace ι) (W := amplitudeSpace) F.toContinuousLinearMap n x = vf := by
    rw [tensorMap_occupationTensor]
    congr 1
    funext i
    exact packetSynthesis_basis g hg hog i
  have hnorm : ‖x‖ = 1 := by
    have h := occupationTensor_inner S e e he he hoe hoe a
    rw [visitOccupationVector_inner, ite_eq_left rfl] at h
    have hr : ‖ve‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, RCLike.one_re]
    let I := tensorIso (V := coefficientSpace ι) (W := amplitudeSpace) E n
    have hi : ‖I.toContinuousLinearMap x‖ = ‖x‖ := I.norm_map x
    change ‖(tensorIso (V := coefficientSpace ι) (W := amplitudeSpace) E n).toContinuousLinearMap x‖ = ‖x‖ at hi
    rw [tensorIso_map, heq] at hi
    rw [← hi]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hr.trans (one_pow 2).symm)
  have hcompare : ‖visitOccupationVector S e he hoe a - visitOccupationVector S g hg hog a‖ = ‖ve - vf‖ := by
    have hee : ⟪ve, ve⟫_ℂ = ⟪visitOccupationVector S e he hoe a, visitOccupationVector S e he hoe a⟫_ℂ :=
      occupationTensor_inner S e e he he hoe hoe a
    have hff : ⟪vf, vf⟫_ℂ = ⟪visitOccupationVector S g hg hog a, visitOccupationVector S g hg hog a⟫_ℂ :=
      occupationTensor_inner S g g hg hg hog hog a
    have hef : ⟪ve, vf⟫_ℂ = ⟪visitOccupationVector S e he hoe a, visitOccupationVector S g hg hog a⟫_ℂ :=
      occupationTensor_inner S e g he hg hoe hog a
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hee, hff, hef]
  have hdegree : n = a.sum (fun _ k => k) := by
    change (occupationList a).length = _
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  rw [← hdegree, hcompare, ← heq, ← hfq]
  let D := tensorMap (V := coefficientSpace ι) (W := amplitudeSpace) E.toContinuousLinearMap n -
    tensorMap (V := coefficientSpace ι) (W := amplitudeSpace) F.toContinuousLinearMap n
  change ‖D x‖ ≤ _
  refine (D.le_opNorm x).trans ?_
  rw [hnorm, mul_one]
  exact tensorMap_sub_norm E.norm_toContinuousLinearMap_le F.norm_toContinuousLinearMap_le n

/-- The one-particle operator norm is controlled by the square sum of the
matched column errors. -/
theorem packetSynthesis_sub_norm_le (e g : ι → Amp) (he : ∀ i, Amplitude (e i))
    (hg : ∀ i, Amplitude (g i))
    (hoe : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hog : ∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0) :
    ‖(packetSynthesis e he hoe).toContinuousLinearMap -
      (packetSynthesis g hg hog).toContinuousLinearMap‖ ≤
        Real.sqrt (∑ i, ‖ampLp (e i) - ampLp (g i)‖ ^ 2) := by
  let D := (packetSynthesis e he hoe).toContinuousLinearMap -
    (packetSynthesis g hg hog).toContinuousLinearMap
  let B := EuclideanSpace.basisFun ι ℂ
  let err (i : ι) := ‖ampLp (e i) - ampLp (g i)‖
  apply D.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  have hx : D x = ∑ i, x i • (ampLp (e i) - ampLp (g i)) := by
    conv_lhs => rw [← B.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change x i • (packetSynthesis e he hoe (B i) - packetSynthesis g hg hog (B i)) = _
    rw [packetSynthesis_basis e he hoe i, packetSynthesis_basis g hg hog i]
  have hz : Real.sqrt (∑ i, ‖x i‖ ^ 2) = ‖x‖ := by
    rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hx]
  calc
    _ ≤ ∑ i, ‖x i‖ * err i := by
      simpa only [norm_smul, err] using
        norm_sum_le Finset.univ (fun i => x i • (ampLp (e i) - ampLp (g i)))
    _ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, err i ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [hz, mul_comm]

/-- Uniform per-column errors cost at most `sqrt (card ι)` at one particle
and a further factor of the occupied degree for the normalized word. -/
theorem visitOccupationVector_sub_norm_le_of_columns {K : Hilbert} (S : Sectors K)
    (e g : ι → Amp) (he : ∀ i, Amplitude (e i)) (hg : ∀ i, Amplitude (g i))
    (hoe : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hog : ∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0) (a : ι →₀ ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hcol : ∀ i, ‖ampLp (e i) - ampLp (g i)‖ ≤ ε) :
    ‖visitOccupationVector S e he hoe a - visitOccupationVector S g hg hog a‖ ≤
      ((a.sum (fun _ k => k) : ℕ) : ℝ) * (Real.sqrt (Fintype.card ι : ℝ) * ε) := by
  have hsum : (∑ i, ‖ampLp (e i) - ampLp (g i)‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
    calc
      _ ≤ ∑ _ : ι, ε ^ 2 := Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) hε).mpr (hcol i)
      _ = _ := by simp
  have hnorm := (packetSynthesis_sub_norm_le e g he hg hoe hog).trans (Real.sqrt_le_sqrt hsum)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε] at hnorm
  exact (visitOccupationVector_sub_norm_le S e g he hg hoe hog a).trans
    (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))

end QG.Scalar.Records
