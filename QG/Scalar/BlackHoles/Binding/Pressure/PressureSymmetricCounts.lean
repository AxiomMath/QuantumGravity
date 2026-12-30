import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
import QG.Boson.Sectors

/-! Volume V. Restriction of the ordered hard tensor powers to the symmetric eight- and
nine-particle sectors. -/

noncomputable section

open scoped Classical InnerProductSpace
open MeasureTheory
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open QG.Scalar.Binding.PressureHardExterior

namespace QG.Scalar.Binding.PressureSymmetricCounts

variable {H K G : Hilbert} (T : TensorModel H)

/-- The ordered product of the specified legs and a vector in the vacuum line. -/
def orderedProduct : (n : ℕ) → (Fin n → H.E) → (T.carrier 0).E → (T.carrier n).E
  | 0, _, z => z
  | n + 1, f, z => (T.split n).pair (f 0) (orderedProduct n (f ∘ Fin.succ) z)

theorem orderedProduct_inner (n : ℕ) (f g : Fin n → H.E) (z w : (T.carrier 0).E) :
    ⟪orderedProduct T n f z, orderedProduct T n g w⟫_ℂ =
      (∏ i, ⟪f i, g i⟫_ℂ) * ⟪z, w⟫_ℂ := by
  induction n with
  | zero => simp [orderedProduct]
  | succ n ih =>
    rw [orderedProduct, orderedProduct, (T.split n).inner, ih, Fin.prod_univ_succ]
    exact (mul_assoc _ _ _).symm

private theorem orderedProduct_total (n : ℕ) :
    Total (fun p : (Fin n → H.E) × (T.carrier 0).E => orderedProduct T n p.1 p.2) := by
  induction n with
  | zero =>
    apply (totalSpan _).mpr
    have hr : Set.range (fun p : (Fin 0 → H.E) × (T.carrier 0).E =>
        orderedProduct T 0 p.1 p.2) = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => ⟨⟨Fin.elim0, z⟩, rfl⟩⟩
    rw [hr, Submodule.span_univ]
    exact dense_univ
  | succ n ih =>
    apply (totalSpan _).mpr
    apply Dense.of_closure
    let M := Submodule.span ℂ (Set.range
      (fun p : (Fin (n+1) → H.E) × (T.carrier 0).E => orderedProduct T (n+1) p.1 p.2))
    change Dense (M.topologicalClosure : Set (T.carrier (n+1)).E)
    apply (T.split n).full.mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    let L := pairWith (swapLegs (T.split n)) x
    let U := M.topologicalClosure.comap L.toLinearMap
    have hU : IsClosed (U : Set (T.carrier n).E) :=
      M.isClosed_topologicalClosure.preimage L.continuous
    have hSpan : (Submodule.span ℂ (Set.range
        (fun p : (Fin n → H.E) × (T.carrier 0).E => orderedProduct T n p.1 p.2)) :
        Set (T.carrier n).E) ⊆ (U : Set _) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨f, z⟩, rfl⟩
      apply M.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨⟨Fin.cons x f, z⟩, ?_⟩
      change orderedProduct T (n+1) (Fin.cons x f) z = L (orderedProduct T n f z)
      have hf : Fin.cons x f ∘ Fin.succ = f := by
        funext i
        simp
      rw [orderedProduct, Fin.cons_zero, hf]
      rfl
    exact (closure_minimal hSpan hU) (((totalSpan _).mp ih) y)

theorem tensorPower_orderedProduct (A : Op H) (n : ℕ) (f : Fin n → H.E)
    (z : (T.carrier 0).E) :
    tensorPower T A n (orderedProduct T n f z) = orderedProduct T n (A ∘ f) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedProduct, tensorPower, tensorOperator_pair, ih, orderedProduct]
    rfl

private theorem legPermutation_exists (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∃ U : Unitary (T.carrier n) (T.carrier n),
      ∀ p : (Fin n → H.E) × (T.carrier 0).E,
        U (orderedProduct T n p.1 p.2) = orderedProduct T n (p.1 ∘ σ) p.2 := by
  let f (p : (Fin n → H.E) × (T.carrier 0).E) := orderedProduct T n p.1 p.2
  let g (p : (Fin n → H.E) × (T.carrier 0).E) := orderedProduct T n (p.1 ∘ σ) p.2
  have hRange : Set.range g = Set.range f := by
    ext v
    constructor
    · rintro ⟨⟨q,z⟩, rfl⟩
      exact ⟨⟨q ∘ σ,z⟩, rfl⟩
    · rintro ⟨⟨q,z⟩, rfl⟩
      refine ⟨⟨q ∘ σ.symm,z⟩, ?_⟩
      change orderedProduct T n ((q ∘ σ.symm) ∘ σ) z = orderedProduct T n q z
      rw [show (q ∘ σ.symm) ∘ σ = q from funext fun i => by simp]
  have hTotal := orderedProduct_total T n
  have hTotal' : Total g := (totalSpan _).mpr (hRange.symm ▸ (totalSpan _).mp hTotal)
  apply totalEquiv hTotal hTotal'
  ext p q
  simp only [Matrix.gram_apply, g, orderedProduct_inner, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => ⟪p.1 i, q.1 i⟫_ℂ)]

/-- Permute identical legs on the completed ordered product, leaving the vacuum line fixed. -/
def legPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) : Unitary (T.carrier n) (T.carrier n) :=
  (legPermutation_exists T n σ).choose

theorem legPermutation_orderedProduct (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin n → H.E) (z : (T.carrier 0).E) :
    legPermutation T n σ (orderedProduct T n f z) = orderedProduct T n (f ∘ σ) z :=
  (legPermutation_exists T n σ).choose_spec (f,z)

/-- Applying the same one-leg operator on all legs commutes with every permutation. -/
theorem tensorPower_commutes_legPermutation (A : Op H) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Commute (tensorPower T A n) (legPermutation T n σ).toLinearIsometry.toContinuousLinearMap := by
  apply onTotal (orderedProduct_total T n)
  rintro ⟨f,z⟩
  change tensorPower T A n (legPermutation T n σ (orderedProduct T n f z)) =
    legPermutation T n σ (tensorPower T A n (orderedProduct T n f z))
  simp only [legPermutation_orderedProduct, tensorPower_orderedProduct, Function.comp_assoc]

/-- The closed subspace of ordered vectors fixed by every leg permutation. -/
def symmetricSubspace (n : ℕ) : Submodule ℂ (T.carrier n).E :=
  ⨅ σ : Equiv.Perm (Fin n), ((legPermutation T n σ).toLinearIsometry.toContinuousLinearMap -
    (1 : Op (T.carrier n))).ker

theorem mem_symmetricSubspace {n : ℕ} {v : (T.carrier n).E} :
    v ∈ symmetricSubspace T n ↔ ∀ σ : Equiv.Perm (Fin n), legPermutation T n σ v = v := by
  rw [symmetricSubspace, Submodule.mem_iInf]
  change (∀ σ : Equiv.Perm (Fin n), legPermutation T n σ v - v = 0) ↔ _
  simp only [sub_eq_zero]

private theorem symmetricSubspace_closed (n : ℕ) :
    IsClosed (symmetricSubspace T n : Set (T.carrier n).E) := by
  rw [symmetricSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun σ => ((legPermutation T n σ).toLinearIsometry.toContinuousLinearMap -
    (1 : Op (T.carrier n))).isClosed_ker

/-- The symmetric Hilbert space at a fixed hard count. -/
def symmetricHilbert (n : ℕ) : Hilbert where
  E := symmetricSubspace T n
  complete := (symmetricSubspace_closed T n).completeSpace_coe
  separable := Topology.IsEmbedding.subtypeVal.separableSpace

def symmetricInclusion (n : ℕ) : Iso (symmetricHilbert T n) (T.carrier n) :=
  (symmetricSubspace T n).subtypeₗᵢ

theorem tensorPower_preserves_symmetric (A : Op H) {n : ℕ} {v : (T.carrier n).E}
    (hv : v ∈ symmetricSubspace T n) : tensorPower T A n v ∈ symmetricSubspace T n := by
  apply (mem_symmetricSubspace T).mpr
  intro σ
  have h := DFunLike.congr_fun (tensorPower_commutes_legPermutation T A n σ).eq v
  change tensorPower T A n (legPermutation T n σ v) =
    legPermutation T n σ (tensorPower T A n v) at h
  rw [← h, (mem_symmetricSubspace T).mp hv σ]

private theorem sandwich_star (V : G.E →L[ℂ] K.E) (A : Op K) :
    star (sandwich V A) = sandwich V (star A) := by
  change (V.adjoint.comp (A.comp V)).adjoint = V.adjoint.comp (A.adjoint.comp V)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Compress an ordered operator to the fixed space of all leg permutations. -/
def onSymmetric (n : ℕ) (A : Op (T.carrier n)) : Op (symmetricHilbert T n) :=
  sandwich (symmetricInclusion T n).toContinuousLinearMap A

theorem onSymmetric_intertwines (n : ℕ) (A : Op (T.carrier n))
    (hA : ∀ v ∈ symmetricSubspace T n, A v ∈ symmetricSubspace T n)
    (v : (symmetricHilbert T n).E) :
    symmetricInclusion T n (onSymmetric T n A v) = A (symmetricInclusion T n v) := by
  let j := symmetricInclusion T n
  let y : (symmetricHilbert T n).E := ⟨A (j v), hA _ v.property⟩
  change j (j.toContinuousLinearMap.adjoint (j y)) = j y
  rw [adjointIso]

theorem onSymmetric_tensorPower_project (n : ℕ) {P : Op H} (hP : IsStarProjection P) :
    IsStarProjection (onSymmetric T n (tensorPower T P n)) := by
  let A := tensorPower T P n
  have hA := tensorPower_project T hP n
  constructor
  · change onSymmetric T n A * onSymmetric T n A = onSymmetric T n A
    apply ContinuousLinearMap.ext
    intro v
    change onSymmetric T n A (onSymmetric T n A v) = _
    change (symmetricInclusion T n).toContinuousLinearMap.adjoint
      (A (symmetricInclusion T n (onSymmetric T n A v))) = _
    rw [onSymmetric_intertwines T n A (fun _ hv => tensorPower_preserves_symmetric T P hv)]
    change (symmetricInclusion T n).toContinuousLinearMap.adjoint
      ((A * A) (symmetricInclusion T n v)) = _
    rw [hA.isIdempotentElem.eq]
    rfl
  · change star (sandwich (symmetricInclusion T n).toContinuousLinearMap A) =
      sandwich (symmetricInclusion T n).toContinuousLinearMap A
    rw [sandwich_star, hA.isSelfAdjoint.star_eq]


private theorem includeOp_star (V : Iso K G) (A : Op K) :
    star (includeOp V A) = includeOp V (star A) := by
  change ((V.toContinuousLinearMap.comp A).comp V.toContinuousLinearMap.adjoint).adjoint =
    (V.toContinuousLinearMap.comp A.adjoint).comp V.toContinuousLinearMap.adjoint
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

private theorem includeOp_mul (V : Iso K G) (A D : Op K) :
    includeOp V A * includeOp V D = includeOp V (A * D) := by
  ext x
  change V (A (V.toContinuousLinearMap.adjoint (V (D (V.toContinuousLinearMap.adjoint x))))) =
    V (A (D (V.toContinuousLinearMap.adjoint x)))
  rw [adjointIso]

private theorem includeOp_project (V : Iso K G) {P : Op K} (hP : IsStarProjection P) :
    IsStarProjection (includeOp V P) := by
  constructor
  · change includeOp V P * includeOp V P = includeOp V P
    rw [includeOp_mul, hP.isIdempotentElem.eq]
  · change star (includeOp V P) = includeOp V P
    rw [includeOp_star, hP.isSelfAdjoint.star_eq]

private theorem includeOp_orthogonal {U : Hilbert} (V : Iso K G) (W : Iso U G)
    (hVW : ∀ v w, ⟪V v, W w⟫_ℂ = 0) (A : Op K) (D : Op U) :
    includeOp V A * includeOp W D = 0 := by
  have h (w : U.E) : V.toContinuousLinearMap.adjoint (W w) = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hVW v w
  ext x
  change V (A (V.toContinuousLinearMap.adjoint (W (D (W.toContinuousLinearMap.adjoint x))))) = 0
  rw [h, map_zero, map_zero]

/-- Isometric physical coordinates for the two symmetric hard counts on the
hard factor. Orthogonality is the occupation direct-sum law. -/
structure CountEmbeddings (T : TensorModel H) (G : Hilbert) where
  eight : Iso (symmetricHilbert T 8) G
  nine : Iso (symmetricHilbert T 9) G
  orthogonal : ∀ u v, ⟪eight u, nine v⟫_ℂ = 0

namespace CountEmbeddings

variable {T} (F : CountEmbeddings T G)

/-- Embeddings known to be supported in their indicated physical Fock
occupations are automatically orthogonal. -/
def ofFockSectors (S : QG.Boson.Sectors G)
    (e : Iso (symmetricHilbert T 8) G) (f : Iso (symmetricHilbert T 9) G)
    (he : ∀ u n, n ≠ 8 → S.wave n (e u) =ᵐ[volume] 0)
    (hf : ∀ v n, n ≠ 9 → S.wave n (f v) =ᵐ[volume] 0) : CountEmbeddings T G where
  eight := e
  nine := f
  orthogonal u v := by
    rw [← (S.inner (e u) (f v)).tsum_eq]
    calc
      _ = ∑' _ : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        by_cases hn : n = 8
        · subst n
          rw [QG.Boson.sectorInner_congr Filter.EventuallyEq.rfl (hf v 8 (by decide))]
          simp [sectorInner]
        · rw [QG.Boson.sectorInner_congr (he u n hn) Filter.EventuallyEq.rfl]
          simp [sectorInner]
      _ = 0 := tsum_zero

def readEight : G.E →L[ℂ] (T.carrier 8).E :=
  (symmetricInclusion T 8).toContinuousLinearMap.comp F.eight.toContinuousLinearMap.adjoint

def readNine : G.E →L[ℂ] (T.carrier 9).E :=
  (symmetricInclusion T 9).toContinuousLinearMap.comp F.nine.toContinuousLinearMap.adjoint

def band : Op G := sandwich F.readEight 1 + sandwich F.readNine 1

def retained (P : Op H) : Op G :=
  sandwich F.readEight (tensorPower T P 8) + sandwich F.readNine (tensorPower T P 9)

private theorem sandwich_read {S L : Hilbert} (J : Iso S G) (ι : Iso S L) (D : Op L) :
    sandwich (ι.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint) D =
      includeOp J (sandwich ι.toContinuousLinearMap D) := by
  change (ι.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint).adjoint.comp
      (D.comp (ι.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint)) =
    (J.toContinuousLinearMap.comp (ι.toContinuousLinearMap.adjoint.comp
      (D.comp ι.toContinuousLinearMap))).comp J.toContinuousLinearMap.adjoint
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

private theorem sandwich_iso_one {S L : Hilbert} (ι : Iso S L) :
    sandwich ι.toContinuousLinearMap (1 : Op L) = 1 := by
  ext x
  exact adjointIso ι x

theorem band_eq : F.band = includeOp F.eight 1 + includeOp F.nine 1 := by
  simp only [band, readEight, readNine, sandwich_read, sandwich_iso_one]

theorem retained_eq (P : Op H) :
    F.retained P = includeOp F.eight (onSymmetric T 8 (tensorPower T P 8)) +
      includeOp F.nine (onSymmetric T 9 (tensorPower T P 9)) := by
  rw [retained, readEight, readNine, sandwich_read, sandwich_read]
  rfl

private theorem reverse_orthogonal (u : (symmetricHilbert T 9).E) (v : (symmetricHilbert T 8).E) :
    ⟪F.nine u, F.eight v⟫_ℂ = 0 := by
  rw [← inner_conj_symm, F.orthogonal, map_zero]

private theorem add_project {A B : Op G} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : A * B = 0) (hBA : B * A = 0) : IsStarProjection (A + B) := by
  constructor
  · change (A + B) * (A + B) = A + B
    simp only [mul_add, add_mul, hAB, hBA, hA.isIdempotentElem.eq, hB.isIdempotentElem.eq,
      zero_add, add_zero]
  · change star (A + B) = A + B
    simp only [star_add, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq]

theorem band_project : IsStarProjection F.band := by
  rw [F.band_eq]
  exact add_project (includeOp_project F.eight (IsStarProjection.one _))
    (includeOp_project F.nine (IsStarProjection.one _))
    (includeOp_orthogonal F.eight F.nine F.orthogonal 1 1)
    (includeOp_orthogonal F.nine F.eight F.reverse_orthogonal 1 1)

theorem retained_project {P : Op H} (hP : IsStarProjection P) :
    IsStarProjection (F.retained P) := by
  rw [F.retained_eq]
  exact add_project (includeOp_project F.eight (onSymmetric_tensorPower_project T 8 hP))
    (includeOp_project F.nine (onSymmetric_tensorPower_project T 9 hP))
    (includeOp_orthogonal F.eight F.nine F.orthogonal _ _)
    (includeOp_orthogonal F.nine F.eight F.reverse_orthogonal _ _)

theorem band_mul_retained (P : Op H) : F.band * F.retained P = F.retained P := by
  rw [F.band_eq, F.retained_eq]
  simp only [mul_add, add_mul, includeOp_orthogonal F.eight F.nine F.orthogonal,
    includeOp_orthogonal F.nine F.eight F.reverse_orthogonal, includeOp_mul, one_mul,
    zero_add, add_zero]

/-- The sector premise of the Fourier two-count theorem. -/
theorem retained_sector (P : Op H) (hP : IsStarProjection P) :
    let P_H := sandwich F.readEight (tensorPower T P 8) +
      sandwich F.readNine (tensorPower T P 9)
    IsStarProjection P_H ∧ F.band * P_H = P_H :=
  ⟨F.retained_project hP, F.band_mul_retained P⟩

end CountEmbeddings



section TensorBand

variable {T} (T₀ : TensorModel K) (V : Iso K H)

/-- The isometry of the vacuum lines determined by the two tensor models. -/
private def vacuumBand : Iso (T₀.carrier 0) (T.carrier 0) :=
  (T₀.vacuum.symm.trans T.vacuum).toLinearIsometry

private theorem tensorBandEmbedding_exists (n : ℕ) :
    ∃ W : Iso (T₀.carrier n) (T.carrier n),
      ∀ p : (Fin n → K.E) × (T₀.carrier 0).E,
        W (orderedProduct T₀ n p.1 p.2) =
          orderedProduct T n (V ∘ p.1) (vacuumBand (T := T) T₀ p.2) := by
  let f (p : (Fin n → K.E) × (T₀.carrier 0).E) := orderedProduct T₀ n p.1 p.2
  let g (p : (Fin n → K.E) × (T₀.carrier 0).E) :=
    orderedProduct T n (V ∘ p.1) (vacuumBand (T := T) T₀ p.2)
  have hG : Matrix.gram ℂ g = Matrix.gram ℂ f := by
    ext p q
    simp only [Matrix.gram_apply, f, g, orderedProduct_inner, Function.comp_apply,
      V.inner_map_map, (vacuumBand (T := T) T₀).inner_map_map]
  let h := orderedProduct_total T₀ n
  let hNorm := QG.Registration.combination_norm hG
  let Z := (Finsupp.linearCombination ℂ g).extendOfIsometry h hNorm
  refine ⟨Z, fun p => ?_⟩
  have he := (Finsupp.linearCombination ℂ g).extendOfIsometry_eq h hNorm (Finsupp.single p 1)
  simpa only [Finsupp.linearCombination_single, one_smul] using he

/-- The canonical ordered embedding obtained by applying the one-particle
isometry independently in every slot. -/
def tensorBandEmbedding (n : ℕ) : Iso (T₀.carrier n) (T.carrier n) :=
  (tensorBandEmbedding_exists (T := T) T₀ V n).choose

theorem tensorBandEmbedding_orderedProduct (n : ℕ) (f : Fin n → K.E) (z : (T₀.carrier 0).E) :
    tensorBandEmbedding (T := T) T₀ V n (orderedProduct T₀ n f z) =
      orderedProduct T n (V ∘ f) (vacuumBand (T := T) T₀ z) :=
  (tensorBandEmbedding_exists (T := T) T₀ V n).choose_spec (f,z)

theorem tensorBandEmbedding_pair (n : ℕ) (x : K.E) (y : (T₀.carrier n).E) :
    tensorBandEmbedding (T := T) T₀ V (n+1) ((T₀.split n).pair x y) =
      (T.split n).pair (V x) (tensorBandEmbedding (T := T) T₀ V n y) := by
  let W := tensorBandEmbedding (T := T) T₀ V
  let L := (W (n+1)).toContinuousLinearMap.comp (pairWith (swapLegs (T₀.split n)) x)
  let R := (pairWith (swapLegs (T.split n)) (V x)).comp (W n).toContinuousLinearMap
  have h : L = R := by
    apply onTotal (orderedProduct_total T₀ n)
    rintro ⟨f, z⟩
    change W (n+1) ((T₀.split n).pair x (orderedProduct T₀ n f z)) =
      (T.split n).pair (V x) (W n (orderedProduct T₀ n f z))
    have hf : Fin.cons x f ∘ Fin.succ = f := by
      funext i
      simp
    have hVf : (V ∘ Fin.cons x f) ∘ Fin.succ = V ∘ f := by
      rw [Function.comp_assoc, hf]
    have h₀ : orderedProduct T₀ (n+1) (Fin.cons x f) z =
        (T₀.split n).pair x (orderedProduct T₀ n f z) := by
      rw [orderedProduct, Fin.cons_zero, hf]
    rw [← h₀, show W = tensorBandEmbedding (T := T) T₀ V from rfl,
      tensorBandEmbedding_orderedProduct, orderedProduct, hVf, tensorBandEmbedding_orderedProduct]
    simp only [Function.comp_apply, Fin.cons_zero]
  exact DFunLike.congr_fun h y

end TensorBand

section OrderedInclusion

variable {T} (T₀ : TensorModel K) (V : Iso K H)
  (W : ∀ n, Iso (T₀.carrier n) (T.carrier n))
  (hPair : ∀ n x y, W (n + 1) ((T₀.split n).pair x y) = (T.split n).pair (V x) (W n y))

include hPair in
private theorem orderedInclusion_orderedProduct (n : ℕ) (f : Fin n → K.E)
    (z : (T₀.carrier 0).E) :
    W n (orderedProduct T₀ n f z) = orderedProduct T n (V ∘ f) (W 0 z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedProduct, hPair, ih, orderedProduct]
    rfl

include hPair in
/-- The legwise band embedding transports all permutation actions. -/
theorem orderedInclusion_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : (T₀.carrier n).E) :
    legPermutation T n σ (W n v) = W n (legPermutation T₀ n σ v) := by
  let A := (legPermutation T n σ).toLinearIsometry.toContinuousLinearMap.comp
    (W n).toContinuousLinearMap
  let B := (W n).toContinuousLinearMap.comp
    (legPermutation T₀ n σ).toLinearIsometry.toContinuousLinearMap
  have h : A = B := by
    apply onTotal (orderedProduct_total T₀ n)
    rintro ⟨f,z⟩
    change legPermutation T n σ (W n (orderedProduct T₀ n f z)) =
      W n (legPermutation T₀ n σ (orderedProduct T₀ n f z))
    simp only [orderedInclusion_orderedProduct T₀ V W hPair, legPermutation_orderedProduct,
      Function.comp_assoc]
  exact DFunLike.congr_fun h v

include hPair in
/-- The ordered band map restricts to the actual fixed spaces in both
tensor models. -/
def symmetricBandEmbedding (n : ℕ) : Iso (symmetricHilbert T₀ n) (symmetricHilbert T n) where
  toLinearMap := ((W n).toLinearMap.comp (symmetricInclusion T₀ n).toLinearMap).codRestrict
    (symmetricSubspace T n) fun v => by
      change W n (symmetricInclusion T₀ n v) ∈ symmetricSubspace T n
      apply (mem_symmetricSubspace T).mpr
      intro σ
      rw [orderedInclusion_perm T₀ V W hPair]
      exact congrArg (W n) ((mem_symmetricSubspace T₀).mp v.property σ)
  norm_map' v := (W n).norm_map (symmetricInclusion T₀ n v)

theorem symmetricBandEmbedding_inclusion (n : ℕ) (v : (symmetricHilbert T₀ n).E) :
    symmetricInclusion T n (symmetricBandEmbedding T₀ V W hPair n v) =
      W n (symmetricInclusion T₀ n v) := rfl

/-- The two band embeddings obtained by restricting orthogonal ambient
physical count embeddings to the sharp hard band. -/
def CountEmbeddings.restrictBand (F : CountEmbeddings T G) : CountEmbeddings T₀ G where
  eight := F.eight.comp (symmetricBandEmbedding T₀ V W hPair 8)
  nine := F.nine.comp (symmetricBandEmbedding T₀ V W hPair 9)
  orthogonal u v := F.orthogonal (symmetricBandEmbedding T₀ V W hPair 8 u)
    (symmetricBandEmbedding T₀ V W hPair 9 v)

end OrderedInclusion

private theorem compress_twoOrthogonal {U : Hilbert} (e : Iso K G) (f : Iso U G) (D : Op G)
    (hef : ∀ z, e.toContinuousLinearMap.adjoint (D (f z)) = 0)
    (hfe : ∀ z, f.toContinuousLinearMap.adjoint (D (e z)) = 0) :
    (includeOp e 1 + includeOp f 1) * D * (includeOp e 1 + includeOp f 1) =
      includeOp e (sandwich e.toContinuousLinearMap D) +
        includeOp f (sandwich f.toContinuousLinearMap D) := by
  ext x
  simp only [mul_apply_eq_comp, add_apply, includeOp, sandwich,
    ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, map_add,
    LinearIsometry.coe_toContinuousLinearMap, hef, hfe, map_zero, zero_add, add_zero]

private theorem sandwich_intertwined {U S L : Hilbert} (J : Iso S G) (i : Iso S L)
    (j : Iso U S) (D : Op G) (A : Op L)
    (h : ∀ v, D (J v) = J (sandwich i.toContinuousLinearMap A v)) :
    sandwich (J.comp j).toContinuousLinearMap D = sandwich (i.comp j).toContinuousLinearMap A := by
  ext1 v
  apply ext_inner_left ℂ
  intro u
  rw [sandwichEntry, sandwichEntry]
  change ⟪J (j u), D (J (j v))⟫_ℂ = ⟪i (j u), A (i (j v))⟫_ℂ
  rw [h, J.inner_map_map, sandwichEntry]
  rfl

section PhysicalEffect

variable {T} (T₀ : TensorModel K) (V : Iso K H)
  (W : ∀ n, Iso (T₀.carrier n) (T.carrier n))
  (hPair : ∀ n x y, W (n + 1) ((T₀.split n).pair x y) = (T.split n).pair (V x) (W n y))
  (F : CountEmbeddings T G)

/-- The exact two-count compression of a physical effect from its action
on each ambient symmetric count. The effect may leave the sharp band. -/
theorem CountEmbeddings.compress_restrictBand (D : Op G)
    (D₈ : Op (T.carrier 8)) (D₉ : Op (T.carrier 9))
    (hD₈ : ∀ u, D (F.eight u) = F.eight (onSymmetric T 8 D₈ u))
    (hD₉ : ∀ u, D (F.nine u) = F.nine (onSymmetric T 9 D₉ u)) :
    let F₀ := F.restrictBand T₀ V W hPair
    F₀.band * D * F₀.band =
      sandwich ((W 8).toContinuousLinearMap.comp F₀.readEight) D₈ +
        sandwich ((W 9).toContinuousLinearMap.comp F₀.readNine) D₉ := by
  let F₀ := F.restrictBand T₀ V W hPair
  let j₈ := symmetricBandEmbedding T₀ V W hPair 8
  let j₉ := symmetricBandEmbedding T₀ V W hPair 9
  have h89 (z : (symmetricHilbert T₀ 9).E) :
      F₀.eight.toContinuousLinearMap.adjoint (D (F₀.nine z)) = 0 := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪F.eight (j₈ w), D (F.nine (j₉ z))⟫_ℂ = 0
    rw [hD₉]
    exact F.orthogonal _ _
  have h98 (z : (symmetricHilbert T₀ 8).E) :
      F₀.nine.toContinuousLinearMap.adjoint (D (F₀.eight z)) = 0 := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪F.nine (j₉ w), D (F.eight (j₈ z))⟫_ℂ = 0
    rw [hD₈]
    exact F.reverse_orthogonal _ _
  change F₀.band * D * F₀.band = _
  rw [F₀.band_eq, compress_twoOrthogonal F₀.eight F₀.nine D h89 h98]
  have h₈ := sandwich_intertwined F.eight (symmetricInclusion T 8) j₈ D D₈ hD₈
  have h₉ := sandwich_intertwined F.nine (symmetricInclusion T 9) j₉ D D₉ hD₉
  change includeOp F₀.eight (sandwich (F.eight.comp j₈).toContinuousLinearMap D) +
    includeOp F₀.nine (sandwich (F.nine.comp j₉).toContinuousLinearMap D) = _
  rw [h₈, h₉, ← CountEmbeddings.sandwich_read, ← CountEmbeddings.sandwich_read]
  rfl

/-- The compressed squared exterior effect in both symmetric band counts,
with the physical fixed-count action stated on the ambient embeddings. -/
theorem CountEmbeddings.compress_exterior_square (B : Op H) (l : ℝ) (E : Op G)
    (hD₈ : ∀ u, (E * star E) (F.eight u) =
      F.eight (onSymmetric T 8 (NormedSpace.exp ((-2 * l) • tensorGenerator T B 8)) u))
    (hD₉ : ∀ u, (E * star E) (F.nine u) =
      F.nine (onSymmetric T 9 (NormedSpace.exp ((-2 * l) • tensorGenerator T B 9)) u)) :
    let F₀ := F.restrictBand T₀ V W hPair
    let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • B))
    F₀.band * (E * star E) * F₀.band =
      sandwich F₀.readEight (tensorPower T₀ A 8) +
        sandwich F₀.readNine (tensorPower T₀ A 9) := by
  let F₀ := F.restrictBand T₀ V W hPair
  apply eight_nine_exponential_compression T T₀ V W hPair B l F₀.band E F₀.readEight F₀.readNine
  exact F.compress_restrictBand T₀ V W hPair _ _ _ hD₈ hD₉

end PhysicalEffect

end QG.Scalar.Binding.PressureSymmetricCounts
