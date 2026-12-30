import QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
import QG.Boson.Products
import QG.Boson.LegActions
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The scalar fixed-count coordinates and the exterior exponential in Volume V. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Geometry
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Binding.PressureFourierThreshold

namespace QG.Scalar.Binding.PressureFockCounts

variable {H G K : Hilbert} (T : TensorModel H)

open private orderedProduct_total sandwich_star includeOp_star
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

local instance : NormedAlgebra ℚ (Op G) := NormedAlgebra.restrictScalars ℚ ℂ (Op G)

/-- The bounded sum of the one-leg operators preserves every symmetric
count. Differentiate the already checked symmetric tensor exponential. -/
theorem tensorGenerator_commutes_legPermutation (B : Op H) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    Commute (tensorGenerator T B n)
      (legPermutation T n σ).toLinearIsometry.toContinuousLinearMap := by
  let D := tensorGenerator T B n
  let U := (legPermutation T n σ).toLinearIsometry.toContinuousLinearMap
  have hComm (r : ℝ) : Commute (exp (r • D)) U := by
    change Commute (exp (r • tensorGenerator T B n)) U
    rw [← tensorGenerator_real_smul, ← tensorPower_exp_eq]
    exact tensorPower_commutes_legPermutation T _ n σ
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0
  have hL : HasDerivAt (fun t : ℝ => exp (t • D) * U) (D * U) 0 := by
    simpa using h.mul_const U
  have hR : HasDerivAt (fun t : ℝ => U * exp (t • D)) (U * D) 0 := by
    simpa using h.const_mul U
  have he : (fun t : ℝ => exp (t • D) * U) = fun t : ℝ => U * exp (t • D) :=
    funext fun t => (hComm t).eq
  exact hL.unique (he.symm ▸ hR)

theorem tensorGenerator_preserves_symmetric (B : Op H) {n : ℕ} {u : (T.carrier n).E}
    (hu : u ∈ symmetricSubspace T n) : tensorGenerator T B n u ∈ symmetricSubspace T n := by
  apply (mem_symmetricSubspace T).mpr
  intro σ
  have h := DFunLike.congr_fun (tensorGenerator_commutes_legPermutation T B n σ).eq u
  change tensorGenerator T B n (legPermutation T n σ u) =
    legPermutation T n σ (tensorGenerator T B n u) at h
  rw [← h, (mem_symmetricSubspace T).mp hu σ]

private theorem exp_intertwine (j : H.E →L[ℂ] K.E) {A : Op H} {D : Op K}
    (h : ∀ v, D (j v) = j (A v)) : (exp D).comp j = j.comp (exp A) := by
  have hpow (n : ℕ) (v : H.E) : (D ^ n) (j v) = j ((A ^ n) v) := by
    induction n with
    | zero => rfl
    | succ n i =>
      simpa only [pow_succ', mul_apply_eq_comp, i] using h ((A ^ n) v)
  have hL := (exp_series_hasSum_exp' (𝕂 := ℂ) D).mapL (j.precomp K.E)
  have hR := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL (j.postcomp H.E)
  apply hL.unique
  refine hR.congr ?_
  intro n
  apply Finset.sum_congr rfl
  intro m _
  ext v
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.comp_apply, smul_apply, hpow, map_smul]

/-- Restricting the leg sum and then exponentiating on the symmetric count
gives the restriction of the ordered exponential. -/
theorem onSymmetric_exp_tensorGenerator (B : Op H) (n : ℕ) :
    onSymmetric T n (exp (tensorGenerator T B n)) =
      exp (onSymmetric T n (tensorGenerator T B n)) := by
  let j := symmetricInclusion T n
  let D := tensorGenerator T B n
  have h := exp_intertwine j.toContinuousLinearMap
    (fun v => (onSymmetric_intertwines T n D
      (fun _ hv => tensorGenerator_preserves_symmetric T B hv) v).symm)
  ext v
  change j.toContinuousLinearMap.adjoint (exp D (j v)) = _
  have hv : exp D (j v) = j (exp (onSymmetric T n D) v) := DFunLike.congr_fun h v
  rw [hv, adjointIso]

private theorem onSymmetric_smul (n : ℕ) (A : Op (T.carrier n)) (r : ℝ) :
    onSymmetric T n (r • A) = r • onSymmetric T n A :=
  ContinuousLinearMap.map_smul_of_tower _ _ _

/-- One self-adjoint exterior generator law on a physical count determines
the squared exterior effect on that count. -/
theorem exterior_square_of_generator {n : ℕ}
    (j : Iso (symmetricHilbert T n) G) (B : Op H) (D : Op G) (hD : IsSelfAdjoint D)
    (hGen : ∀ v, D (j v) = j (onSymmetric T n (tensorGenerator T B n) v)) (l : ℝ) :
    let E := exp ((-l) • D)
    ∀ v, (E * star E) (j v) =
      j (onSymmetric T n (exp ((-2 * l) • tensorGenerator T B n)) v) := by
  dsimp only
  let E := exp ((-l) • D)
  have hsa := (IsSelfAdjoint.all (-l)).smul hD
  have hEE : E * star E = exp ((-2 * l) • D) := by
    have hstar : star E = E := hsa.exp.star_eq
    rw [hstar, ← exp_add_of_commute (Commute.refl ((-l) • D)), ← add_smul]
    congr 2
    ring
  let C := tensorGenerator T B n
  have hScaled (v : (symmetricHilbert T n).E) :
      ((-2 * l) • D) (j v) = j (((-2 * l) • onSymmetric T n C) v) := by
    simp only [smul_apply, hGen, C]
    exact (j.toContinuousLinearMap.map_smul_of_tower _ _).symm
  have hv := exp_intertwine j.toContinuousLinearMap hScaled
  intro v
  change (E * star E) (j v) = _
  rw [hEE]
  change ((exp ((-2 * l) • D)).comp j.toContinuousLinearMap) v = _
  rw [hv, ← onSymmetric_smul, ← tensorGenerator_real_smul, ← onSymmetric_exp_tensorGenerator,
    tensorGenerator_real_smul]
  rfl

section ScalarChart

variable {R : ℝ} (hR : 0 < R) (M : TensorModel ambientSpace)

abbrev ShellLp (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private def scalarAmplitude (f : FourierLp) : Amp :=
  fun k i => if i = sc then f k else 0

private theorem scalarAmplitude_valid (f : FourierLp) : Amplitude (scalarAmplitude f) := by
  refine ⟨fun i => ?_, Eventually.of_forall fun k => ?_⟩
  · by_cases hi : i = sc
    · simpa [scalarAmplitude, hi] using Lp.memLp f
    · simp [scalarAmplitude, hi]
  · simp [Screen, scalarAmplitude, tt, sc]

private theorem scalarAmplitude_pair (f g : FourierLp) :
    pairAmp (scalarAmplitude f) (scalarAmplitude g) = ⟪f, g⟫_ℂ := by
  rw [pairAmp, L2.inner_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [Finset.sum_eq_single sc]
  · simp [scalarAmplitude, RCLike.inner_apply, mul_comm]
  · intro i _ hi
    simp [scalarAmplitude, hi]
  · simp

def scalarSpins (n : ℕ) : Spins n := fun _ => sc

def scalarSector {n : ℕ} (a : Shell n → ℂ) : Sector n :=
  fun k i => if i = scalarSpins n then a k else 0

private theorem scalarSector_inner {n : ℕ} (a b : Shell n → ℂ) :
    sectorInner (scalarSector a) (scalarSector b) = ∫ k, conj (a k) * b k := by
  unfold sectorInner
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [Finset.sum_eq_single (scalarSpins n)]
  · simp [scalarSector]
  · intro i _ hi
    simp [scalarSector, hi]
  · simp

def vacuumCoordinate (z : (M.carrier 0).E) : ℂ := M.vacuum.symm z ()

private theorem vacuumCoordinate_inner (z w : (M.carrier 0).E) :
    conj (vacuumCoordinate M z) * vacuumCoordinate M w = ⟪z, w⟫_ℂ := by
  rw [← M.vacuum.symm.inner_map_map z w, PiLp.inner_apply]
  simp [vacuumCoordinate, RCLike.inner_apply, mul_comm]

private def physicalLeg (R : ℝ) (f : FourierLp) : Amp :=
  dilate R (scalarAmplitude f)

private def orderedWave (R : ℝ) (n : ℕ) (f : Fin n → FourierLp)
    (z : (M.carrier 0).E) (k : Shell n) : ℂ :=
  vacuumCoordinate M z * QG.Boson.productSector (physicalLeg R ∘ f) k (scalarSpins n)

include hR in
private theorem orderedWave_memLp (n : ℕ) (f : Fin n → FourierLp) (z : (M.carrier 0).E) :
    MemLp (orderedWave M R n f z) 2 volume :=
  (QG.Boson.product_mem (fun j => QG.Boson.dilate_valid hR (scalarAmplitude_valid (f j)))
    (scalarSpins n)).const_smul (vacuumCoordinate M z)

private theorem physicalLeg_product_scalar (n : ℕ) (f : Fin n → FourierLp) :
    QG.Boson.productSector (physicalLeg R ∘ f) =
      scalarSector (fun k => QG.Boson.productSector (physicalLeg R ∘ f) k (scalarSpins n)) := by
  funext k i
  by_cases hi : i = scalarSpins n
  · simp [scalarSector, hi]
  · have hex : ∃ j : Fin n, i j ≠ sc := by
      by_contra! h
      exact hi (funext h)
    obtain ⟨j, hj⟩ := hex
    simp only [scalarSector, hi, ite_false, QG.Boson.productSector]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [physicalLeg, dilate, scalarAmplitude, hj])

private def orderedWaveLp (n : ℕ) (f : Fin n → FourierLp) (z : (M.carrier 0).E) : ShellLp n :=
  (orderedWave_memLp hR M n f z).toLp (orderedWave M R n f z)

private theorem orderedWaveLp_inner (n : ℕ) (f g : Fin n → FourierLp)
    (z w : (M.carrier 0).E) :
    ⟪orderedWaveLp hR M n f z, orderedWaveLp hR M n g w⟫_ℂ =
      ⟪orderedProduct M n f z, orderedProduct M n g w⟫_ℂ := by
  have hIntegral :
      (∫ k, conj (QG.Boson.productSector (physicalLeg R ∘ f) k (scalarSpins n)) *
        QG.Boson.productSector (physicalLeg R ∘ g) k (scalarSpins n)) =
        ∏ i, ⟪f i, g i⟫_ℂ := by
    rw [← scalarSector_inner, ← physicalLeg_product_scalar, ← physicalLeg_product_scalar,
      QG.Boson.product_inner]
    exact Finset.prod_congr rfl fun i _ =>
      (QG.Boson.dilate_pair hR (scalarAmplitude (f i)) (scalarAmplitude (g i))).trans
        (scalarAmplitude_pair _ _)
  rw [orderedProduct_inner M n f g z w, L2.inner_def, ← vacuumCoordinate_inner]
  calc
    _ = ∫ k, (conj (vacuumCoordinate M z) * vacuumCoordinate M w) *
        (conj (QG.Boson.productSector (physicalLeg R ∘ f) k (scalarSpins n)) *
          QG.Boson.productSector (physicalLeg R ∘ g) k (scalarSpins n)) := by
      apply integral_congr_ae
      filter_upwards [(orderedWave_memLp hR M n f z).coeFn_toLp,
        (orderedWave_memLp hR M n g w).coeFn_toLp] with k hf hg
      change ⟪orderedWaveLp hR M n f z k, orderedWaveLp hR M n g w k⟫_ℂ = _
      change orderedWaveLp hR M n f z k = _ at hf
      change orderedWaveLp hR M n g w k = _ at hg
      rw [RCLike.inner_apply, hf, hg]
      simp only [orderedWave, map_mul]
      ring
    _ = _ := by
      rw [integral_const_mul, hIntegral]
      exact mul_comm _ _

private theorem orderedChart_exists (n : ℕ) :
    ∃ U : (M.carrier n).E →ₗᵢ[ℂ] ShellLp n, ∀ (f : Fin n → FourierLp) z,
      U (orderedProduct M n f z) = orderedWaveLp hR M n f z := by
  let f (p : (Fin n → FourierLp) × (M.carrier 0).E) := orderedProduct M n p.1 p.2
  let g (p : (Fin n → FourierLp) × (M.carrier 0).E) := orderedWaveLp hR M n p.1 p.2
  have hGram : Matrix.gram ℂ g = Matrix.gram ℂ f := by
    ext p q
    exact orderedWaveLp_inner hR M n p.1 q.1 p.2 q.2
  let hTotal : Total f := orderedProduct_total M n
  let hNorm := QG.Registration.combination_norm hGram
  refine ⟨(Finsupp.linearCombination ℂ g).extendOfIsometry hTotal hNorm, fun f₀ z => ?_⟩
  have h := (Finsupp.linearCombination ℂ g).extendOfIsometry_eq hTotal hNorm
    (Finsupp.single (f₀, z) 1)
  simpa only [Finsupp.linearCombination_single, one_smul, f, g] using h

/-- Ordered scalar waves in physical momentum coordinates, with the
one-particle dilation normalization and the Fock vacuum normalization. -/
def orderedChart (n : ℕ) : (M.carrier n).E →ₗᵢ[ℂ] ShellLp n :=
  (orderedChart_exists hR M n).choose

theorem orderedChart_ae (n : ℕ) (f : Fin n → FourierLp) (z : (M.carrier 0).E) :
    ⇑(orderedChart hR M n (orderedProduct M n f z)) =ᵐ[volume]
      fun k => vacuumCoordinate M z *
        ∏ i, ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f i (R • k i) := by
  rw [orderedChart, (orderedChart_exists hR M n).choose_spec]
  exact ((orderedWave_memLp hR M n f z).coeFn_toLp).mono fun k hk => by
    change orderedWaveLp hR M n f z k = _ at hk
    rw [hk]
    simp [orderedWave, QG.Boson.productSector, physicalLeg, dilate, scalarAmplitude, scalarSpins]

def shellPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ShellLp n →ₗᵢ[ℂ] ShellLp n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun k : Shell n => k ∘ σ.symm)
    (QG.Boson.shell_perm_preserving σ.symm)

private theorem shellPermutation_ae (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : ShellLp n) :
    ⇑(shellPermutation n σ a) =ᵐ[volume] fun k => a (k ∘ σ.symm) :=
  Lp.coeFn_compMeasurePreserving a (QG.Boson.shell_perm_preserving σ.symm)

theorem orderedChart_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (u : (M.carrier n).E) :
    orderedChart hR M n (legPermutation M n σ u) = shellPermutation n σ (orderedChart hR M n u) := by
  let A := (orderedChart hR M n).toContinuousLinearMap.comp
    (legPermutation M n σ).toLinearIsometry.toContinuousLinearMap
  let B := (shellPermutation n σ).toContinuousLinearMap.comp
    (orderedChart hR M n).toContinuousLinearMap
  have he : A = B := by
    apply onTotal (orderedProduct_total M n)
    rintro ⟨f,z⟩
    change orderedChart hR M n (legPermutation M n σ (orderedProduct M n f z)) =
      shellPermutation n σ (orderedChart hR M n (orderedProduct M n f z))
    rw [legPermutation_orderedProduct]
    apply Lp.ext
    filter_upwards [orderedChart_ae hR M n (f ∘ σ) z, shellPermutation_ae n σ
      (orderedChart hR M n (orderedProduct M n f z)),
      (QG.Boson.shell_perm_preserving σ.symm).quasiMeasurePreserving.ae
        (orderedChart_ae hR M n f z)] with k hL hPerm hR'
    refine hL.trans (Eq.trans ?_ (hPerm.trans hR').symm)
    congr 1
    let f₀ : Fin n → FourierLp := f
    change (∏ i, ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f₀ (σ i) (R • k i)) =
      ∏ i, ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f₀ i (R • k (σ.symm i))
    simpa only [σ.symm_apply_apply] using
      (Equiv.prod_comp σ (fun i =>
        ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f₀ i (R • k (σ.symm i))))
  exact DFunLike.congr_fun he u

def symmetricWave (n : ℕ) (v : (symmetricHilbert M n).E) : ShellLp n :=
  orderedChart hR M n (symmetricInclusion M n v)

private theorem symmetricWave_perm (n : ℕ) (v : (symmetricHilbert M n).E)
    (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ k ∂volume, symmetricWave hR M n v (k ∘ σ) = symmetricWave hR M n v k := by
  have hFixed := (mem_symmetricSubspace M).mp v.property σ.symm
  have h := orderedChart_perm hR M n σ.symm (symmetricInclusion M n v)
  change legPermutation M n σ.symm (symmetricInclusion M n v) = symmetricInclusion M n v at hFixed
  rw [hFixed] at h
  change symmetricWave hR M n v = shellPermutation n σ.symm (symmetricWave hR M n v) at h
  filter_upwards [shellPermutation_ae n σ.symm (symmetricWave hR M n v)] with k hk
  rw [Equiv.symm_symm] at hk
  exact hk.symm.trans (congrArg (fun w : ShellLp n => w k) h.symm)

private theorem scalarSector_valid {n : ℕ} (a : ShellLp n)
    (hPerm : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, a (k ∘ σ) = a k) :
    SymmetricSector (scalarSector (⇑a)) := by
  refine ⟨fun i => ?_, fun σ => ?_, Eventually.of_forall fun k i j => ?_⟩
  · by_cases hi : i = scalarSpins n
    · simpa [scalarSector, hi] using Lp.memLp a
    · simp [scalarSector, hi]
  · filter_upwards [hPerm σ] with k hk i
    have hspin : i ∘ σ = scalarSpins n ↔ i = scalarSpins n := by
      constructor
      · intro h
        funext j
        simpa [scalarSpins] using congrFun h (σ.symm j)
      · intro h
        rw [h]
        rfl
    simp only [scalarSector, hspin, hk]
  · have hZero (r s : Axis) : scalarSector (⇑a) k (Function.update i j (tt r s)) = 0 := by
      have hne : Function.update i j (tt r s) ≠ scalarSpins n := by
        intro h
        simpa [scalarSpins, tt, sc] using congrFun h j
      simp [scalarSector, hne]
    simp [Screen, hZero]

private theorem singleSector_exists (S : QG.Boson.Sectors G) {n : ℕ} {f : Sector n}
    (hf : SymmetricSector f) :
    ∃ v, S.wave n v =ᵐ[volume] f ∧ ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0 := by
  let F (m : ℕ) : Sector m := if h : n = m then h ▸ f else 0
  have hv (m : ℕ) : SymmetricSector (F m) := by
    by_cases hm : n = m
    · subst m
      simpa [F] using hf
    · simpa [F, hm] using (show SymmetricSector (0 : Sector m) from
        ⟨fun _ => MemLp.zero', fun _ => Eventually.of_forall fun _ _ => rfl,
          Eventually.of_forall fun k _ j => QG.Boson.screen_zero (k j)⟩)
  have hs : Summable (fun m => (sectorInner (F m) (F m)).re) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have h : n ≠ m := by simpa [ne_comm] using hm
    simp [F, h, sectorInner]
  obtain ⟨v, he⟩ := S.full F hv hs
  exact ⟨v, by simpa [F] using he n, fun m hm => by simpa [F, hm.symm] using he m⟩

private theorem scalarEmbedding_exists (S : QG.Boson.Sectors G) (n : ℕ)
    (v : (symmetricHilbert M n).E) :
    ∃ w, S.wave n w =ᵐ[volume] scalarSector (⇑(symmetricWave hR M n v)) ∧
      ∀ m, m ≠ n → S.wave m w =ᵐ[volume] 0 :=
  singleSector_exists S (scalarSector_valid _ (symmetricWave_perm hR M n v))

private def scalarEmbeddingVector (S : QG.Boson.Sectors G) (n : ℕ)
    (v : (symmetricHilbert M n).E) : G.E :=
  (scalarEmbedding_exists hR M S n v).choose

private theorem scalarEmbeddingVector_inner (S : QG.Boson.Sectors G) (n : ℕ)
    (u v : (symmetricHilbert M n).E) :
    ⟪scalarEmbeddingVector hR M S n u, scalarEmbeddingVector hR M S n v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← (S.inner _ _).tsum_eq]
  have hOff (m : ℕ) (hm : m ≠ n) : sectorInner
      (S.wave m (scalarEmbeddingVector hR M S n u))
      (S.wave m (scalarEmbeddingVector hR M S n v)) = 0 := by
    have he : S.wave m (scalarEmbeddingVector hR M S n u) =ᵐ[volume] 0 :=
      (scalarEmbedding_exists hR M S n u).choose_spec.2 m hm
    rw [QG.Boson.sectorInner_congr he EventuallyEq.rfl]
    simp [sectorInner]
  have hu : S.wave n (scalarEmbeddingVector hR M S n u) =ᵐ[volume]
      scalarSector (⇑(symmetricWave hR M n u)) :=
    (scalarEmbedding_exists hR M S n u).choose_spec.1
  have hv : S.wave n (scalarEmbeddingVector hR M S n v) =ᵐ[volume]
      scalarSector (⇑(symmetricWave hR M n v)) :=
    (scalarEmbedding_exists hR M S n v).choose_spec.1
  rw [tsum_eq_single n hOff, QG.Boson.sectorInner_congr hu hv, scalarSector_inner]
  have hInner : ⟪symmetricWave hR M n u, symmetricWave hR M n v⟫_ℂ = ⟪u, v⟫_ℂ := by
    simp only [symmetricWave, LinearIsometry.inner_map_map]
  rw [← hInner, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    dsimp only
    rw [RCLike.inner_apply, mul_comm])

/-- Scalar symmetric waves as vectors of the actual Fock carrier, with support
only in the indicated occupation. -/
def scalarCountEmbedding (S : QG.Boson.Sectors G) (n : ℕ) : Iso (symmetricHilbert M n) G :=
  let e := scalarEmbeddingVector hR M S n
  let hInner (u v : (symmetricHilbert M n).E) : ⟪e u, e v⟫_ℂ = ⟪u, v⟫_ℂ :=
    scalarEmbeddingVector_inner hR M S n u v
  ({ toFun := e
     map_add' := fun u v => by
       apply sub_eq_zero.mp
       apply (inner_self_eq_zero (𝕜 := ℂ)).mp
       simp only [inner_sub_left, inner_sub_right, hInner, inner_add_left, inner_add_right]
       ring
     map_smul' := fun c u => by
       apply sub_eq_zero.mp
       apply (inner_self_eq_zero (𝕜 := ℂ)).mp
       simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, hInner,
         inner_smul_left, inner_smul_right]
       ring } : (symmetricHilbert M n).E →ₗ[ℂ] G.E).isometryOfInner hInner

theorem scalarCountEmbedding_wave (S : QG.Boson.Sectors G) (n : ℕ)
    (u : (symmetricHilbert M n).E) :
    S.wave n (scalarCountEmbedding hR M S n u) =ᵐ[volume]
      scalarSector (⇑(symmetricWave hR M n u)) :=
  (scalarEmbedding_exists hR M S n u).choose_spec.1

theorem scalarCountEmbedding_off (S : QG.Boson.Sectors G) (n : ℕ)
    (u : (symmetricHilbert M n).E) (m : ℕ) (hm : m ≠ n) :
    S.wave m (scalarCountEmbedding hR M S n u) =ᵐ[volume] 0 :=
  (scalarEmbedding_exists hR M S n u).choose_spec.2 m hm

/-- The two orthogonal scalar hard-count embeddings provided by the physical
Fock wave coordinates. -/
def scalarCountEmbeddings (S : QG.Boson.Sectors G) : CountEmbeddings M G :=
  CountEmbeddings.ofFockSectors S (scalarCountEmbedding hR M S 8) (scalarCountEmbedding hR M S 9)
    (scalarCountEmbedding_off hR M S 8) (scalarCountEmbedding_off hR M S 9)

def fockCountEmbeddings {hbar : ℝ} (F : Fock G hbar) : CountEmbeddings M G :=
  scalarCountEmbeddings hR M ⟨F.wave, F.valid, F.inner, F.full⟩

/-- A single generator action on the indicated scalar Fock counts supplies
both actions required by the exterior square compression. -/
theorem fockExterior_square {hbar : ℝ} (F : Fock G hbar) (B : Op ambientSpace)
    (D : Op G) (hD : IsSelfAdjoint D)
    (hGen : ∀ n, n = 8 ∨ n = 9 → ∀ v,
      D (scalarCountEmbedding hR M ⟨F.wave, F.valid, F.inner, F.full⟩ n v) =
        scalarCountEmbedding hR M ⟨F.wave, F.valid, F.inner, F.full⟩ n
          (onSymmetric M n (tensorGenerator M B n) v)) (l : ℝ) :
    let C := fockCountEmbeddings hR M F
    let E := exp ((-l) • D)
    (∀ v, (E * star E) (C.eight v) =
      C.eight (onSymmetric M 8 (exp ((-2 * l) • tensorGenerator M B 8)) v)) ∧
    (∀ v, (E * star E) (C.nine v) =
      C.nine (onSymmetric M 9 (exp ((-2 * l) • tensorGenerator M B 9)) v)) := by
  exact ⟨exterior_square_of_generator M (fockCountEmbeddings hR M F).eight
    B D hD (hGen 8 (Or.inl rfl)) l,
    exterior_square_of_generator M (fockCountEmbeddings hR M F).nine
    B D hD (hGen 9 (Or.inr rfl)) l⟩

end ScalarChart

/-- The bounded leg sum on an ordered count is self-adjoint if the one-body
operator is self-adjoint. -/
theorem tensorGenerator_selfAdjoint {B : Op H} (hB : IsSelfAdjoint B) (n : ℕ) :
    IsSelfAdjoint (tensorGenerator T B n) := by
  induction n with
  | zero => exact IsSelfAdjoint.zero _
  | succ n h =>
    have hL : IsSelfAdjoint ((T.split n).left.pull B) := by
      change ((T.split n).left.pull B).adjoint = _
      rw [← pullAdjoint, hB.adjoint_eq]
    have hR : IsSelfAdjoint ((T.split n).right.pull (tensorGenerator T B n)) := by
      change ((T.split n).right.pull (tensorGenerator T B n)).adjoint = _
      rw [← pullAdjoint, h.adjoint_eq]
    exact hL.add hR

private theorem symmetricGenerator_selfAdjoint {B : Op H} (hB : IsSelfAdjoint B) (n : ℕ) :
    IsSelfAdjoint (onSymmetric T n (tensorGenerator T B n)) := by
  change star (sandwich (symmetricInclusion T n).toContinuousLinearMap (tensorGenerator T B n)) = _
  rw [sandwich_star, (tensorGenerator_selfAdjoint T hB n).star_eq]
  rfl

/-- Bounded ideal generator on the two embedded scalar counts, with zero
generator on their orthogonal complement. -/
def twoCountGenerator (F : CountEmbeddings T G) (B : Op H) : Op G :=
  includeOp F.eight (onSymmetric T 8 (tensorGenerator T B 8)) +
    includeOp F.nine (onSymmetric T 9 (tensorGenerator T B 9))

theorem twoCountGenerator_selfAdjoint (F : CountEmbeddings T G) {B : Op H}
    (hB : IsSelfAdjoint B) : IsSelfAdjoint (twoCountGenerator T F B) := by
  show star (twoCountGenerator T F B) = _
  rw [twoCountGenerator, star_add, includeOp_star, includeOp_star,
    (symmetricGenerator_selfAdjoint T hB 8).star_eq, (symmetricGenerator_selfAdjoint T hB 9).star_eq]

private theorem adjoint_orthogonal {V W : Hilbert} (v : Iso V G) (w : Iso W G)
    (h : ∀ x y, ⟪v x, w y⟫_ℂ = 0) (y : W.E) : v.toContinuousLinearMap.adjoint (w y) = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact h x y

theorem twoCountGenerator_eight (F : CountEmbeddings T G) (B : Op H)
    (v : (symmetricHilbert T 8).E) :
    twoCountGenerator T F B (F.eight v) =
      F.eight (onSymmetric T 8 (tensorGenerator T B 8) v) := by
  have h (x : (symmetricHilbert T 9).E) (y : (symmetricHilbert T 8).E) :
      ⟪F.nine x, F.eight y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, F.orthogonal, map_zero]
  simp only [twoCountGenerator, includeOp, add_apply, ContinuousLinearMap.comp_apply,
    adjointIso, adjoint_orthogonal F.nine F.eight h v, map_zero, add_zero]
  rfl

theorem twoCountGenerator_nine (F : CountEmbeddings T G) (B : Op H)
    (v : (symmetricHilbert T 9).E) :
    twoCountGenerator T F B (F.nine v) =
      F.nine (onSymmetric T 9 (tensorGenerator T B 9) v) := by
  simp only [twoCountGenerator, includeOp, add_apply, ContinuousLinearMap.comp_apply,
    adjointIso, adjoint_orthogonal F.eight F.nine F.orthogonal v, map_zero, zero_add]
  rfl

theorem twoCountExterior_square (F : CountEmbeddings T G) {B : Op H} (hB : IsSelfAdjoint B) (l : ℝ) :
    let E := exp ((-l) • twoCountGenerator T F B)
    (∀ v, (E * star E) (F.eight v) =
      F.eight (onSymmetric T 8 (exp ((-2 * l) • tensorGenerator T B 8)) v)) ∧
    (∀ v, (E * star E) (F.nine v) =
      F.nine (onSymmetric T 9 (exp ((-2 * l) • tensorGenerator T B 9)) v)) :=
  ⟨exterior_square_of_generator T F.eight B _ (twoCountGenerator_selfAdjoint T F hB)
    (twoCountGenerator_eight T F B) l,
    exterior_square_of_generator T F.nine B _ (twoCountGenerator_selfAdjoint T F hB)
    (twoCountGenerator_nine T F B) l⟩

end QG.Scalar.Binding.PressureFockCounts
