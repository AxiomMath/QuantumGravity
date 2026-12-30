import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The strongly continuous rotation action on all Cartesian internal shell
and spin fibres, in the physical proper-rotation convention. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace Matrix Topology

namespace QG.Scalar.Binding.BindingInternalRotation

open BindingSourceBundle (InternalFibre OccupationFibre MomentumBundle)
open BindingSourceRotation (spinEntry spinWeight spinMix)
open private vacancySO3Frame from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private sum_axis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-- Interpret a proper rotation matrix by its columns in physical space. -/
def spatial (g : VacancySO3) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (vacancySO3Frame g).rotation.val

private theorem spatial_axis (g : VacancySO3) (i j : Axis) :
    spatial g (axis j) i = g.val i j := by
  rw [spatial, VacancyProperFrame.rotation_axis]
  rfl

private theorem spatial_coord (g : VacancySO3) (k : Space3) (i : Axis) :
    spatial g k i = ∑ j, g.val i j * k j := by
  have h := congrArg (fun z : Space3 => spatial g z i) (sum_axis k)
  simpa [map_sum, map_smul, spatial_axis, mul_comm] using h.symm

private theorem spatial_one : spatial 1 = LinearIsometryEquiv.refl ℝ Space3 := by
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext_linearIsometryEquiv
  intro j
  have hj : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j = axis j :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  rw [hj]
  change spatial 1 (axis j) = axis j
  ext i
  change spatial 1 (axis j) i = axis j i
  rw [spatial_axis]
  change (1 : Matrix Axis Axis ℝ) i j = axis j i
  simp [axis, Matrix.one_apply, eq_comm]

private theorem spatial_mul (g h : VacancySO3) : spatial (g * h) = (spatial h).trans (spatial g) := by
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext_linearIsometryEquiv
  intro j
  have hj : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j = axis j :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  rw [hj]
  change spatial (g * h) (axis j) = spatial g (spatial h (axis j))
  ext i
  rw [spatial_axis, spatial_coord]
  change (g.val * h.val) i j = _
  rw [Matrix.mul_apply]
  simp only [spatial_axis]

private theorem spatial_inv (g : VacancySO3) : spatial g⁻¹ = (spatial g).symm := by
  apply LinearIsometryEquiv.ext
  intro k
  have h := congrArg (fun e : Space3 ≃ₗᵢ[ℝ] Space3 => e ((spatial g).symm k))
    (spatial_mul g⁻¹ g)
  simpa only [inv_mul_cancel, spatial_one, LinearIsometryEquiv.coe_refl, id_eq,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using h.symm

theorem spatial_rotationMatrix (R : VacancyRotation) :
    spatial (vacancySpatialRotationMatrix R) = R.val := by
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext_linearIsometryEquiv
  intro j
  have hj : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j = axis j :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  rw [hj]
  change spatial (vacancySpatialRotationMatrix R) (axis j) = R.val (axis j)
  ext i
  rw [spatial_axis]
  change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
    (R.val ∘ EuclideanSpace.basisFun (Fin 3) ℝ) i j = _
  rw [Module.Basis.toMatrix_apply]
  change R.val (EuclideanSpace.basisFun (Fin 3) ℝ j) i = _
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem spinEntry_one (a b : Component) :
    spinEntry (spatial 1) a b = if a = b then 1 else 0 := by
  rcases a with ⟨i, j⟩ | u <;> rcases b with ⟨r, s⟩ | v
  · by_cases hi : i = r <;> by_cases hj : j = s <;>
      simp [spinEntry, spatial_axis, hi, hj]
  · simp [spinEntry]
  · simp [spinEntry]
  · simp [spinEntry, Subsingleton.elim u v]

private theorem group_mul_apply (g h : VacancySO3) (i j : Axis) :
    (g * h).val i j = ∑ k, g.val i k * h.val k j :=
  Matrix.mul_apply

private theorem spinEntry_mul (g h : VacancySO3) (a b : Component) :
    spinEntry (spatial (g * h)) a b =
      ∑ d, spinEntry (spatial g) a d * spinEntry (spatial h) d b := by
  rcases a with ⟨i, j⟩ | u <;> rcases b with ⟨r, s⟩ | v
  · simp only [spinEntry, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
      add_zero, spatial_axis, group_mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · simp [spinEntry, Fintype.sum_sum_type]
  · simp [spinEntry, Fintype.sum_sum_type]
  · simp [spinEntry, Fintype.sum_sum_type]

private theorem spinEntry_inv (g : VacancySO3) (a b : Component) :
    spinEntry (spatial g⁻¹) a b = conj (spinEntry (spatial g) b a) := by
  rcases a with ⟨i, j⟩ | u <;> rcases b with ⟨r, s⟩ | v
  · simp only [spinEntry, spatial_axis, map_mul, Complex.conj_ofReal]
    rfl
  · simp [spinEntry]
  · simp [spinEntry]
  · simp [spinEntry]

private theorem spinWeight_one {n : ℕ} (σ τ : Spins n) :
    spinWeight (spatial 1) σ τ = if σ = τ then 1 else 0 := by
  by_cases h : σ = τ
  · subst τ
    simp [spinWeight, spinEntry_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [spinEntry_one, ite_eq_right hi])

private theorem spinWeight_mul (g h : VacancySO3) {n : ℕ} (σ τ : Spins n) :
    spinWeight (spatial (g * h)) σ τ =
      ∑ υ, spinWeight (spatial g) σ υ * spinWeight (spatial h) υ τ := by
  simp only [spinWeight, spinEntry_mul, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem spinWeight_gram (g : VacancySO3) {n : ℕ} (σ τ : Spins n) :
    (∑ υ, conj (spinWeight (spatial g) υ σ) * spinWeight (spatial g) υ τ) =
      if σ = τ then 1 else 0 := by
  have hi (υ : Spins n) : spinWeight (spatial g⁻¹) σ υ = conj (spinWeight (spatial g) υ σ) := by
    simp only [spinWeight, spinEntry_inv, map_prod]
  simp_rw [← hi, ← spinWeight_mul, inv_mul_cancel, spinWeight_one]

private def shellPull (g : VacancySO3) (n : ℕ) :
    BindingSourceFubini.Fibre n →ₗᵢ[ℂ] BindingSourceFubini.Fibre n :=
  Lp.compMeasurePreservingₗᵢ ℂ (vacancyShellIsometry (spatial g⁻¹) n)
    (vacancyShellIsometry_measurePreserving (spatial g⁻¹) n)

private theorem shellPull_ae (g : VacancySO3) (n : ℕ) (f : BindingSourceFubini.Fibre n) :
    shellPull g n f =ᵐ[volume] fun q => f (vacancyShellIsometry (spatial g⁻¹) n q) :=
  Lp.coeFn_compMeasurePreserving f _

private theorem shellPull_one (n : ℕ) (f : BindingSourceFubini.Fibre n) :
    shellPull 1 n f = f := by
  apply Lp.ext
  filter_upwards [shellPull_ae 1 n f] with q hq
  rw [hq]
  congr 1
  funext i
  simp only [vacancyShellIsometry_apply, inv_one, spatial_one]
  rfl

private theorem shellPull_mul (g h : VacancySO3) (n : ℕ) (f : BindingSourceFubini.Fibre n) :
    shellPull (g * h) n f = shellPull g n (shellPull h n f) := by
  apply Lp.ext
  filter_upwards [shellPull_ae (g * h) n f, shellPull_ae g n (shellPull h n f),
    (vacancyShellIsometry_measurePreserving (spatial g⁻¹) n).quasiMeasurePreserving.ae
      (shellPull_ae h n f)] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  congr 1
  funext i
  simp only [vacancyShellIsometry_apply, mul_inv_rev, spatial_mul, LinearIsometryEquiv.trans_apply]

private theorem spin_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (g : VacancySO3) {n : ℕ} (u v : Spins n → V) :
    (∑ σ, ⟪∑ τ, spinWeight (spatial g) σ τ • u τ,
      ∑ τ, spinWeight (spatial g) σ τ • v τ⟫_ℂ) = ∑ τ, ⟪u τ, v τ⟫_ℂ := by
  let W := spinWeight (spatial g) (n := n)
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  calc
    _ = ∑ σ, ∑ υ, ∑ τ, (conj (W σ τ) * W σ υ) * ⟪u τ, v υ⟫_ℂ := by
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun υ _ =>
        Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ υ, ∑ τ, (∑ σ, conj (W σ τ) * W σ υ) * ⟪u τ, v υ⟫_ℂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro υ _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => (Finset.sum_mul ..).symm
    _ = ∑ τ, ∑ υ, (∑ σ, conj (W σ τ) * W σ υ) * ⟪u τ, v υ⟫_ℂ := Finset.sum_comm
    _ = _ := by
      simp only [W, spinWeight_gram, ite_mul, one_mul, zero_mul]
      simp

private def occupationMap (g : VacancySO3) (n : ℕ) :
    OccupationFibre n →ₗ[ℂ] OccupationFibre n where
  toFun f := ⟨fun σ => ∑ τ, spinWeight (spatial g) σ τ • shellPull g n (f τ), Memℓp.all _⟩
  map_add' f h := by
    apply lp.ext
    funext σ
    change (∑ τ, spinWeight (spatial g) σ τ • shellPull g n (f τ + h τ)) = _
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rfl
  map_smul' z f := by
    apply lp.ext
    funext σ
    change (∑ τ, spinWeight (spatial g) σ τ • shellPull g n (z • f τ)) =
      z • ∑ τ, spinWeight (spatial g) σ τ • shellPull g n (f τ)
    rw [Finset.smul_sum]
    simp only [map_smul, smul_comm (spinWeight (spatial g) σ _) z]

private theorem occupationMap_apply (g : VacancySO3) (n : ℕ) (f : OccupationFibre n)
    (σ : Spins (n + 1)) :
    occupationMap g n f σ = ∑ τ, spinWeight (spatial g) σ τ • shellPull g n (f τ) := rfl

private def occupationIso (g : VacancySO3) (n : ℕ) :
    OccupationFibre n →ₗᵢ[ℂ] OccupationFibre n :=
  (occupationMap g n).isometryOfInner fun f h => by
    simp only [lp.inner_eq_tsum, tsum_fintype, occupationMap_apply]
    rw [spin_inner g]
    exact Finset.sum_congr rfl fun τ _ => (shellPull g n).inner_map_map (f τ) (h τ)

private theorem occupationMap_one (n : ℕ) (f : OccupationFibre n) : occupationMap 1 n f = f := by
  apply lp.ext
  funext σ
  simp only [occupationMap_apply, spinWeight_one, shellPull_one, ite_smul, one_smul, zero_smul]
  simp

private theorem occupationMap_mul (g h : VacancySO3) (n : ℕ) (f : OccupationFibre n) :
    occupationMap (g * h) n f = occupationMap g n (occupationMap h n f) := by
  apply lp.ext
  funext σ
  simp only [occupationMap_apply, spinWeight_mul, shellPull_mul, Finset.sum_smul, map_sum,
    map_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

private def internalIso (g : VacancySO3) : InternalFibre →ₗᵢ[ℂ] InternalFibre where
  toFun f := ⟨fun n => occupationIso g n (f n), (lp.memℓp f).mono' fun n =>
    ((occupationIso g n).norm_map (f n)).le⟩
  map_add' f h := lp.ext (funext fun n => (occupationIso g n).map_add (f n) (h n))
  map_smul' a f := lp.ext (funext fun n => (occupationIso g n).map_smul a (f n))
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_lp_sq _).trans ((tsum_congr fun n => by
      change ‖occupationIso g n (f n)‖ ^ 2 = ‖f n‖ ^ 2
      rw [(occupationIso g n).norm_map]).trans (norm_lp_sq f).symm))

private theorem internalIso_one (f : InternalFibre) : internalIso 1 f = f :=
  lp.ext (funext fun n => occupationMap_one n (f n))

private theorem internalIso_mul (g h : VacancySO3) (f : InternalFibre) :
    internalIso (g * h) f = internalIso g (internalIso h f) :=
  lp.ext (funext fun n => occupationMap_mul g h n (f n))

private def internalEquiv (g : VacancySO3) : InternalFibre ≃ₗᵢ[ℂ] InternalFibre where
  __ := internalIso g
  invFun := internalIso g⁻¹
  left_inv f := by
    change internalIso g⁻¹ (internalIso g f) = f
    rw [← internalIso_mul, inv_mul_cancel, internalIso_one]
  right_inv f := by
    change internalIso g (internalIso g⁻¹ f) = f
    rw [← internalIso_mul, mul_inv_cancel, internalIso_one]

/-- The genuine unitary action of physical proper rotations on all internal
shell and spin coordinates, with no momentum pull on the base. -/
def representation : VacancySO3 →* (InternalFibre ≃ₗᵢ[ℂ] InternalFibre) where
  toFun := internalEquiv
  map_one' := LinearIsometryEquiv.ext internalIso_one
  map_mul' g h := LinearIsometryEquiv.ext (internalIso_mul g h)

private theorem representation_apply (g : VacancySO3) (f : InternalFibre) (n : ℕ) (σ : Spins (n + 1)) :
    representation g f n σ = ∑ τ, spinWeight (spatial g) σ τ • shellPull g n (f n τ) := rfl

/-- The internal group action pulls the free shell by the inverse spatial
rotation and applies the product spin matrix. -/
theorem representation_ae (g : VacancySO3) (f : InternalFibre) (n : ℕ) (σ : Spins (n + 1)) :
    ∀ᵐ q ∂(volume : Measure (Shell n)), representation g f n σ q =
      spinMix (spatial g) (fun τ => f n τ (vacancyShellIsometry (spatial g).symm n q)) σ := by
  rw [representation_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (τ : Spins (n + 1)) :
      (spinWeight (spatial g) σ τ • shellPull g n (f n τ)) =ᵐ[volume]
        fun q => spinWeight (spatial g) σ τ * f n τ (vacancyShellIsometry (spatial g).symm n q) := by
    have hp := shellPull_ae g n (f n τ)
    rw [spatial_inv] at hp
    exact (Lp.coeFn_smul _ _).trans (hp.const_smul _)
  filter_upwards [ae_all_iff.mpr h] with q hq
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun τ _ => hq τ

private theorem matrixEntry_continuous (i j : Axis) : Continuous (fun g : VacancySO3 => g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem spatial_continuous :
    Continuous (fun z : VacancySO3 × Space3 => spatial z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    (f := fun z : VacancySO3 × Space3 => fun i => spatial z.1 z.2 i)
  apply continuous_pi
  intro i
  simp_rw [spatial_coord]
  exact continuous_finsetSum _ fun j _ =>
    ((matrixEntry_continuous i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp continuous_snd)

private def shellPullMap (g : VacancySO3) (n : ℕ) : C(Shell n, Shell n) :=
  ⟨vacancyShellIsometry (spatial g⁻¹) n, (vacancyShellIsometry (spatial g⁻¹) n).continuous⟩

private theorem shellPull_continuous (n : ℕ) (f : BindingSourceFubini.Fibre n) :
    Continuous (fun g : VacancySO3 => shellPull g n f) := by
  have hc : Continuous (fun g : VacancySO3 => shellPullMap g n) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    change Continuous (fun z : VacancySO3 × Shell n => spatial z.1⁻¹ (z.2 i))
    have h₁ : Continuous (fun z : VacancySO3 × Shell n => z.1⁻¹) :=
      (continuous_fst : Continuous (Prod.fst : VacancySO3 × Shell n → VacancySO3)).inv
    have h₂ : Continuous (fun z : VacancySO3 × Shell n => z.2 i) :=
      (continuous_apply i).comp continuous_snd
    change Continuous ((fun z : VacancySO3 × Space3 => spatial z.1 z.2) ∘
      (fun z : VacancySO3 × Shell n => (z.1⁻¹, z.2 i)))
    exact spatial_continuous.comp (f := fun z : VacancySO3 × Shell n => (z.1⁻¹, z.2 i))
      (h₁.prodMk h₂)
  let μ : Measure (Shell n) := volume
  have hm (g : VacancySO3) : MeasurePreserving (shellPullMap g n) μ μ :=
    vacancyShellIsometry_measurePreserving (spatial g⁻¹) n
  have hf : Continuous (fun _ : VacancySO3 => f) := continuous_const
  exact hf.compMeasurePreservingLp (μ := μ) (ν := μ) hc hm ENNReal.ofNat_ne_top

private theorem spinEntry_continuous (a b : Component) :
    Continuous (fun g : VacancySO3 => spinEntry (spatial g) a b) := by
  rcases a with ⟨i, j⟩ | u <;> rcases b with ⟨r, s⟩ | v
  · simp only [spinEntry, spatial_axis]
    exact (Complex.continuous_ofReal.comp (matrixEntry_continuous i r)).mul
      (Complex.continuous_ofReal.comp (matrixEntry_continuous j s))
  all_goals exact continuous_const

private theorem spinWeight_continuous {n : ℕ} (σ τ : Spins n) :
    Continuous (fun g : VacancySO3 => spinWeight (spatial g) σ τ) :=
  continuous_finsetProd _ fun i _ => spinEntry_continuous (σ i) (τ i)

private theorem occupationMap_continuous (n : ℕ) (f : OccupationFibre n) :
    Continuous (fun g : VacancySO3 => occupationMap g n f) := by
  have h (g : VacancySO3) : occupationMap g n f =
      ∑ σ, lp.single 2 σ (occupationMap g n f σ) := by
    simpa only [tsum_fintype] using
      (lp.hasSum_single ENNReal.ofNat_ne_top (occupationMap g n f)).tsum_eq.symm
  rw [funext h]
  apply continuous_finsetSum
  intro σ _
  apply (lp.singleContinuousLinearMap ℂ (fun _ : Spins (n + 1) => BindingSourceFubini.Fibre n)
    2 σ).continuous.comp
  simp only [occupationMap_apply]
  exact continuous_finsetSum _ fun τ _ =>
    (spinWeight_continuous σ τ).smul (shellPull_continuous n (f τ))

private theorem representation_occupation (g : VacancySO3) (f : InternalFibre) (n : ℕ) :
    representation g f n = occupationMap g n (f n) := rfl

private theorem representation_single (g : VacancySO3) (n : ℕ) (f : OccupationFibre n) :
    representation g (lp.single 2 n f) = lp.single 2 n (occupationMap g n f) := by
  apply lp.ext
  funext j
  rw [representation_occupation]
  by_cases h : j = n
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne 2 n f h, lp.single_apply_ne 2 n (occupationMap g n f) h, map_zero]

private def finiteSum (z : InternalFibre × Finset ℕ) : InternalFibre :=
  ∑ i ∈ z.2, lp.single 2 i (z.1 i)

private theorem finiteSum_dense : Dense (range finiteSum) := by
  intro v
  exact mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (Eventually.of_forall fun s => ⟨(v, s), rfl⟩)

private theorem finiteSum_continuous (v : InternalFibre) (s : Finset ℕ) :
    Continuous (fun g : VacancySO3 => representation g (finiteSum (v, s))) := by
  simp only [finiteSum, map_sum, representation_single]
  exact continuous_finsetSum _ fun n _ =>
    (lp.singleContinuousLinearMap ℂ OccupationFibre 2 n).continuous.comp
      (occupationMap_continuous n (v n))

private theorem joint_continuous :
    Continuous (fun z : InternalFibre × VacancySO3 => representation z.2 z.1) := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 finiteSum_dense ?_ ?_
  · rintro _ ⟨⟨v, s⟩, rfl⟩
    exact finiteSum_continuous v s
  · intro g
    exact (representation g).isometry.lipschitzWith

/-- Strong continuity on the full countable internal Hilbert sum. -/
theorem representation_continuous (f : InternalFibre) :
    Continuous (fun g : VacancySO3 => representation g f) := by
  change Continuous ((fun z : InternalFibre × VacancySO3 => representation z.2 z.1) ∘
    (fun g : VacancySO3 => (f, g)))
  exact joint_continuous.comp (f := fun g : VacancySO3 => (f, g))
    (continuous_const.prodMk continuous_id)

/-- The internal representation gives the exact physical source law after
the separate inverse pull of the total momentum. -/
theorem sourceBundle_boost_ae {c : Constants} (x : Realized c) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (v : BindingFixedSource.source x) :
    BindingSourceRotation.sourceBundle x
        ⟨x.F.boost A v.val, BindingSourceRotation.boost_mem_source x A hA v⟩ =ᵐ[volume]
      fun p => representation (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA))
        (BindingSourceRotation.sourceBundle x v ((vacancyLorentzRotation A hA).val.symm p)) := by
  let R := vacancyLorentzRotation A hA
  let g := vacancySpatialRotationMatrix R
  filter_upwards [BindingSourceRotation.sourceBundle_boost_rest x A hA v] with p hp
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  have hin := representation_ae g
    (BindingSourceRotation.sourceBundle x v (R.val.symm p)) n σ
  have hR : spatial g = R.val := spatial_rotationMatrix R
  rw [hR] at hin
  filter_upwards [hp n, hin] with q hq hi
  exact (hq σ).trans hi.symm

end QG.Scalar.Binding.BindingInternalRotation
