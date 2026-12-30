import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct

/-! The product read on the full travelling Hilbert space once its
orthonormal complementary profiles have been realized. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Witness QG.Recognition
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.MovingFibreEmbedding

open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

section Product

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {μ : Measure S} {ν : Measure T} [SFinite ν]

private theorem product_memLp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun z : S × T => f z.1 * g z.2) 2 (μ.prod ν) := by
  refine (memLp_two_iff ((Lp.aestronglyMeasurable f).comp_fst.mul
    (Lp.aestronglyMeasurable g).comp_snd)).mpr ?_
  change (∫⁻ z : S × T, ‖f z.1 * g z.2‖ₑ ^ (2 : ℕ) ∂μ.prod ν) < ∞
  simp only [enorm_mul, mul_pow]
  rw [lintegral_prod_mul ((Lp.aestronglyMeasurable f).aemeasurable.enorm.pow_const _)
    ((Lp.aestronglyMeasurable g).aemeasurable.enorm.pow_const _),
    ← enorm_Lp_sq f, ← enorm_Lp_sq g]
  finiteness

private def productClass (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (product_memLp f g).toLp (fun z : S × T => f z.1 * g z.2)

private theorem productClass_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    productClass f g =ᵐ[μ.prod ν] fun z => f z.1 * g z.2 :=
  (product_memLp f g).coeFn_toLp

variable [SFinite μ]

private theorem productClass_inner (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ⟪productClass f g, productClass f' g'⟫_ℂ = ⟪f,f'⟫_ℂ * ⟪g,g'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def f f', L2.inner_def g g', ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [productClass_ae f g, productClass_ae f' g'] with z h₀ h₁
  rw [h₀, h₁]
  simp only [RCLike.inner_apply, map_mul]
  ring

variable {H A K : Hilbert}

private theorem isometryOfGram_exists {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {v : ι → E} (w : ι → F)
    (hv : Total v) (hGram : Matrix.gram ℂ v = Matrix.gram ℂ w) :
    ∃ U : E →ₗᵢ[ℂ] F, ∀ i, U (v i) = w i := by
  let V := (Submodule.span ℂ (Set.range w)).topologicalClosure
  let wV (i : ι) : V := ⟨w i, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self i))⟩
  let : IsClosed (V : Set F) := Submodule.isClosed_topologicalClosure _
  have hV : Total wV := by
    apply (totalSpan _).mpr
    intro y
    apply closure_subtype.mpr
    have hImage :
        Subtype.val '' (Submodule.span ℂ (Set.range wV) : Set V) =
          (Submodule.span ℂ (Set.range w) : Set F) := by
      change (Submodule.map V.subtype (Submodule.span ℂ (Set.range wV)) : Set F) = _
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hImage]
    exact y.property
  have hGram' : Matrix.gram ℂ v = Matrix.gram ℂ wV := hGram
  obtain ⟨U, hU⟩ := totalEquiv hv hV hGram'
  exact ⟨V.subtypeₗᵢ.comp U.toLinearIsometry, fun i => congrArg Subtype.val (hU i)⟩

private theorem productRead_exists (J : Split H A K) (L : H.E →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (M : A.E →ₗᵢ[ℂ] Lp ℂ 2 ν) :
    ∃ D : K.E →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν), ∀ t u,
      D (J.pair t u) = productClass (L t) (M u) := by
  obtain ⟨D, hD⟩ := isometryOfGram_exists
    (fun z : H.E × A.E => productClass (L z.1) (M z.2)) (pairTotal J) (Matrix.ext fun p q => by
    simp only [Matrix.gram_apply, J.inner, productClass_inner, L.inner_map_map, M.inner_map_map])
  exact ⟨D, fun t u => hD (t,u)⟩

/-- Product reading on arbitrary travelling vectors and arbitrary complementary
vectors. The isometric extension uses the full span of physical simple tensors. -/
def productRead (J : Split H A K) (L : H.E →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (M : A.E →ₗᵢ[ℂ] Lp ℂ 2 ν) : K.E →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  (productRead_exists J L M).choose

theorem productRead_pair (J : Split H A K) (L : H.E →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (M : A.E →ₗᵢ[ℂ] Lp ℂ 2 ν) (t : H.E) (u : A.E) :
    productRead J L M (J.pair t u) =ᵐ[μ.prod ν] fun z => L t z.1 * M u z.2 := by
  rw [productRead, (productRead_exists J L M).choose_spec t u]
  exact productClass_ae _ _

end Product

open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre

variable {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
  {X : ProductCoordinates x first a}
  {D : HardMeasure c a.hardCount} {d : ℝ} {P : Space3}

private theorem complementRead_exists
    {w : {i : Internal // i.allowed X.digits} → Lp ℂ 2 (D.recoiling d P)}
    (hw : Orthonormal ℂ w) :
    ∃ L : X.complement.E →ₗᵢ[ℂ] Lp ℂ 2 (D.recoiling d P), ∀ i, L (X.basis i) = w i := by
  apply isometryOfGram_exists w ((totalSpan _).mpr
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr X.basis.dense_span))
  exact (Matrix.gram_eq_one_iff_orthonormal.mpr X.basis.orthonormal).trans
    (Matrix.gram_eq_one_iff_orthonormal.mpr hw).symm

/-- Extend the orthonormal complementary waves to the entire frozen
complement Hilbert space, with no finite-occupation truncation. -/
def complementRead
    {w : {i : Internal // i.allowed X.digits} → Lp ℂ 2 (D.recoiling d P)}
    (hw : Orthonormal ℂ w) :
    X.complement.E →ₗᵢ[ℂ] Lp ℂ 2 (D.recoiling d P) :=
  (complementRead_exists hw).choose

theorem complementRead_basis
    {w : {i : Internal // i.allowed X.digits} → Lp ℂ 2 (D.recoiling d P)}
    (hw : Orthonormal ℂ w) (i : {i : Internal // i.allowed X.digits}) :
    complementRead hw (X.basis i) = w i :=
  (complementRead_exists hw).choose_spec i

/-- Construct the frozen full fibre embedding from the actual complementary
read, acting on every travelling vector before the joint support cut. -/
def fibre [SFinite (D.recoiling d P)]
    (M : X.complement.E →ₗᵢ[ℂ] Lp ℂ 2 (D.recoiling d P)) : FibreEmbedding X D d P where
  remaining := X.complement
  target := X.internal
  split := X.split
  remainingRead := M
  read := productRead X.split (OccupationRead.read x) M
  complement := LinearIsometry.id
  transfer := LinearIsometry.id
  onPair := fun _ _ => rfl
  readPair t u := by
    filter_upwards [productRead_pair X.split (OccupationRead.read x) M t u,
      Measure.quasiMeasurePreserving_fst.ae (OccupationRead.read_ae x t)] with z hpair htravel
    rw [hpair, htravel]

end QG.Scalar.Binding.MovingFibreEmbedding
