import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedExitReality

/-! Conjugation in the screened occupation sum and reality of the exit Gram. -/

noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local notation "Rest" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "SectorAt" n:arg => Hilbert.E (fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future)

private def scalarConj : ℂ →ₛₗᵢ[starRingEnd ℂ] ℂ where
  toFun := conj
  map_add' := map_add conj
  map_smul' := map_mul conj
  norm_map' := Complex.norm_conj

private theorem inner_conj_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    (J : E →ₛₗᵢ[starRingEnd ℂ] F) (x y : E) :
    ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y]
  have hAdd : ‖J x + J y‖ = ‖x + y‖ := by rw [← map_add, J.norm_map]
  have hSub : ‖J x - J y‖ = ‖x - y‖ := by rw [← map_sub, J.norm_map]
  have hPlus : ‖J x + Complex.I • J y‖ = ‖x - Complex.I • y‖ := by
    rw [← J.norm_map (x - Complex.I • y), map_sub, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hMinus : ‖J x - Complex.I • J y‖ = ‖x + Complex.I • y‖ := by
    rw [← J.norm_map (x + Complex.I • y), map_add, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  simp only [RCLike.I_to_complex, hAdd, hSub, hPlus, hMinus, map_div₀, map_add,
    map_sub, map_mul, map_pow, RCLike.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private def conjugateLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure X) (J : E →ₛₗᵢ[starRingEnd ℂ] E) :
    Lp E 2 μ →ₛₗᵢ[starRingEnd ℂ] Lp E 2 μ where
  toFun f := J.toContinuousLinearMap.compLp f
  map_add' := (J.toContinuousLinearMap.compLpₗ 2 μ).map_add
  map_smul' := (J.toContinuousLinearMap.compLpₗ 2 μ).map_smulₛₗ
  norm_map' f := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    exact (J.toContinuousLinearMap.coeFn_compLp' f).mono fun _ hx =>
      (congrArg norm hx).trans (J.norm_map _)

private theorem conjugateLp_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure X) (J : E →ₛₗᵢ[starRingEnd ℂ] E) (f : Lp E 2 μ) :
    conjugateLp μ J f =ᵐ[μ] fun x => J (f x) :=
  J.toContinuousLinearMap.coeFn_compLp' f

private def spinConj (n : ℕ) : FixedTotalSpin n →ₛₗᵢ[starRingEnd ℂ] FixedTotalSpin n := by
  let R : FixedTotalSpin n ≃ₗᵢ[ℝ] FixedTotalSpin n :=
    LinearIsometryEquiv.piLpCongrRight 2 (fun _ => Complex.conjLIE)
  exact {
    toFun := fun v => R v
    map_add' := R.map_add
    map_smul' := fun z v => WithLp.ofLp_injective 2 (funext fun i => map_mul conj z (v.ofLp i))
    norm_map' := R.norm_map }

private theorem spinConj_apply (n : ℕ) (v : FixedTotalSpin n) (i : Spins (2+n)) :
    (spinConj n v).ofLp i = conj (v.ofLp i) := rfl

private theorem spinScreened_conj {n : ℕ} {p : Shell n} {v : Spins n → ℂ} (h : SpinScreened p v) :
    SpinScreened p (fun j => conj (v j)) := by
  intro l i
  refine ⟨fun a b => congrArg conj ((h l i).1 a b), ?_, fun b => ?_⟩
  · simpa only [map_sum, map_zero] using congrArg conj (h l i).2.1
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using congrArg conj ((h l i).2.2 b)

private def occupationConj (n : ℕ) : SectorAt n →ₛₗᵢ[starRingEnd ℂ] SectorAt n := by
  let μ := occupationFibreMeasure n (1,0)
  let J := conjugateLp μ (spinConj n)
  have hmap (u : SectorAt n) :
      J u.val ∈ fixedTotalOccupation n (1,0) unitOccupationTotal_future := by
    have hu : FixedTotalOccupationValid n (1,0) u.val := u.property
    change FixedTotalOccupationValid n (1,0) (J u.val)
    have hcoe := conjugateLp_ae μ (spinConj n) u.val
    constructor
    · filter_upwards [hcoe, hu.1] with p hp hs
      rw [hp]
      exact spinScreened_conj hs
    · intro σ
      filter_upwards [hcoe, (occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ).quasiMeasurePreserving.ae hcoe, hu.2 σ] with p h₁ h₂ h₃
      intro i
      rw [h₁,h₂,spinConj_apply,spinConj_apply,h₃]
  exact {
    toFun := fun u => ⟨J u.val, hmap u⟩
    map_add' := fun u v => Subtype.ext (J.map_add u.val v.val)
    map_smul' := fun z u => Subtype.ext (J.map_smulₛₗ z u.val)
    norm_map' := fun u => J.norm_map u.val }

open private restShape_fibre_preserving fixedTotalRestShapeWave_ae
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape

private theorem restShapeIsometry_conj (n : ℕ) (u : SectorAt n) :
    fixedTotalRestShapeIsometry n (occupationConj n u) =
      conjugateLp (ordinaryRestPhase n) scalarConj (fixedTotalRestShapeIsometry n u) := by
  apply Lp.ext
  have h₀ := fixedTotalRestShapeWave_ae (occupationConj n u)
  have h₁ := fixedTotalRestShapeWave_ae u
  have h₂ := (restShape_fibre_preserving n).quasiMeasurePreserving.ae
    (conjugateLp_ae (occupationFibreMeasure n (1,0)) (spinConj n) u.val)
  have h₃ := (Measure.quasiMeasurePreserving_fst (μ := restShapeVolume n)
    (ν := Measure.count (α := Spins (2+n)))).ae h₂
  filter_upwards [fixedTotalRestShapeIsometry_ae n (occupationConj n u),
    fixedTotalRestShapeIsometry_ae n u, h₀, h₁, h₃,
    conjugateLp_ae (ordinaryRestPhase n) scalarConj (fixedTotalRestShapeIsometry n u)]
    with z h₄ h₅ h₆ h₇ h₈ h₉
  rw [h₄, h₉, h₅, h₆, h₇]
  change ((conjugateLp (occupationFibreMeasure n (1,0)) (spinConj n) u.val) z.1.val).ofLp z.2 =
    conj ((u.val z.1.val).ofLp z.2)
  exact (congrArg (fun v : FixedTotalSpin n => v.ofLp z.2) h₈).trans (spinConj_apply _ _ _)

private theorem conjugateLp_fixed_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) {F : X → ℂ} (hf : f =ᵐ[μ] F) (hF : ∀ x, conj (F x) = F x) :
    conjugateLp μ scalarConj f = f := by
  apply Lp.ext
  filter_upwards [conjugateLp_ae μ scalarConj f, hf] with x h₁ h₂
  rw [h₁,h₂]
  exact hF x

private theorem restShapeAdjoint_fixed (n : ℕ) (f : Lp ℂ 2 (ordinaryRestPhase n))
    (hf : conjugateLp (ordinaryRestPhase n) scalarConj f = f) :
    let S : SectorAt n →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
      (fixedTotalRestShapeIsometry n).toContinuousLinearMap
    occupationConj n (S.adjoint f) = S.adjoint f := by
  intro S
  apply ext_inner_right ℂ
  intro v
  have h' := inner_conj_isometry (conjugateLp (ordinaryRestPhase n) scalarConj) f (S v)
  have hs : conjugateLp (ordinaryRestPhase n) scalarConj (S v) = S (occupationConj n v) :=
    (restShapeIsometry_conj n v).symm
  rw [hf, hs] at h'
  have hconj (v' : SectorAt n) : occupationConj n (occupationConj n v') = v' := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [conjugateLp_ae (occupationFibreMeasure n (1,0)) (spinConj n) v'.val,
      conjugateLp_ae (occupationFibreMeasure n (1,0)) (spinConj n) (occupationConj n v').val]
      with p h₁ h₂
    change (conjugateLp (occupationFibreMeasure n (1,0)) (spinConj n) (occupationConj n v').val) p =
      v'.val p
    rw [h₂]
    change spinConj n ((conjugateLp (occupationFibreMeasure n (1,0)) (spinConj n) v'.val) p) = _
    rw [h₁]
    apply WithLp.ofLp_injective 2
    funext i
    rw [spinConj_apply, spinConj_apply, Complex.conj_conj]
  calc
    _ = ⟪occupationConj n (S.adjoint f), occupationConj n (occupationConj n v)⟫_ℂ := by rw [hconj]
    _ = conj ⟪S.adjoint f, occupationConj n v⟫_ℂ := inner_conj_isometry _ _ _
    _ = _ := by
      rw [ContinuousLinearMap.adjoint_inner_left, h', Complex.conj_conj,
        ContinuousLinearMap.adjoint_inner_left]


private def occupationConjSum : (Rest).E →ₛₗᵢ[starRingEnd ℂ] (Rest).E where
  toFun u := ⟨fun n => occupationConj n (u n), memℓp_gen (by
    simpa only [LinearIsometry.norm_map] using (lp.memℓp u).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩
  map_add' u v := by
    ext n
    exact (occupationConj n).map_add (u n) (v n)
  map_smul' a u := by
    ext n
    exact (occupationConj n).map_smulₛₗ a (u n)
  norm_map' u := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Real.rpow_two, ← ENNReal.toReal_ofNat, lp.norm_rpow_eq_tsum hp]
    exact tsum_congr fun n => congrArg (fun x : ℝ => x ^ (2 : ℝ≥0∞).toReal)
      ((occupationConj n).norm_map (u n))

private theorem inclusion_fixed (n : ℕ) (f : Lp ℂ 2 (ordinaryRestPhase n))
    (hf : conjugateLp (ordinaryRestPhase n) scalarConj f = f) :
    occupationConjSum (fixedTotalRestColumnInclusion n f) = fixedTotalRestColumnInclusion n f := by
  let S : SectorAt n →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
    (fixedTotalRestShapeIsometry n).toContinuousLinearMap
  have hfixed := restShapeAdjoint_fixed n f hf
  have h (k : ℕ) :
      occupationConj k ((lp.single 2 n (S.adjoint f) : (Rest).E) k) =
        (lp.single 2 n (S.adjoint f) : (Rest).E) k := by
    by_cases h : k = n
    · subst k
      erw [lp.single_apply_self]
      exact hfixed
    · rw [lp.single_apply_ne _ _ _ h, map_zero]
  exact lp.ext (funext h)

private theorem term_fixed_of_real (n : ℕ)
    (f : Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase)
    (F : AngularIndex → OrdinaryRestIndex n → ℂ)
    (hF : ∀ a z, conj (F a z) = F a z)
    (hf : ∀ᵐ a ∂angularPhase, f a =ᵐ[ordinaryRestPhase n] F a) :
    conjugateLp angularPhase occupationConjSum ((fixedTotalRestColumnInclusion n).compLp f) =
      (fixedTotalRestColumnInclusion n).compLp f := by
  apply Lp.ext
  filter_upwards [hf, conjugateLp_ae angularPhase occupationConjSum
      ((fixedTotalRestColumnInclusion n).compLp f),
    (fixedTotalRestColumnInclusion n).coeFn_compLp' f] with a h₁ h₂ h₃
  rw [h₂,h₃]
  exact inclusion_fixed n (f a) (conjugateLp_fixed_of_ae (f a) h₁ (hF a))

private theorem compLp_comp {X E F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {μ : Measure X} (T : F →L[ℂ] G) (S : E →L[ℂ] F) (f : Lp E 2 μ) :
    (T.comp S).compLp f = T.compLp (S.compLp f) := by
  apply Lp.ext
  filter_upwards [(T.comp S).coeFn_compLp' f, T.coeFn_compLp' (S.compLp f), S.coeFn_compLp' f]
    with a h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

/-- The Gram of the undressed mixed exit has zero imaginary part in the
product angular measure. The hypothesis is the already supplied absolute
summability of the ordinary exit terms. -/
theorem ae_fixedTotalPhysicalMixedColumn_gram_im_eq_zero (A : CollisionData) (c : Constants)
    (P : futureCone) (hRs : A.Rs ≤ 1/2) (hz : c.vertex * invariantMass P < 1)
    (hSummable : Summable fun n => ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖) :
    let f := fixedTotalPhysicalMixedColumnLp A c P
    ∀ᵐ z ∂angularPhase.prod angularPhase, (⟪f z.1,f z.2⟫_ℂ).im = 0 := by
  intro f
  let J := conjugateLp angularPhase occupationConjSum
  have hOrd n : J (fixedTotalPhysicalOrdinaryColumnTerm A c P n) =
      fixedTotalPhysicalOrdinaryColumnTerm A c P n := by
    unfold fixedTotalPhysicalOrdinaryColumnTerm
    rw [compLp_comp]
    have he : ∀ᵐ a ∂angularPhase,
        ((mixedRestSpinAction n P).compLp (ordinaryMixedRestColumnLp A c n P) a) =
          mixedRestSpinAction n P (ordinaryMixedRestColumnLp A c n P a) :=
      (mixedRestSpinAction n P).coeFn_compLp' _
    refine term_fixed_of_real n _ _ (fixedTotalPhysicalMixedOrdinaryEntry_real A c n P) ?_
    filter_upwards [he, ae_fixedTotalPhysicalOrdinaryShapeColumn A c P n] with a he' ha
    rw [he']
    exact ha
  have hAdd : J (fixedTotalPhysicalAddedColumnTerm A c P) =
      fixedTotalPhysicalAddedColumnTerm A c P := by
    let g : Lp (Lp ℂ 2 (ordinaryRestPhase 1)) 2 angularPhase := markedPhysicalRestColumnLp A c P
    let T : Lp ℂ 2 (ordinaryRestPhase 1) →L[ℂ] Lp ℂ 2 (ordinaryRestPhase 1) :=
      mixedRestSpinAction 1 P
    change J (((fixedTotalRestColumnInclusion 1).comp T).compLp g) =
      ((fixedTotalRestColumnInclusion 1).comp T).compLp g
    rw [compLp_comp]
    have he := T.coeFn_compLp' g
    refine term_fixed_of_real 1 _ _ (fixedTotalPhysicalMixedAddedEntry_real A c P) ?_
    filter_upwards [he, ae_fixedTotalPhysicalAddedShapeColumn A c P hRs hz] with a he' ha
    rw [he']
    exact ha
  have hfix : J f = f := by
    change J ((∑' n, fixedTotalPhysicalOrdinaryColumnTerm A c P n) +
      fixedTotalPhysicalAddedColumnTerm A c P) = _
    rw [map_add, hAdd]
    have hs : Summable (fixedTotalPhysicalOrdinaryColumnTerm A c P) := hSummable.of_norm
    change J.toContinuousLinearMap (∑' n, fixedTotalPhysicalOrdinaryColumnTerm A c P n) + _ = _
    rw [J.toContinuousLinearMap.map_tsum hs]
    exact congrArg₂ (· + ·) (tsum_congr hOrd) rfl
  have hae : ∀ᵐ a ∂angularPhase, f a = occupationConjSum (f a) := by
    have h := conjugateLp_ae angularPhase occupationConjSum f
    rwa [← show J = conjugateLp angularPhase occupationConjSum from rfl, hfix] at h
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := angularPhase) (ν := angularPhase)).ae hae,
    (Measure.quasiMeasurePreserving_snd (μ := angularPhase) (ν := angularPhase)).ae hae] with z h₁ h₂
  have h := inner_conj_isometry occupationConjSum (f z.1) (f z.2)
  rw [← h₁, ← h₂] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

end QG.Scalar.Scattering
