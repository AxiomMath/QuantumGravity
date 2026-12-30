import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBinMenu
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPair
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRigidMotion
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
import QG.Boson.FreeFlight
import Mathlib.Analysis.Normed.Operator.Extend

/-! Exterior localization of coherent occupation vectors in the original physical chart. -/

noncomputable section

set_option maxHeartbeats 1200000

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Binding.PressureFillingOccupationLocalization

open QG.Scalar.Microscopic (visitSectors visitOccupationVector visitOccupationVector_coherent)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae mask_mask)
open PressureFillingOneParticle
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingSemiclassical (Spatial exteriorProjection)
open private exterior_ae interior_ae exteriorIndicator_measurable exteriorIndicator_bound
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private AmbientSector packWave sectorRep sectorInner_rep from QG.Boson.Completion
open private occupationList occupationWave occupationNormalization occupationWave_representatives
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
open private InnerSpace InnerSpace.mk InnerSpace.E tensorPower tensorPoint tensorPoint_inner tensorMap tensorMap_point
  tensorMap_sub_norm tensorIso tensorIso_map coefficientSpace ambientWave ambientWave_rep
  ambient_eq sectorRep_sum sectorRep_smul permuted_product
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

/-- Lebesgue position coordinates of an ordered sector, with the original spin slots. -/
abbrev PositionSector (n : ℕ) := Lp (EuclideanSpace ℂ (Spins n)) 2 (volume : Measure (Shell n))

private def interior (r : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | ∀ j, ‖k j‖ < r}

private theorem interior_measurable (r : ℝ) (n : ℕ) : MeasurableSet (interior r n) := by
  rw [show interior r n = ⋂ j : Fin n, {k : Shell n | ‖k j‖ < r} from by
    ext k
    simp [interior]]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt ((continuous_apply j).norm.measurable) measurable_const

/-- The exterior event consists of the configurations with at least one leg outside
the open chart ball. The vacuum has an empty exterior event. -/
def exterior (r : ℝ) (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  mask (interior_measurable r n).compl

/-- The exterior test is literal multiplication by the configuration indicator. -/
theorem exterior_ae_eq (r : ℝ) (n : ℕ) (u : PositionSector n) :
    exterior r n u =ᵐ[volume] {k : Shell n | ∃ j, r ≤ ‖k j‖}.indicator u := by
  have he : (interior r n)ᶜ = {k : Shell n | ∃ j, r ≤ ‖k j‖} := by
    ext k
    simp [interior, not_lt]
  simpa only [exterior, ← he] using mask_ae (μ := (volume : Measure (Shell n)))
    (interior_measurable r n).compl u

theorem exterior_apply_twice (r : ℝ) (n : ℕ) (u : PositionSector n) :
    exterior r n (exterior r n u) = exterior r n u := by
  unfold exterior
  simpa only [Set.inter_self] using
    mask_mask (interior_measurable r n).compl (interior_measurable r n).compl u

/-- Normalize a physical radius by the chart length. -/
theorem exterior_physical_radius (a R : ℝ) (ha : 0 < a) (n : ℕ) (u : PositionSector n) :
    exterior (R / a) n u =ᵐ[volume] {k : Shell n | ∃ j, R ≤ ‖a • k j‖}.indicator u := by
  have h : {k : Shell n | ∃ j, R / a ≤ ‖k j‖} =
      {k : Shell n | ∃ j, R ≤ ‖a • k j‖} := by
    ext k
    simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ha.le, div_le_iff₀ ha, mul_comm a]
  rw [← h]
  exact exterior_ae_eq (R / a) n u

theorem exterior_norm (r : ℝ) (n : ℕ) : ‖exterior r n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [exterior_ae_eq r n u] with k hk
  rw [hk]
  by_cases h : k ∈ {k : Shell n | ∃ j, r ≤ ‖k j‖} <;> simp [h]

private abbrev positionSpace : InnerSpace := InnerSpace.mk (ComponentSpace Component)

private theorem product_mem_of_memLp {n : ℕ} {f : Fin n → Amp}
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume) (i : Spins n) :
    MemLp (fun k => productSector f k i) 2 volume := by
  have hm : AEStronglyMeasurable (fun k => productSector f k i) volume := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun j _ => ?_
    exact (hf j _).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [productSector, norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure Space3))
    (f := fun j k => ‖f j k (i j)‖ ^ 2) fun j => (hf j _).integrable_norm_pow (by decide)

private def orderedWave {n : ℕ} (f : Fin n → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume) : AmbientSector n :=
  ambientWave (productSector f) (product_mem_of_memLp hf)

private theorem orderedWave_inner {n : ℕ} (f g : Fin n → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume)
    (hg : ∀ j i, MemLp (fun k => g j k i) 2 volume) :
    ⟪orderedWave f hf, orderedWave g hg⟫_ℂ = ∏ j, pairAmp (f j) (g j) := by
  rw [orderedWave, orderedWave, ← sectorInner_rep,
    sectorInner_congr (ambientWave_rep _ _) (ambientWave_rep _ _), product_inner]

private abbrev positionAmp (u : ComponentSpace Component) : Amp := fun k i => u i k

private theorem positionAmp_pair (u v : ComponentSpace Component) :
    pairAmp (positionAmp u) (positionAmp v) = ⟪u,v⟫_ℂ := by
  rw [pairAmp, integral_finsetSum, PiLp.inner_apply]
  · exact Finset.sum_congr rfl fun i _ => by simp only [L2.inner_def, RCLike.inner_apply', positionAmp]
  · exact fun i _ => (Lp.memLp (u i)).star.integrable_mul (Lp.memLp (v i))

private def oneExterior (r : ℝ) : ComponentSpace Component →L[ℂ] (ComponentSpace Component) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Component => Spatial)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (exteriorProjection r).comp (PiLp.proj 2 (fun _ : Component => Spatial) i))

private def oneInterior (r : ℝ) : ComponentSpace Component →L[ℂ] (ComponentSpace Component) :=
  ContinuousLinearMap.id ℂ _ - oneExterior r

private theorem oneExterior_apply (r : ℝ) (u : ComponentSpace Component) (i : Component) :
    oneExterior r u i = exteriorProjection r (u i) := rfl

private theorem oneInterior_apply (r : ℝ) (u : ComponentSpace Component) (i : Component) :
    oneInterior r u i = ((ContinuousLinearMap.id ℂ Spatial - exteriorProjection r) (u i)) := rfl

private theorem oneInterior_norm (r : ℝ) : ‖oneInterior r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [interior_ae r (u i)] with k hk
  rw [oneInterior_apply, hk]
  by_cases h : ‖k‖ < r <;> simp [h]

/-- A simultaneous bound on the component reads costs only the fixed spin multiplicity. -/
theorem oneExterior_bound (r : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V →L[ℂ] (ComponentSpace Component)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u i, ‖exteriorProjection r (U u i)‖ ≤ ε * ‖u‖) :
    ‖(oneExterior r).comp U‖ ≤ Real.sqrt (Fintype.card Component : ℝ) * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hε)
  intro u
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
  simp only [ContinuousLinearMap.comp_apply, oneExterior_apply]
  calc
    _ ≤ ∑ _ : Component, (ε * ‖u‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (h u i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring


private def weightedWave {J : Type} {n : ℕ} (s : Finset J) (w : J → ℂ)
    (f : J → Fin n → Amp) (hf : ∀ j l i, MemLp (fun k => f j l k i) 2 volume) :
    AmbientSector n :=
  ∑ j ∈ s, w j • orderedWave (f j) (hf j)

private theorem weightedWave_rep {J : Type} {n : ℕ} (s : Finset J) (w : J → ℂ)
    (f : J → Fin n → Amp) (hf : ∀ j l i, MemLp (fun k => f j l k i) 2 volume) :
    sectorRep (weightedWave s w f hf) =ᵐ[volume] ∑ j ∈ s, w j • productSector (f j) := by
  have h (j : J) :
      sectorRep (w j • orderedWave (f j) (hf j)) =ᵐ[volume] w j • productSector (f j) :=
    (sectorRep_smul _ _).trans ((ambientWave_rep _ _).const_smul _)
  filter_upwards [sectorRep_sum s (fun j => w j • orderedWave (f j) (hf j)),
    (Finset.eventually_all s).mpr fun j _ => h j] with k hs hj
  rw [weightedWave, hs]
  simp only [Finset.sum_apply, Pi.smul_apply] at *
  exact Finset.sum_congr rfl hj

private def weightedTensor {J : Type} {V : InnerSpace} {n : ℕ}
    (s : Finset J) (w : J → ℂ) (f : J → Fin n → InnerSpace.E V) : InnerSpace.E (tensorPower V n) :=
  ∑ j ∈ s, w j • tensorPoint n (f j)

private theorem weightedTensor_inner {J : Type} {V : InnerSpace} {n : ℕ}
    (s : Finset J) (w : J → ℂ) (u v : J → Fin n → InnerSpace.E V)
    (f g : J → Fin n → Amp)
    (hf : ∀ j l i, MemLp (fun k => f j l k i) 2 volume)
    (hg : ∀ j l i, MemLp (fun k => g j l k i) 2 volume)
    (h : ∀ p q l, pairAmp (f p l) (g q l) = ⟪u p l, v q l⟫_ℂ) :
    ⟪weightedWave s w f hf, weightedWave s w g hg⟫_ℂ =
      ⟪weightedTensor s w u, weightedTensor s w v⟫_ℂ := by
  simp only [weightedWave, weightedTensor, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    orderedWave_inner, tensorPoint_inner, h]

private theorem weightedTensor_map {J : Type} {V W : InnerSpace} {n : ℕ} (s : Finset J)
    (w : J → ℂ) (f : J → Fin n → InnerSpace.E V) (U : InnerSpace.E V →L[ℂ] (InnerSpace.E W)) :
    tensorMap U n (weightedTensor s w f) = weightedTensor s w (fun j l => U (f j l)) := by
  simp only [weightedTensor, map_sum, map_smul, tensorMap_point, Function.comp_def]

private theorem orderedWave_interior {n : ℕ} (r : ℝ) (u : Fin n → ComponentSpace Component) :
    mask (interior_measurable r n)
      (orderedWave (positionAmp ∘ u) (fun j i => Lp.memLp (u j i))) =
    orderedWave (fun j => positionAmp (oneInterior r (u j)))
      (fun j i => Lp.memLp (oneInterior r (u j) i)) := by
  let v := orderedWave (positionAmp ∘ u) (fun j i => Lp.memLp (u j i))
  have hLeg (j : Fin n) (i : Component) :
      (fun k : Shell n => oneInterior r (u j) i (k j)) =ᵐ[volume] fun k =>
        {y : Space3 | ‖y‖ < r}.indicator (u j i) (k j) := by
    have H : ∀ᵐ k : Shell n ∂volume, _ :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae
        (interior_ae r (u j i))
    exact H.mono fun k hk => by simpa only [oneInterior_apply] using hk
  apply ambient_eq
  let P := productSector (positionAmp ∘ u)
  let Q := productSector (fun j => positionAmp (oneInterior r (u j)))
  have hv : sectorRep v =ᵐ[volume] P := ambientWave_rep _ _
  change sectorRep (mask (interior_measurable r n) v) =ᵐ[volume]
    sectorRep (ambientWave Q _)
  filter_upwards [mask_ae (interior_measurable r n) v, hv, ambientWave_rep Q _,
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hLeg j)] with k hm hv hw hLeg
  rw [hw]
  funext σ
  have hh := congrArg (fun a : EuclideanSpace ℂ (Spins n) => a σ) hm
  change (mask (interior_measurable r n) v k) σ = _ at hh
  change (mask (interior_measurable r n) v k) σ = _
  rw [hh]
  by_cases h : k ∈ interior r n
  · rw [indicator_of_mem h]
    change sectorRep v k σ = _
    rw [hv]
    simp only [P, Q, productSector, Function.comp_apply, positionAmp]
    exact Finset.prod_congr rfl fun j _ => by
      rw [hLeg j (σ j), indicator_of_mem (show k j ∈ {y : Space3 | ‖y‖ < r} from h j)]
  · rw [indicator_of_notMem h]
    change 0 = _
    simp only [interior, mem_ofPred_eq, not_forall] at h
    obtain ⟨j, hj⟩ := h
    symm
    change productSector (fun j => positionAmp (oneInterior r (u j))) k σ = 0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    change oneInterior r (u j) (σ j) (k j) = 0
    rw [hLeg j (σ j),
      indicator_of_notMem (show k j ∉ {y : Space3 | ‖y‖ < r} from hj)]

private theorem exterior_eq_sub (r : ℝ) (n : ℕ) (u : PositionSector n) :
    exterior r n u = u - mask (interior_measurable r n) u := by
  apply Lp.ext
  filter_upwards [mask_ae (interior_measurable r n).compl u, mask_ae (interior_measurable r n) u,
    Lp.coeFn_sub u (mask (interior_measurable r n) u)] with k h₁ h₂ h₃
  change mask (interior_measurable r n).compl u k = _
  rw [h₁, h₃, Pi.sub_apply, h₂]
  by_cases h : k ∈ interior r n <;> simp [h]

private theorem weightedPosition_sub_norm {J : Type} {n : ℕ}
    (s : Finset J) (w : J → ℂ) (u v : J → Fin n → ComponentSpace Component) :
    ‖weightedWave s w (fun j l => positionAmp (u j l)) (fun j l i => Lp.memLp (u j l i)) -
        weightedWave s w (fun j l => positionAmp (v j l)) (fun j l i => Lp.memLp (v j l i))‖ =
      ‖weightedTensor (V := positionSpace) s w u - weightedTensor (V := positionSpace) s w v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  have h (f g : J → Fin n → ComponentSpace Component) :=
    weightedTensor_inner (V := positionSpace) s w f g (fun j l => positionAmp (f j l))
      (fun j l => positionAmp (g j l)) (fun j l i => Lp.memLp (f j l i))
      (fun j l i => Lp.memLp (g j l i)) (fun _ _ _ => positionAmp_pair _ _)
  rw [h u u, h v v, h u v]

private theorem weight_exterior_norm {J : Type} {n : ℕ} (r : ℝ) (s : Finset J)
    (w : J → ℂ) (v : J → Fin n → ComponentSpace Component) :
    ‖exterior r n (weightedWave s w (fun j l => positionAmp (v j l))
      (fun j l i => Lp.memLp (v j l i)))‖ =
      ‖weightedTensor (V := positionSpace) s w v -
        weightedTensor (V := positionSpace) s w (fun j l => oneInterior r (v j l))‖ := by
  rw [exterior_eq_sub]
  conv_lhs =>
    rw [show mask (interior_measurable r n)
        (weightedWave s w (fun j l => positionAmp (v j l)) (fun j l i => Lp.memLp (v j l i))) =
      weightedWave s w (fun j l => positionAmp (oneInterior r (v j l)))
        (fun j l i => Lp.memLp (oneInterior r (v j l) i)) from by
          simp only [weightedWave, map_sum, map_smul, ← Function.comp_def, orderedWave_interior]]
  exact weightedPosition_sub_norm s w _ _

private theorem weight_exterior_bound {J : Type} {V : InnerSpace} {n : ℕ}
    (r : ℝ) (s : Finset J) (w : J → ℂ) (v : J → Fin n → InnerSpace.E V)
    (U : InnerSpace.E V →ₗᵢ[ℂ] (ComponentSpace Component)) :
    ‖exterior r n (weightedWave s w (fun j l => positionAmp (U (v j l)))
      (fun j l i => Lp.memLp (U (v j l) i)))‖ ≤
      (n : ℝ) * ‖(oneExterior r).comp U.toContinuousLinearMap‖ * ‖weightedTensor s w v‖ := by
  let F := U.toContinuousLinearMap
  let G := (oneInterior r).comp F
  have hG : ‖G‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (oneInterior_norm r) U.norm_toContinuousLinearMap_le
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hDiff : F - G = (oneExterior r).comp F := by
    apply ContinuousLinearMap.ext
    intro a
    change F a - (F a - oneExterior r (F a)) = _
    abel
  rw [weight_exterior_norm]
  have hF := weightedTensor_map (W := positionSpace) s w v F
  have hG' := weightedTensor_map (W := positionSpace) s w v G
  change ‖weightedTensor (V := positionSpace) s w (fun j l => F (v j l)) -
    weightedTensor (V := positionSpace) s w (fun j l => G (v j l))‖ ≤ _
  rw [← hF, ← hG']
  let D := tensorMap (V := V) (W := positionSpace) F n -
    tensorMap (V := V) (W := positionSpace) G n
  change ‖D (weightedTensor s w v)‖ ≤ _
  refine (D.le_opNorm _).trans ?_
  rw [← hDiff]
  exact mul_le_mul_of_nonneg_right
    (tensorMap_sub_norm (V := V) (W := positionSpace) U.norm_toContinuousLinearMap_le hG n)
    (norm_nonneg _)


private theorem list_length {κ : Type} (a : κ →₀ ℕ) :
    (occupationList a).length = a.sum (fun _ m => m) := by
  rw [occupationList, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

private def word {κ : Type} (a : κ →₀ ℕ) {n : ℕ} (h : a.sum (fun _ m => m) = n)
    (π : Equiv.Perm (Fin n)) (l : Fin n) : κ :=
  (occupationList a).get ((finCongr ((list_length a).trans h)).symm (π.symm l))

private def occupationScale {κ : Type} (a : κ →₀ ℕ) (n : ℕ) : ℂ :=
  occupationNormalization a / (n.factorial : ℂ)

private theorem coherent_column {H : Hilbert} (S : Sectors H) {κ : Type} [DecidableEq κ]
    (e : κ → Amp) (he : ∀ j, Amplitude (e j))
    (ho : ∀ j k, pairAmp (e j) (e k) = if j = k then 1 else 0)
    (a : κ →₀ ℕ) {n : ℕ} (hl : (occupationList a).length = n) :
    S.wave n (visitOccupationVector S e he ho a) =ᵐ[volume] occupationScale a n •
      ∑ π : Equiv.Perm (Fin n), productSector (e ∘ word a ((list_length a).symm.trans hl) π) := by
  subst n
  refine (occupationWave_representatives S e he ho a).1.trans (ae_of_all _ fun k => ?_)
  funext σ
  simp only [occupationWave, occupationScale, Pi.smul_apply, smul_eq_mul, symmetrize,
    Finset.sum_apply, mul_div_assoc', div_mul_eq_mul_div]
  congr 2
  exact Finset.sum_congr rfl fun π _ =>
    permuted_product (e ∘ (occupationList a).get) π k σ

private def wordSum {ι κ : Type} {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (a : ι → κ →₀ ℕ) (h : ∀ j, (a j).sum (fun _ m => m) = n)
    (e : κ → Amp) (he : ∀ j i, MemLp (fun k => e j k i) 2 volume) : AmbientSector n :=
  weightedWave (s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun j => w j.1 * occupationScale (a j.1) n)
    (fun j l => e (word (a j.1) (h j.1) j.2 l)) (fun _ _ => he _)

/-- The coherent position wave in the physical chart is the same normalized occupation
sum with each one-particle amplitude replaced by its chart position read. -/
def positionWave {ι κ : Type} {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (a : ι → κ →₀ ℕ) (h : ∀ j, (a j).sum (fun _ m => m) = n)
    (u : κ → ComponentSpace Component) : PositionSector n :=
  wordSum s w a h (positionAmp ∘ u) (fun j i => Lp.memLp (u j i))

private theorem coherent_wave {H : Hilbert} (S : Sectors H) {ι κ : Type} [DecidableEq κ]
    {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (a : ι → κ →₀ ℕ) (h : ∀ j, (a j).sum (fun _ m => m) = n)
    (e : κ → Amp) (he : ∀ j, Amplitude (e j))
    (ho : ∀ j k, pairAmp (e j) (e k) = if j = k then 1 else 0) :
    S.wave n (∑ j ∈ s, w j • visitOccupationVector S e he ho (a j)) =ᵐ[volume]
      sectorRep (wordSum s w a h e (fun j => (he j).1)) := by
  let v j := visitOccupationVector S e he ho (a j)
  have hCol (j : ι) :
      S.wave n (v j) =ᵐ[volume] occupationScale (a j) n •
        ∑ π : Equiv.Perm (Fin n), productSector (e ∘ word (a j) (h j) π) :=
    coherent_column S e he ho (a j) ((list_length (a j)).trans (h j))
  have hScale (j : ι) := (S.wave_smul n (w j) (v j)).trans ((hCol j).const_smul (w j))
  filter_upwards [QG.Scalar.Fields.wave_sum S s (fun j => w j • v j) n,
    (Finset.eventually_all s).mpr fun j _ => hScale j,
    weightedWave_rep (s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun j => w j.1 * occupationScale (a j.1) n)
      (fun j l => e (word (a j.1) (h j.1) j.2 l)) (fun j l => (he _).1)] with k h₁ h₂ h₃
  rw [h₁, wordSum, h₃, Finset.sum_product]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h₂ j hj]
  simp only [Pi.smul_apply, Finset.smul_sum, Finset.sum_apply, smul_smul, Function.comp_def]

private theorem coherent_other {H : Hilbert} (S : Sectors H) {ι κ : Type} [DecidableEq κ]
    {n m : ℕ} (hm : m ≠ n) (s : Finset ι) (w : ι → ℂ)
    (a : ι → κ →₀ ℕ) (h : ∀ j, (a j).sum (fun _ m => m) = n)
    (e : κ → Amp) (he : ∀ j, Amplitude (e j))
    (ho : ∀ j k, pairAmp (e j) (e k) = if j = k then 1 else 0) :
    S.wave m (∑ j ∈ s, w j • visitOccupationVector S e he ho (a j)) =ᵐ[volume] 0 := by
  let v j := visitOccupationVector S e he ho (a j)
  have hw (j : ι) : S.wave m (v j) =ᵐ[volume] 0 :=
    (occupationWave_representatives S e he ho (a j)).2 m
      (by rwa [list_length, h j])
  have hCol (j : ι) : S.wave m (w j • v j) =ᵐ[volume] 0 :=
    (S.wave_smul m (w j) (v j)).trans (by simpa only [smul_zero] using (hw j).const_smul (w j))
  filter_upwards [QG.Scalar.Fields.wave_sum S s (fun j => w j • v j) m,
    (Finset.eventually_all s).mpr fun j _ => hCol j] with k h₁ h₂
  rw [h₁]
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j hj => h₂ j hj

private theorem coherent_norm {H : Hilbert} (S : Sectors H) {ι κ : Type} [DecidableEq κ]
    {n : ℕ} (s : Finset ι) (w : ι → ℂ) (a : ι → κ →₀ ℕ)
    (h : ∀ j, (a j).sum (fun _ m => m) = n)
    (e : κ → Amp) (he : ∀ j, Amplitude (e j))
    (ho : ∀ j k, pairAmp (e j) (e k) = if j = k then 1 else 0) :
    ‖∑ j ∈ s, w j • visitOccupationVector S e he ho (a j)‖ =
      ‖wordSum s w a h e (fun j => (he j).1)‖ := by
  let v := ∑ j ∈ s, w j • visitOccupationVector S e he ho (a j)
  change ‖v‖ = _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [← (S.inner v v).tsum_eq, tsum_eq_single n, ← sectorInner_rep,
    sectorInner_congr (coherent_wave S s w a h e he ho) (coherent_wave S s w a h e he ho)]
  intro m hm
  rw [sectorInner_congr (coherent_other S hm s w a h e he ho) EventuallyEq.rfl]
  simp [sectorInner]


private abbrev physicalSource (a : ℝ) (u : screened) : Amp :=
  physicalAmp a (u : ComponentSpace Component)

private abbrev ScreenWord (n : ℕ) := Fin n → screened

private def momentumSynthesis {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ScreenWord n →₀ ℂ) →ₗ[ℂ] AmbientSector n :=
  Finsupp.linearCombination ℂ fun u =>
    orderedWave (fun l => physicalSource a (u l)) (fun l => (physicalAmp_valid ha (u l)).1)

private def positionSynthesis (n : ℕ) : (ScreenWord n →₀ ℂ) →ₗ[ℂ] PositionSector n :=
  Finsupp.linearCombination ℂ fun u =>
    orderedWave (fun l => positionAmp (u l)) (fun l i => Lp.memLp ((u l : ComponentSpace Component) i))

private theorem synth_norm {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ScreenWord n →₀ ℂ) :
    ‖positionSynthesis n z‖ = ‖momentumSynthesis ha n z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), positionSynthesis, momentumSynthesis,
    Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, orderedWave_inner, positionAmp_pair, physicalAmp_pair ha]

private def momentumClosure {a : ℝ} (ha : 0 < a) (n : ℕ) : Submodule ℂ (AmbientSector n) :=
  (LinearMap.range (momentumSynthesis ha n)).topologicalClosure

private instance {a : ℝ} (ha : 0 < a) (n : ℕ) : CompleteSpace (momentumClosure ha n) :=
  (LinearMap.range (momentumSynthesis ha n)).isClosed_topologicalClosure.completeSpace_coe

private def momentumInclusion {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ScreenWord n →₀ ℂ) →ₗ[ℂ] momentumClosure ha n :=
  (momentumSynthesis ha n).codRestrict _ fun w =>
    (LinearMap.range (momentumSynthesis ha n)).le_topologicalClosure (LinearMap.mem_range_self _ w)

private theorem momentumInclusion_dense {a : ℝ} (ha : 0 < a) (n : ℕ) :
    DenseRange (momentumInclusion ha n) := by
  intro w
  rw [closure_subtype]
  change (w : AmbientSector n) ∈ closure (Subtype.val '' Set.range (momentumInclusion ha n))
  rw [← Set.range_comp]
  exact w.property

private def chartIsometry {a : ℝ} (ha : 0 < a) (n : ℕ) :
    momentumClosure ha n →ₗᵢ[ℂ] PositionSector n :=
  (positionSynthesis n).extendOfIsometry (momentumInclusion_dense ha n) fun z => synth_norm ha n z

/-- Contractive physical chart on the ordered momentum space. On the closed span of products
of screened one-particle amplitudes this is the tensor of the inverse Fourier chart, with each
leg in the same physical scale. -/
def chart {a : ℝ} (ha : 0 < a) (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  (chartIsometry ha n).toContinuousLinearMap.comp (momentumClosure ha n).orthogonalProjectionOnto

theorem chart_norm {a : ℝ} (ha : 0 < a) (n : ℕ) : ‖chart ha n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖chartIsometry ha n ((momentumClosure ha n).orthogonalProjectionOnto v)‖ ≤ 1 * ‖v‖
  rw [(chartIsometry ha n).norm_map, one_mul]
  exact (momentumClosure ha n).norm_orthogonalProjectionOnto_apply_le v

private theorem chart_synthesis {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ScreenWord n →₀ ℂ) :
    chart ha n (momentumSynthesis ha n z) = positionSynthesis n z := by
  change chartIsometry ha n ((momentumClosure ha n).orthogonalProjectionOnto
    (↑(momentumInclusion ha n z) : PositionSector n)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfIsometry_eq (positionSynthesis n) (momentumInclusion_dense ha n)
    (fun z => synth_norm ha n z) z

private theorem chart_word {a : ℝ} (ha : 0 < a) {n : ℕ} (u : ScreenWord n) :
    chart ha n (orderedWave (fun j => physicalSource a (u j))
      (fun j => (physicalAmp_valid ha (u j)).1)) =
    orderedWave (fun j => positionAmp (u j))
      (fun j i => Lp.memLp ((u j : ComponentSpace Component) i)) := by
  simpa only [momentumSynthesis, positionSynthesis, Finsupp.linearCombination_single, one_smul]
    using chart_synthesis ha n (Finsupp.single u 1)

private def momentumSector {H : Hilbert} (S : Sectors H) (n : ℕ) : H.E →L[ℂ] PositionSector n := by
  let pack (v : H.E) := ambientWave (S.wave n v) (S.valid n v).1
  have hp (v : H.E) : sectorRep (pack v) =ᵐ[volume] S.wave n v := ambientWave_rep _ _
  let M : H.E →ₗ[ℂ] PositionSector n :=
    { toFun := pack
      map_add' := by
        intro v w
        apply ambient_eq
        filter_upwards [hp (v + w), S.wave_add n v w, hp v, hp w,
          Lp.coeFn_add (pack v) (pack w)] with k h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₂]
        symm
        calc
          sectorRep (pack v + pack w) k = sectorRep (pack v) k + sectorRep (pack w) k :=
            congrArg WithLp.ofLp h₅
          _ = _ := by rw [h₃, h₄]; rfl
      map_smul' := by
        intro z v
        apply ambient_eq
        filter_upwards [hp (z • v), S.wave_smul n z v, hp v, Lp.coeFn_smul z (pack v)]
          with k h₁ h₂ h₃ h₄
        rw [h₁, h₂]
        symm
        calc
          sectorRep (z • pack v) k = z • sectorRep (pack v) k := congrArg WithLp.ofLp h₄
          _ = _ := by rw [h₃]; rfl }
  refine M.mkContinuous 1 fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hM (m : ℕ) :
      sectorInner (S.wave m v) (S.wave m v) =
        ⟪ambientWave (S.wave m v) (S.valid m v).1, ambientWave (S.wave m v) (S.valid m v).1⟫_ℂ := by
    rw [← sectorInner_rep, sectorInner_congr (ambientWave_rep _ _) (ambientWave_rep _ _)]
  change RCLike.re (⟪ambientWave (S.wave n v) (S.valid n v).1,
    ambientWave (S.wave n v) (S.valid n v).1⟫_ℂ) ≤ _
  rw [← hM]
  have hsum := RCLike.hasSum_re ℂ (S.inner v v)
  exact le_hasSum hsum n fun m _ => by
    rw [hM, ← norm_sq_eq_re_inner]
    positivity

private theorem momentumSector_norm {H : Hilbert} (S : Sectors H) (n : ℕ) :
    ‖momentumSector S n‖ ≤ 1 := by
  unfold momentumSector
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Read the actual fixed-degree Fock component in the common position chart. -/
def read {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    x.H.E →L[ℂ] PositionSector n :=
  (chart ha n).comp (momentumSector (visitSectors x) n)

/-- The continuous physical test of the original Fock component with at least one exterior leg. -/
def test {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a) (r : ℝ) (n : ℕ) :
    x.H.E →L[ℂ] PositionSector n :=
  (exterior r n).comp (read x ha n)

theorem read_norm {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ‖read x ha n‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (chart_norm ha n) (momentumSector_norm (visitSectors x) n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem test_norm {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a) (r : ℝ) (n : ℕ) :
    ‖test x ha r n‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (exterior_norm r n) (read_norm x ha n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Exact chart read of an arbitrary coherent sum of physical occupations of degree `n`. -/
theorem read_coherent {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {ι κ : Type} [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → screened)
    (ho : ∀ j k, pairAmp (physicalSource a (u j)) (physicalSource a (u k)) = if j = k then 1 else 0) :
    read x ha n (∑ j ∈ s, w j • visitOccupationVector (visitSectors x)
      (physicalSource a ∘ u) (fun i => physicalAmp_valid ha (u i)) ho (occ j)) =
      positionWave s w occ h (fun j => u j) := by
  let S := visitSectors x
  let e := physicalSource a ∘ u
  let he (i : κ) := physicalAmp_valid ha (u i)
  let v := ∑ j ∈ s, w j • visitOccupationVector S e he ho (occ j)
  have hw : momentumSector S n v = wordSum s w occ h e (fun i => (he i).1) :=
    ambient_eq ((ambientWave_rep (S.wave n v) (S.valid n v).1).trans
      (coherent_wave S s w occ h e he ho))
  change chart ha n (momentumSector S n v) = _
  rw [hw]
  simp only [wordSum, positionWave, weightedWave, map_sum, map_smul, e, Function.comp_apply,
    chart_word ha]

private theorem bound_coherent {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {ι κ : Type} [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n)
    {V : InnerSpace} (U : InnerSpace.E V →ₗᵢ[ℂ] screened) (mode : κ → InnerSpace.E V)
    (ho : ∀ j k, pairAmp (physicalSource a (U (mode j))) (physicalSource a (U (mode k))) =
      if j = k then 1 else 0) (r : ℝ) :
    let v := ∑ j ∈ s, w j • visitOccupationVector (visitSectors x)
      (physicalSource a ∘ U ∘ mode) (fun i => physicalAmp_valid ha (U (mode i))) ho (occ j)
    let J : InnerSpace.E V →ₗᵢ[ℂ] (ComponentSpace Component) :=
      screened.subtypeₗᵢ.comp U
    ‖test x ha r n v‖ ≤ (n : ℝ) * ‖(oneExterior r).comp J.toContinuousLinearMap‖ * ‖v‖ := by
  dsimp only
  let S := visitSectors x
  let u := U ∘ mode
  let e := physicalSource a ∘ u
  let he (i : κ) := physicalAmp_valid ha (u i)
  let J := screened.subtypeₗᵢ.comp U
  let v := ∑ j ∈ s, w j • visitOccupationVector S e he ho (occ j)
  let s' := s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let w' (j : ι × Equiv.Perm (Fin n)) := w j.1 * occupationScale (occ j.1) n
  let f (j : ι × Equiv.Perm (Fin n)) (l : Fin n) := mode (word (occ j.1) (h j.1) j.2 l)
  change ‖exterior r n (read x ha n v)‖ ≤ (n : ℝ) * ‖(oneExterior r).comp J.toContinuousLinearMap‖ * ‖v‖
  rw [read_coherent x ha s w occ h u ho, coherent_norm S s w occ h e he ho]
  have hnorm : ‖wordSum s w occ h e (fun j => (he j).1)‖ = ‖weightedTensor s' w' f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), wordSum]
    exact congrArg (RCLike.re : ℂ → ℝ) (weightedTensor_inner (V := V) s' w' f f
      (fun j l => physicalSource a (U (f j l))) (fun j l => physicalSource a (U (f j l)))
      (fun j l => (physicalAmp_valid ha (U (f j l))).1)
      (fun j l => (physicalAmp_valid ha (U (f j l))).1) (fun p q l =>
        (physicalAmp_pair ha (U (f p l)) (U (f q l))).trans (U.inner_map_map _ _)))
  rw [hnorm]
  exact weight_exterior_bound r s' w' f J

open QG.Spectral (translations translations_time translations_spectral)
open QG.Recognition (charBB eqByTotal)
open PressureFillingNeutralSpectral (translation rotation spatial)
open PressureFillingPhysicalMotion (screenedMotion embed_translation embed_rotation)
open PressureFillingPhysicalBalanced (motionAmp motionAmp_valid motionAmp_pair occupation_single_eq)
open private motion_coherent occupation_single_wave from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBalanced
open private actualSectors charges_bounded_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private oneShell_preserving from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle

/-- The installed physical orbit, with actual free time `T` and dimensionless offset
`q.2`. In the chart of length `a` its time is `T/a` and its translation in position
coordinates uses `-(c.length/a) • q.2`. -/
def orbit {c : Constants} (x : Realized c) (T : ℝ) (q : VacancySO3 × Space3) :
    Unitary x.H x.H :=
  ((translations x.F.charge c.hbar (-T, 0)).trans (translation x q.2)).trans (rotation x q.1)

theorem orbit_apply {c : Constants} (x : Realized c) (T : ℝ) (q : VacancySO3 × Space3)
    (v : x.H.E) :
    orbit x T q v = rotation x q.1 (translation x q.2 (x.F.free T v)) := by
  simp only [orbit, LinearIsometryEquiv.trans_apply, translations_time]

private def orbitScreen {c : Constants} (a T : ℝ) (q : VacancySO3 × Space3)
    (u : screened) : screened :=
  screenedMotion (spatial q.1) 0
    (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) (-(c.length / a) • q.2)
      (screenedFlight (T / a) u))

private theorem orbitScreen_embed {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) (u : screened) :
    embed x ha (orbitScreen (c := c) a T q u) = orbit x T q (embed x ha u) := by
  rw [orbitScreen, embed_rotation, embed_translation, embed_flight x ha hh, orbit_apply,
    mul_div_cancel₀ T ha.ne']

private def orbitScreenIso {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) : screened →ₗᵢ[ℂ] screened where
  toFun := orbitScreen (c := c) a T q
  map_add' u v := (embed x ha).injective (by simp only [orbitScreen_embed x ha hh, map_add])
  map_smul' z u := (embed x ha).injective (by simp only [orbitScreen_embed x ha hh, map_smul,
    RingHom.id_apply])
  norm_map' u := by
    change ‖orbitScreen (c := c) a T q u‖ = ‖u‖
    rw [← (embed x ha).norm_map, orbitScreen_embed x ha hh,
      LinearIsometryEquiv.norm_map, (embed x ha).norm_map]

private theorem free_pair (T : ℝ) (f g : Amp) :
    pairAmp (freeFlight T f) (freeFlight T g) = pairAmp f g := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  let phase := Complex.exp (-Complex.I * (T * ‖k‖ : ℝ))
  have hp : starRingEnd ℂ phase * phase = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
    simp [phase, Complex.norm_exp, Complex.mul_re]
  change (starRingEnd ℂ) (phase * f k i) * (phase * g k i) = _
  rw [map_mul, mul_assoc, mul_left_comm ((starRingEnd ℂ) (f k i)), ← mul_assoc, hp, one_mul]

private def ampOrbit (c : Constants) (T : ℝ) (q : VacancySO3 × Space3) (f : Amp) : Amp :=
  motionAmp c q (freeFlight T f)

private theorem ampOrbit_valid {c : Constants} (T : ℝ) (q : VacancySO3 × Space3)
    {f : Amp} (hf : Amplitude f) : Amplitude (ampOrbit c T q f) :=
  motionAmp_valid q (freeFlight_valid T hf)

private theorem ampOrbit_pair {c : Constants} (T : ℝ) (q : VacancySO3 × Space3)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (ampOrbit c T q f) (ampOrbit c T q g) = pairAmp f g :=
  (motionAmp_pair q (freeFlight_valid T hf) (freeFlight_valid T hg)).trans (free_pair T f g)

private theorem orbit_coherent {c : Constants} (x : Realized c) (hh : 0 < c.hbar) (T : ℝ)
    (q : VacancySO3 × Space3) {f : Amp} (hf : Amplitude f) :
    orbit x T q ((visitSectors x).expVec f) =
      (visitSectors x).expVec (ampOrbit c T q f) := by
  have hF (v : x.H.E) : x.F.free T v = ((actualSectors x).fock c.hbar).free T v := by
    rw [← translations_time, ← translations_time, translations_spectral, translations_spectral,
      charges_bounded_eq x (charBB c.hbar (-T, 0))]
  rw [orbit_apply, hF]
  change rotation x q.1 (translation x q.2
    (((actualSectors x).fock c.hbar).free T ((actualSectors x).expVec f))) = _
  rw [(actualSectors x).onFreeFlight hh T hf]
  exact motion_coherent x q (freeFlight_valid T hf)

private theorem orbit_occupation {c : Constants} (x : Realized c) (hh : 0 < c.hbar) (T : ℝ)
    (q : VacancySO3 × Space3) {κ : Type} [DecidableEq κ]
    (e : κ → Amp) (he : ∀ j, Amplitude (e j))
    (ho : ∀ j k, pairAmp (e j) (e k) = if j = k then 1 else 0) (m : κ →₀ ℕ) :
    orbit x T q (visitOccupationVector (visitSectors x) e he ho m) =
      visitOccupationVector (visitSectors x) (ampOrbit c T q ∘ e)
        (fun i => ampOrbit_valid (c := c) T q (he i))
        (fun i j => (ampOrbit_pair (c := c) T q (he i) (he j)).trans (ho i j)) m := by
  let S := visitSectors x
  let U := orbit x T q
  let f := ampOrbit c T q ∘ e
  let hf (i : κ) := ampOrbit_valid (c := c) T q (he i)
  let hfo (i j : κ) := (ampOrbit_pair (c := c) T q (he i) (he j)).trans (ho i j)
  let v := visitOccupationVector S e he ho m
  let w := visitOccupationVector S f hf hfo m
  change U v = w
  suffices h : v = U.symm w by rw [h, U.apply_symm_apply]
  apply eqByTotal S.total
  rintro ⟨b, hb⟩
  change ⟪S.expVec b, v⟫_ℂ = ⟪S.expVec b, U.symm w⟫_ℂ
  rw [← U.inner_map_map (S.expVec b) (U.symm w), U.apply_symm_apply]
  change ⟪S.expVec b, v⟫_ℂ = ⟪orbit x T q (S.expVec b), w⟫_ℂ
  rw [orbit_coherent x hh T q hb, visitOccupationVector_coherent S e he ho b hb,
    visitOccupationVector_coherent S f hf hfo (ampOrbit c T q b) (ampOrbit_valid (c := c) T q hb)]
  congr 2
  funext i
  exact (ampOrbit_pair (c := c) T q (he i) hb).symm

private theorem occupation_congr {H : Hilbert} (S : Sectors H) {κ : Type} [DecidableEq κ]
    (e f : κ → Amp) (he : ∀ i, Amplitude (e i)) (hf : ∀ i, Amplitude (f i))
    (hoe : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hof : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0)
    (h : ∀ i, e i =ᵐ[volume] f i) (m : κ →₀ ℕ) :
    visitOccupationVector S e he hoe m = visitOccupationVector S f hf hof m := by
  apply eqByTotal S.total
  rintro ⟨g, hg⟩
  change ⟪S.expVec g, visitOccupationVector S e he hoe m⟫_ℂ =
    ⟪S.expVec g, visitOccupationVector S f hf hof m⟫_ℂ
  rw [visitOccupationVector_coherent S e he hoe g hg, visitOccupationVector_coherent S f hf hof g hg]
  congr 2
  funext i
  exact integral_congr_ae ((h i).mono fun _ hk => by dsimp only; rw [hk])

private theorem orbitScreen_amplitude {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) (u : screened) (hu : ‖u‖ = 1) :
    ampOrbit c T q (physicalSource a u) =ᵐ[volume]
      physicalSource a (orbitScreen (c := c) a T q u) := by
  let e : Unit → Amp := fun _ => physicalSource a u
  have he (_ : Unit) := physicalAmp_valid ha u
  have ho (i j : Unit) : pairAmp (e i) (e j) = if i = j then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i j)]
    change pairAmp (physicalSource a u) (physicalSource a u) = 1
    rw [physicalAmp_pair ha]
    change ⟪u, u⟫_ℂ = 1
    calc
      _ = (‖u‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
      _ = 1 := by rw [hu]; norm_num
  let d := Finsupp.single () 1
  have hin : visitOccupationVector (visitSectors x) e he ho d = embed x ha u :=
    occupation_single_eq x e he ho () (embed x ha u)
      ((embed_wave x ha u).mono fun k hk => hk.trans (by
        funext i
        change physicalSource a u (k 0) (i 0) = ∏ j : Fin 1, physicalSource a u (k j) (i j)
        rw [Fin.prod_univ_one]))
      (fun _ hm => embed_other x ha u hm)
  have hmove := orbit_occupation x hh T q e he ho d
  rw [hin, ← orbitScreen_embed x ha hh] at hmove
  have hw := (occupation_single_wave x (ampOrbit c T q ∘ e)
    (fun i => ampOrbit_valid (c := c) T q (he i))
    (fun i j => (ampOrbit_pair (c := c) T q (he i) (he j)).trans (ho i j)) ()).1
  rw [← hmove] at hw
  have hAt := (embed_wave x ha (orbitScreen (c := c) a T q u)).symm.trans hw
  filter_upwards [oneShell_preserving.quasiMeasurePreserving.ae hAt] with k hk
  funext i
  simpa only [productSector, Fin.prod_univ_one, Function.comp_apply, e] using
    (congrFun hk (fun _ : Fin 1 => i)).symm


/-- Occupation columns of the screened one-particle bank in the original Fock space. -/
def column {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) (m : κ →₀ ℕ) : x.H.E :=
  visitOccupationVector (visitSectors x)
    (fun i => physicalSource a (W (EuclideanSpace.basisFun κ ℂ i)))
    (fun i => physicalAmp_valid ha (W (EuclideanSpace.basisFun κ ℂ i)))
    (fun i j => by
      exact (physicalAmp_pair ha _ _).trans ((W.inner_map_map _ _).trans
        ((orthonormal_iff_ite.mp (EuclideanSpace.basisFun κ ℂ).orthonormal) i j))) m

/-- From an isometric polarized pair whose vectors have screened chart representations,
recover the isometry into the same screened chart. -/
def liftScreened {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : V →ₗᵢ[ℂ] x.H.E) (hW : ∀ u, ∃ p, W u = embed x ha p) :
    V →ₗᵢ[ℂ] screened where
  toFun u := (hW u).choose
  map_add' u v := (embed x ha).injective (by
    change embed x ha (hW (u + v)).choose = embed x ha ((hW u).choose + (hW v).choose)
    calc
      _ = W (u + v) := (hW (u + v)).choose_spec.symm
      _ = W u + W v := map_add W u v
      _ = _ := (congrArg₂ (· + ·) (hW u).choose_spec (hW v).choose_spec).trans (map_add _ _ _).symm)
  map_smul' z u := (embed x ha).injective (by
    change embed x ha (hW (z • u)).choose = embed x ha (z • (hW u).choose)
    calc
      _ = W (z • u) := (hW (z • u)).choose_spec.symm
      _ = z • W u := map_smul W z u
      _ = _ := (congrArg (z • ·) (hW u).choose_spec).trans (map_smul _ _ _).symm)
  norm_map' u := by
    change ‖(hW u).choose‖ = ‖u‖
    rw [← (embed x ha).norm_map, ← (hW u).choose_spec, W.norm_map]

theorem embed_liftScreened {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : V →ₗᵢ[ℂ] x.H.E) (hW : ∀ u, ∃ p, W u = embed x ha p) (u : V) :
    embed x ha (liftScreened x ha W hW u) = W u := (hW u).choose_spec.symm

/-- Isometric one-particle synthesis of a finite orthonormal screened bank. -/
def screenedBank {κ : Type} [Fintype κ] (u : κ → screened) (h : Orthonormal ℂ u) :
    EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened := by
  let B := EuclideanSpace.basisFun κ ℂ
  let L := B.toBasis.constr ℂ u
  refine L.isometryOfOrthonormal (v := B.toBasis) B.orthonormal ?_
  change Orthonormal ℂ (L ∘ B.toBasis)
  have hL (i : κ) : L (B.toBasis i) = u i := Module.Basis.constr_basis B.toBasis ℂ _ i
  rwa [show L ∘ B.toBasis = u from funext hL]

@[simp] theorem screenedBank_basis {κ : Type} [Fintype κ] (u : κ → screened)
    (h : Orthonormal ℂ u) (i : κ) :
    screenedBank u h (EuclideanSpace.basisFun κ ℂ i) = u i := by
  change ((EuclideanSpace.basisFun κ ℂ).toBasis.constr ℂ u)
    ((EuclideanSpace.basisFun κ ℂ).toBasis i) = u i
  exact Module.Basis.constr_basis (EuclideanSpace.basisFun κ ℂ).toBasis ℂ u i

private theorem orbit_column {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3)
    {κ : Type} [Fintype κ] [DecidableEq κ] (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened)
    (m : κ →₀ ℕ) :
    orbit x T q (column x ha W m) = column x ha ((orbitScreenIso x ha hh T q).comp W) m := by
  let B := EuclideanSpace.basisFun κ ℂ
  let U := orbitScreenIso x ha hh T q
  have h (i : κ) : ‖W (B i)‖ = 1 := (W.norm_map _).trans (B.orthonormal.norm_eq_one i)
  unfold column
  rw [orbit_occupation x hh]
  exact occupation_congr (visitSectors x) _ _ _ _ _ _
    (fun i => orbitScreen_amplitude x ha hh T q (W (B i)) (h i)) m

/-- The actual orbit of each coherent occupation sum supplies exactly the position wave
formed using the orbit of the whole one-particle bank in the same chart. -/
theorem read_orbit_coherent {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3)
    {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) :
    read x ha n (orbit x T q (∑ j ∈ s, w j • column x ha W (occ j))) =
      positionWave s w occ hn (fun i => orbitScreen (c := c) a T q
        (W (EuclideanSpace.basisFun κ ℂ i))) := by
  have hv : orbit x T q (∑ j ∈ s, w j • column x ha W (occ j)) =
      ∑ j ∈ s, w j • column x ha ((orbitScreenIso x ha hh T q).comp W) (occ j) := by
    simp only [map_sum, map_smul, orbit_column x ha hh T q W]
  rw [hv]
  exact read_coherent x ha s w occ hn _ _

/-- In the body chart of length `A*c.length`, time `t` and offset `y` are the
dimensionless Fourier variables. The radius for the exterior test is in the same chart. -/
theorem read_orbit_comoving {c : Constants} (x : Realized c) {A : ℝ} (hA : 0 < A)
    (ha : 0 < A * c.length) (hh : 0 < c.hbar) (t : ℝ) (g : VacancySO3) (y : Space3)
    {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) :
    read x ha n (orbit x ((A * c.length) * t) (g, A • y)
      (∑ j ∈ s, w j • column x ha W (occ j))) =
      positionWave s w occ hn (fun i => screenedMotion (spatial g) 0
        (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) (-y)
          (screenedFlight t (W (EuclideanSpace.basisFun κ ℂ i))))) := by
  rw [read_orbit_coherent x ha hh _ _ s w occ hn W]
  have ht : A * c.length * t / (A * c.length) = t := by
    rw [mul_comm (A * c.length) t, mul_div_cancel_right₀ _ ha.ne']
  have hy : -(c.length / (A * c.length)) • (A • y) = -y := by
    rw [smul_smul]
    have h : -(c.length / (A * c.length)) * A = -1 := by
      field_simp [hA.ne', right_ne_zero_of_mul ha.ne']
    rw [h, neg_one_smul]
  simp only [orbitScreen, ht, hy]

/-- The same full-bank one-particle component estimate bounds every coherent input in
the original degree, at cost degree times the square root of the fixed spin multiplicity. -/
theorem test_orbit_coherent {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) (r : ℝ)
    {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) {ε : ℝ} (hε : 0 ≤ ε)
    (hOne : ∀ u i, ‖exteriorProjection r (spatialRead x a (orbit x T q (embed x ha (W u))) i)‖
      ≤ ε * ‖u‖) :
    let v := ∑ j ∈ s, w j • column x ha W (occ j)
    ‖test x ha r n (orbit x T q v)‖ ≤
      ((n : ℝ) * Real.sqrt (Fintype.card Component : ℝ) * ε) * ‖v‖ := by
  let U := (orbitScreenIso x ha hh T q).comp W
  let J := screened.subtypeₗᵢ.comp U
  let v := ∑ j ∈ s, w j • column x ha W (occ j)
  have hRead (u : EuclideanSpace ℂ κ) (i : Component) :
      spatialRead x a (orbit x T q (embed x ha (W u))) i = J u i := by
    rw [← orbitScreen_embed x ha hh, spatialRead_embed]
    rfl
  have hNorm := oneExterior_bound r J.toContinuousLinearMap hε
    (by simpa only [hRead, LinearIsometry.coe_toContinuousLinearMap] using hOne)
  have hV : orbit x T q v = ∑ j ∈ s, w j • column x ha U (occ j) := by
    simp only [v, map_sum, map_smul, orbit_column x ha hh T q W, U]
  have h := bound_coherent x ha s w occ hn (V := coefficientSpace κ) U
    (EuclideanSpace.basisFun κ ℂ) (fun i j => by
      exact (physicalAmp_pair ha _ _).trans ((U.inner_map_map _ _).trans
        ((orthonormal_iff_ite.mp (EuclideanSpace.basisFun κ ℂ).orthonormal) i j))) r
  change ‖test x ha r n (orbit x T q v)‖ ≤ _
  have h' : ‖test x ha r n (orbit x T q v)‖ ≤ (n : ℝ) * ‖(oneExterior r).comp J.toContinuousLinearMap‖ *
      ‖orbit x T q v‖ := by
    rw [hV]
    exact h
  rw [(orbit x T q).norm_map] at h'
  exact h'.trans (by
    rw [mul_assoc (n : ℝ) _ ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (Nat.cast_nonneg _)) (norm_nonneg _))

/-- Operator-norm form of the occupation localization estimate on the entire original
coherent span. The bound is independent of the number of occupation columns. -/
theorem test_orbit_span_norm {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) (r : ℝ)
    {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) {ε : ℝ} (hε : 0 ≤ ε)
    (hOne : ∀ u i, ‖exteriorProjection r (spatialRead x a (orbit x T q (embed x ha (W u))) i)‖
      ≤ ε * ‖u‖) :
    let D := Submodule.span ℂ (Set.range (fun i => column x ha W (occ i)))
    ‖(test x ha r n).comp ((orbit x T q).toLinearIsometry.toContinuousLinearMap.comp D.subtypeL)‖ ≤
      (n : ℝ) * Real.sqrt (Fintype.card Component : ℝ) * ε := by
  dsimp only
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨v, hv⟩
  obtain ⟨z, hz⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  change z.sum (fun j t => t • column x ha W (occ j)) = v at hz
  change ‖test x ha r n (orbit x T q v)‖ ≤ _ * ‖v‖
  rw [← hz]
  exact test_orbit_coherent x ha hh T q r z.support z occ hn W hε hOne

open PressureFillingWeylConjugateMotion (positionMotion)
open PressureFillingGateCovariance (componentMotion componentMotion_apply componentMotion_norm)
open PressureFillingRigidMotion (embed_rotation_translation)
open private positionMotion_ae motion_measurePreserving
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion

private theorem scalar_exterior_motion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    {b r : ℝ} (h : b + ‖y‖ ≤ r) (u : Spatial) :
    exteriorProjection r (positionMotion R y u) =
      exteriorProjection r (positionMotion R y (exteriorProjection b u)) := by
  apply Lp.ext
  filter_upwards [exterior_ae r (positionMotion R y u),
    exterior_ae r (positionMotion R y (exteriorProjection b u)),
    positionMotion_ae R y u, positionMotion_ae R y (exteriorProjection b u),
    (motion_measurePreserving R y).quasiMeasurePreserving.ae (exterior_ae b u)] with
    k h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂]
  by_cases hk : k ∈ {k : Space3 | r ≤ ‖k‖}
  · have hky : b ≤ ‖R.symm (k - y)‖ := by
      have ht : ‖k‖ ≤ ‖k - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (k-y) y
      change r ≤ ‖k‖ at hk
      rw [R.symm.norm_map]
      linarith
    rw [indicator_of_mem hk, indicator_of_mem hk, h₃, h₄, h₅,
      indicator_of_mem (show R.symm (k-y) ∈ {k : Space3 | b ≤ ‖k‖} from hky)]
  · rw [indicator_of_notMem hk, indicator_of_notMem hk]

private theorem oneExterior_norm (r : ℝ) (v : ComponentSpace Component) :
    ‖oneExterior r v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [exterior_ae r (v i)] with k hk
  rw [oneExterior_apply, hk]
  by_cases h : k ∈ {k : Space3 | r ≤ ‖k‖} <;> simp [h]

private theorem component_exterior_motion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    {b r : ℝ} (h : b + ‖y‖ ≤ r) (u : ComponentSpace Component) :
    ‖oneExterior r (componentMotion R y u)‖ ≤ ‖oneExterior b u‖ := by
  have he : oneExterior r (componentMotion R y u) =
      oneExterior r (componentMotion R y (oneExterior b u)) := by
    apply PiLp.ext
    intro i
    simp only [oneExterior_apply, componentMotion_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [scalar_exterior_motion R y h (u j)]
  rw [he]
  exact (oneExterior_norm r _).trans_eq (componentMotion_norm R y _)

/-- Short-flight leakage on the one-particle bank transfers to the original orbit
and the full coherent occupation span after enlarging the radius by the chart shift.
The one-particle premise is the componentwise hypothesis of `physical_attained_pair`. -/
theorem test_short_flight_span_norm {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3) {b r : ℝ}
    (hr : b + ‖(-(c.length / a) • q.2 : Space3)‖ ≤ r)
    {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) {ε : ℝ} (hε : 0 ≤ ε)
    (hOne : ∀ u i, ‖exteriorProjection b (spatialRead x a (x.F.free T (embed x ha (W u))) i)‖
      ≤ ε * ‖u‖) :
    let D := Submodule.span ℂ (Set.range (fun i => column x ha W (occ i)))
    ‖(test x ha r n).comp ((orbit x T q).toLinearIsometry.toContinuousLinearMap.comp D.subtypeL)‖ ≤
      (n : ℝ) * Real.sqrt (Fintype.card Component : ℝ) *
        (Real.sqrt (Fintype.card Component : ℝ) * ε) := by
  apply test_orbit_span_norm x ha hh T q r occ hn W (mul_nonneg (Real.sqrt_nonneg _) hε)
  intro u i
  let p := screenedFlight (T / a) (W u)
  let y := spatial q.1 (-(c.length / a) • q.2)
  have hFree : x.F.free T (embed x ha (W u)) = embed x ha p := by
    change _ = embed x ha (screenedFlight (T / a) (W u))
    rw [embed_flight x ha hh, mul_div_cancel₀ T ha.ne']
  have hOne' (j : Component) : ‖exteriorProjection b ((p : ComponentSpace Component) j)‖
      ≤ ε * ‖u‖ := by simpa only [hFree, spatialRead_embed] using hOne u j
  have hBound : ‖oneExterior b p‖ ≤ (Real.sqrt (Fintype.card Component : ℝ) * ε) * ‖u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
    simp only [oneExterior_apply]
    calc
      _ ≤ ∑ _ : Component, (ε * ‖u‖) ^ 2 :=
        Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hOne' j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
  rw [orbit_apply, hFree, embed_rotation_translation x ha, spatialRead_embed]
  change ‖oneExterior r (componentMotion (spatial q.1) y p) i‖ ≤ _
  exact (PiLp.norm_apply_le _ i).trans
    ((component_exterior_motion (spatial q.1) y (by simpa only [y, LinearIsometryEquiv.norm_map] using hr)
      p).trans hBound)

section Menu

open PressureFillingBinAggregation (FullIndex mergeAmplitude)
open PressureFillingBinMenu (MenuIndex menuVector balancedOccupation balancedOccupation_degree)
open PressureFillingDisjointBands (FrequencySupported)

variable {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
variable {B : Type} {κ ι : B → Type}
variable [Fintype B] [DecidableEq B] [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
variable (I : B → Set ℝ) (hI : Pairwise fun b d => Disjoint (I b) (I d))
variable (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
variable (ho : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
variable (hBand : ∀ b i, FrequencySupported c (I b) (f b i))
variable (occ : ∀ b, ι b → κ b →₀ ℕ)
variable (W : EuclideanSpace ℂ (FullIndex κ) →ₗᵢ[ℂ] screened)
variable (hMode : ∀ i, mergeAmplitude f i =ᵐ[volume]
  physicalSource a (W (EuclideanSpace.basisFun (FullIndex κ) ℂ i)))

include hMode in
/-- Identify the original balanced menu in its common screened position chart. -/
theorem menuVector_eq_column (p : MenuIndex ι) :
    menuVector x I hI f hv ho hBand occ p = column x ha W (balancedOccupation occ p) :=
  occupation_congr (visitSectors x) _ _ _ _ _ _ hMode (balancedOccupation occ p)

include hMode in
/-- The short-flight operator-norm bound on the original merged menu. -/
theorem test_menu_short_flight_span_norm (hh : 0 < c.hbar) (T : ℝ) (q : VacancySO3 × Space3)
    {b r : ℝ} (hr : b + ‖(-(c.length / a) • q.2 : Space3)‖ ≤ r)
    (n : B → ℕ) (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hOne : ∀ u i, ‖exteriorProjection b (spatialRead x a (x.F.free T (embed x ha (W u))) i)‖
      ≤ ε * ‖u‖) :
    let degree : ℕ := 2 * ∑ b, n b
    let D := Submodule.span ℂ (Set.range (menuVector x I hI f hv ho hBand occ))
    ‖(test x ha r degree).comp ((orbit x T q).toLinearIsometry.toContinuousLinearMap.comp D.subtypeL)‖ ≤
      (degree : ℝ) * Real.sqrt (Fintype.card Component : ℝ) *
        (Real.sqrt (Fintype.card Component : ℝ) * ε) := by
  have hEq : menuVector x I hI f hv ho hBand occ = fun p => column x ha W (balancedOccupation occ p) :=
    funext (menuVector_eq_column x ha I hI f hv ho hBand occ W hMode)
  rw [hEq]
  exact test_short_flight_span_norm x ha hh T q hr (balancedOccupation occ)
    (balancedOccupation_degree occ n hn) W hε hOne

end Menu

end QG.Scalar.Binding.PressureFillingOccupationLocalization
