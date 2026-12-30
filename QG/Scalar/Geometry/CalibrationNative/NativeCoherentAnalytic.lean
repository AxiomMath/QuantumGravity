import QG.Scalar.Scattering.Radial.Injections
import QG.Boson.AmpSpace
import QG.Boson.Coordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Local analytic power series of the actual exponential vectors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate NNReal ENNReal

namespace QG.Scalar.Geometry.NativeCoherentAnalytic
open ScalarModel Boson

def sectors {H : Hilbert} {h : ℝ} (F : Fock H h) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private def single {n : ℕ} (u : Sector n) (m : ℕ) : Sector m :=
  if h : n = m then h ▸ u else 0

private theorem single_exists {H : Hilbert} (S : Sectors H) {n : ℕ} {u : Sector n}
    (hu : SymmetricSector u) :
    ∃ v : H.E, ∀ m, S.wave m v =ᵐ[volume] single u m := by
  apply S.full
  · intro m
    by_cases h : n = m
    · subst m
      simpa [single] using hu
    · simpa only [single, dite_eq_right h] using
        (show SymmetricSector (0 : Sector m) from
          ⟨fun _ => MemLp.zero', fun _ => Eventually.of_forall fun _ _ => rfl,
            Eventually.of_forall fun k _ j => screen_zero (k j)⟩)
  · apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have h : n ≠ m := by simpa [ne_comm] using hm
    simp [single, h, sectorInner]

private def insert {H : Hilbert} (S : Sectors H) {n : ℕ} {u : Sector n}
    (hu : SymmetricSector u) : H.E := (single_exists S hu).choose

private theorem wave_insert {H : Hilbert} (S : Sectors H) {n m : ℕ} {u : Sector n}
    (hu : SymmetricSector u) : S.wave m (insert S hu) =ᵐ[volume] single u m :=
  (single_exists S hu).choose_spec m

private theorem inner_insert {H : Hilbert} (S : Sectors H) {n : ℕ} {u : Sector n}
    (hu : SymmetricSector u) (v : H.E) :
    ⟪v, insert S hu⟫_ℂ = sectorInner (S.wave n v) u := by
  have h : ∀ m ≠ n, sectorInner (S.wave m v) (S.wave m (insert S hu)) = 0 := by
    intro m hm
    rw [sectorInner_congr EventuallyEq.rfl (wave_insert S hu)]
    simp [single, Ne.symm hm, sectorInner]
  rw [← (hasSum_single n h _).unique (S.inner v (insert S hu)),
    sectorInner_congr EventuallyEq.rfl (wave_insert S hu)]
  simp [single]

private def productMap (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => Amp) (Sector n) :=
  MultilinearMap.pi fun k =>
    MultilinearMap.pi fun i =>
      (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun j =>
        (LinearMap.proj (R := ℂ) (φ := fun _ : Component => ℂ) (i j)).comp
          (LinearMap.proj (R := ℂ) (φ := fun _ : Space3 => Fibre) (k j))

private theorem productMap_apply {n : ℕ} (u : Fin n → Amp) :
    productMap n u = productSector u := rfl

private def symmMap (n : ℕ) : Sector n →ₗ[ℂ] Sector n where
  toFun := symmetrize
  map_add' u v := by
    funext k i
    simp [symmetrize, Finset.sum_add_distrib, add_div]
  map_smul' a u := by
    funext k i
    simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc, RingHom.id_apply]

private def coeffMap (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => Amp) (Sector n) :=
  (Real.sqrt n.factorial : ℂ)⁻¹ • (symmMap n).compMultilinearMap (productMap n)

private theorem coeffMap_apply {n : ℕ} (u : Fin n → Amp) :
    coeffMap n u = (Real.sqrt n.factorial : ℂ)⁻¹ • symmetrize (productSector u) := rfl

private theorem symmetricSector_smul {n : ℕ} {u : Sector n}
    (hu : SymmetricSector u) (a : ℂ) : SymmetricSector (a • u) := by
  refine ⟨fun i => (hu.1 i).const_smul a, fun σ => ?_, ?_⟩
  · filter_upwards [hu.2.1 σ] with k hk i
    simp only [Pi.smul_apply, hk i]
  · filter_upwards [hu.2.2] with k hk i j
    exact screen_smul a (hk i j)

private theorem coeff_valid {n : ℕ} {u : Fin n → Amp} (hu : ∀ i, Amplitude (u i)) :
    SymmetricSector (coeffMap n u) := by
  rw [coeffMap_apply]
  exact symmetricSector_smul
    (QG.Scalar.Scattering.ordered_symmetrize ⟨product_mem hu, product_screen hu⟩) _

private theorem coeff_diag (n : ℕ) (u : Amp) :
    coeffMap n (fun _ => u) = exponentialSector u n := by
  rw [coeffMap_apply, exponential_factor]
  congr 1
  funext k i
  have hperm (σ : Equiv.Perm (Fin n)) :
      productSector (fun _ => u) (k ∘ σ) (i ∘ σ) =
        productSector (fun _ => u) k i :=
    Equiv.prod_comp σ (fun j => u (k j) (i j))
  simp [symmetrize, hperm, Fintype.card_perm, Nat.factorial_ne_zero]

private theorem sectorInner_sum_left {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Sector n) (v : Sector n)
    (hu : ∀ j i, MemLp (fun k => u j k i) 2 volume)
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    sectorInner (∑ j, u j) v = ∑ j, sectorInner (u j) v := by
  simp only [sectorInner, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)
  · exact fun j _ => sector_integrable (hu j) hv

private theorem sectorInner_sum_right {n : ℕ} {ι : Type*} [Fintype ι]
    (u : Sector n) (v : ι → Sector n)
    (hu : ∀ i, MemLp (fun k => u k i) 2 volume)
    (hv : ∀ j i, MemLp (fun k => v j k i) 2 volume) :
    sectorInner u (∑ j, v j) = ∑ j, sectorInner u (v j) := by
  simp only [sectorInner, Finset.sum_apply, Finset.mul_sum]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)
  · exact fun j _ => sector_integrable hu (hv j)

private theorem symm_product_eq {n : ℕ} (u : Fin n → Amp) :
    symmetrize (productSector u) =
      ((n.factorial : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), productSector (fun j => u (σ.symm j)) := by
  funext k i
  simp only [symmetrize, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simpa only [productSector, Function.comp_apply, Equiv.symm_apply_apply] using
    (Equiv.prod_comp σ (fun j => u (σ.symm j) (k j) (i j)))

private theorem coeff_norm_bound {H : Hilbert} (S : Sectors H)
    {n : ℕ} {u : Fin n → Amp} (hu : ∀ i, Amplitude (u i)) :
    ‖insert S (coeff_valid hu)‖ ≤ (∏ i, normAmp (u i)) / Real.sqrt n.factorial := by
  let b : Equiv.Perm (Fin n) → Sector n := fun σ => productSector (fun j => u (σ.symm j))
  let a : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹
  let s : ℝ := ∏ i, normAmp (u i)
  have hLp (σ : Equiv.Perm (Fin n)) (i : Spins n) : MemLp (fun k => b σ k i) 2 volume :=
    product_mem (fun j => hu (σ.symm j)) i
  have hsLp (i : Spins n) : MemLp (fun k => (∑ σ, b σ) k i) 2 volume := by
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ (fun σ _ => hLp σ i)
  have hCoeff : coeffMap n u = a • ∑ σ, b σ := by
    rw [coeffMap_apply, symm_product_eq, smul_smul]
  have hPair (σ τ : Equiv.Perm (Fin n)) : ‖sectorInner (b σ) (b τ)‖ ≤ s ^ 2 := by
    dsimp only [b]
    rw [product_inner, norm_prod, pow_two]
    calc
      _ ≤ ∏ j, normAmp (u (σ.symm j)) * normAmp (u (τ.symm j)) :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg (pairAmp (u (σ.symm j)) (u (τ.symm j))))
          (fun j _ => pair_bound (hu (σ.symm j)) (hu (τ.symm j)))
      _ = s * s := by
        rw [Finset.prod_mul_distrib, Equiv.prod_comp σ.symm (fun j => normAmp (u j)),
          Equiv.prod_comp τ.symm (fun j => normAmp (u j))]
  have hDouble :
      ‖sectorInner (∑ σ, b σ) (∑ σ, b σ)‖ ≤ (n.factorial : ℝ) * (n.factorial : ℝ) * s ^ 2 := by
    rw [sectorInner_sum_left b _ hLp hsLp]
    simp_rw [sectorInner_sum_right _ b (hLp _) hLp]
    calc
      _ ≤ ∑ σ, ‖∑ τ, sectorInner (b σ) (b τ)‖ := norm_sum_le _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin n), s ^ 2 :=
        Finset.sum_le_sum fun σ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun τ _ => hPair σ τ)
      _ = _ := by simp [Fintype.card_perm, mul_assoc]
  have hss : 0 ≤ s := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hss (Real.sqrt_nonneg _))).mp
  have hInner := inner_insert S (coeff_valid hu) (insert S (coeff_valid hu))
  rw [sectorInner_congr (wave_insert S (coeff_valid hu)) EventuallyEq.rfl] at hInner
  have hInner' : ‖insert S (coeff_valid hu)‖ ^ 2 = ‖sectorInner (coeffMap n u) (coeffMap n u)‖ := by
    rw [← show ‖(↑(‖insert S (coeff_valid hu)‖ ^ 2) : ℂ)‖ =
      ‖insert S (coeff_valid hu)‖ ^ 2 from by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]]
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, hInner]
    simp [single]
  rw [hInner', hCoeff, sector_smul_left, sector_smul_right, norm_mul, norm_mul,
    Complex.norm_conj, ← mul_assoc]
  have ha : ‖a‖ = (Real.sqrt n.factorial)⁻¹ * (n.factorial : ℝ)⁻¹ := by
    simp [a, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [ha]
  refine (mul_le_mul_of_nonneg_left hDouble (by positivity)).trans_eq ?_
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

section PowerSeries

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {H : Hilbert} (S : Sectors H) (L : D →ₗ[ℂ] Amp) (hL : ∀ z, Amplitude (L z))
  {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z, normAmp (L z) ≤ C * ‖z‖)

private def tensor (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => D) H.E where
  toFun v := insert S (coeff_valid (fun i => hL (v i)))
  map_update_add' v i x y := by
    apply S.ext
    intro m
    have hEq : coeffMap n (fun j => L (Function.update v i (x + y) j)) =
        coeffMap n (fun j => L (Function.update v i x j)) +
          coeffMap n (fun j => L (Function.update v i y j)) := by
      change coeffMap n (L ∘ Function.update v i (x + y)) = _
      rw [Function.comp_update, map_add, (coeffMap n).map_update_add]
      simp only [← Function.comp_update]
      rfl
    refine (wave_insert S _).trans ((EventuallyEq.of_eq ?_).trans
      (((wave_insert S _).symm.add (wave_insert S _).symm).trans (S.wave_add m _ _).symm))
    by_cases h : n = m
    · subst m
      simpa [single] using hEq
    · simp [single, h]
  map_update_smul' v i a x := by
    apply S.ext
    intro m
    have hEq : coeffMap n (fun j => L (Function.update v i (a • x) j)) =
        a • coeffMap n (fun j => L (Function.update v i x j)) := by
      change coeffMap n (L ∘ Function.update v i (a • x)) = _
      rw [Function.comp_update, map_smul, (coeffMap n).map_update_smul]
      simp only [← Function.comp_update]
      rfl
    refine (wave_insert S _).trans ((EventuallyEq.of_eq ?_).trans
      (((wave_insert S _).symm.const_smul a).trans (S.wave_smul m _ _).symm))
    by_cases h : n = m
    · subst m
      simpa [single] using hEq
    · simp [single, h]

include hB

private theorem tensor_bound (n : ℕ) (v : Fin n → D) :
    ‖tensor S L hL n v‖ ≤ (C ^ n / Real.sqrt n.factorial) * ∏ i, ‖v i‖ := by
  refine (coeff_norm_bound S (fun i => hL (v i))).trans ?_
  calc
    _ ≤ (∏ i, C * ‖v i‖) / Real.sqrt n.factorial := by
      exact div_le_div_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => hB (v i))
        (Real.sqrt_nonneg _)
    _ = _ := by simp [Finset.prod_mul_distrib, div_eq_mul_inv, mul_right_comm]

private def expSeries : FormalMultilinearSeries ℂ D H.E := fun n =>
  (tensor S L hL n).mkContinuous _ (tensor_bound S L hL hB n)

include hC

private theorem expSeries_bound (n : ℕ) :
    ‖expSeries S L hL hB n‖ ≤ (C ^ n / Real.sqrt n.factorial) :=
  (tensor S L hL n).mkContinuous_norm_le (by positivity) (tensor_bound S L hL hB n)

private theorem expSeries_radius :
    (ENNReal.ofReal ((max 1 C)⁻¹)) ≤ (expSeries S L hL hB).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ (max 1 C)⁻¹ by positivity)]
  refine (expSeries S L hL hB).le_radius_of_bound 1 fun n => ?_
  have hroot : 1 ≤ Real.sqrt (n.factorial : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero)
  calc
    _ ≤ (C ^ n / Real.sqrt n.factorial) * (max 1 C)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (expSeries_bound S L hL hC hB n) (by positivity)
    _ ≤ C ^ n * (max 1 C)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hroot) (by positivity)
    _ = (C / max 1 C) ^ n := by rw [div_eq_mul_inv, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one₀ (by positivity)).mpr (le_max_right ..))

include hL in
private theorem expVec_analyticAt_zero :
    AnalyticAt ℂ (fun z => S.expVec (L z)) 0 := by
  let p := expSeries S L hL hB
  let ρ : ℝ≥0 := ⟨(max 1 C)⁻¹, by positivity⟩
  have hρ : (0 : ℝ≥0∞) < ρ := ENNReal.coe_pos.mpr (by change 0 < (max 1 C)⁻¹; positivity)
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    have h := expSeries_radius S L hL hC hB
    rw [ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ (max 1 C)⁻¹ by positivity)] at h
    exact h
  refine ⟨p, ρ, hrad, hρ, ?_⟩
  intro z hz
  have hs := (p.summable (Metric.eball_subset_eball hrad hz)).hasSum
  rw [zero_add]
  convert hs using 1
  apply ext_inner_left ℂ
  intro v
  have hSum := hs.map (innerSL ℂ v) (innerSL ℂ v).continuous
  symm
  apply hSum.unique
  refine (S.inner v (S.expVec (L z))).congr_fun fun n => ?_
  change ⟪v, insert S (coeff_valid (fun _ : Fin n => hL z))⟫_ℂ =
    sectorInner (S.wave n v) (S.wave n (S.expVec (L z)))
  rw [inner_insert, coeff_diag, sectorInner_congr EventuallyEq.rfl (S.exponential (hL z) n)]

omit hB hC in
theorem fock_expVec_eq {h : ℝ} (F : Fock H h) {f : Amp} (hf : Amplitude f) :
    F.expVec f = (sectors F).expVec f := by
  apply (sectors F).ext
  intro n
  exact (F.exponential f hf n).trans ((sectors F).exponential hf n).symm

include hL in
theorem analytic_expVec_affine {h : ℝ} (F : Fock H h) {f : Amp} (hf : Amplitude f) :
    AnalyticOnNhd ℂ (fun z => F.expVec (f + L z)) univ := by
  let M : D →ₗ[ℂ] RealFrameAmbient :=
    { toFun := fun z => ampLp (L z)
      map_add' := by simp [ampLp_add (hL _) (hL _)]
      map_smul' := by simp [ampLp_smul _ (hL _)] }
  let A : D →L[ℂ] RealFrameAmbient := M.mkContinuous C fun z => by
    change ‖ampLp (L z)‖ ≤ _
    simpa only [ampLp_norm (hL z)] using hB z
  have hLin (g : Amp) (hg : Amplitude g) :
      AnalyticAt ℂ (fun z => pairAmp g (L z)) (0 : D) := by
    simp_rw [← ampLp_inner hg (hL _)]
    exact ((innerSL ℂ (ampLp g)).comp A).analyticAt 0
  have h0 : AnalyticAt ℂ (fun z => F.expVec (L z)) (0 : D) := by
    simp_rw [fock_expVec_eq F (hL _)]
    exact expVec_analyticAt_zero (sectors F) L hL hC hB
  have hAff (g : Amp) (hg : Amplitude g) :
      AnalyticAt ℂ (fun z => F.expVec (g + L z)) (0 : D) := by
    have hW (z : D) : F.expVec (g + L z) =
        Complex.exp (pairAmp g g / 2 + pairAmp g (L z)) • F.D g (F.expVec (L z)) := by
      rw [F.ordinary g (L z) hg (hL z), smul_smul, ← Complex.exp_add]
      rw [show pairAmp g g / 2 + pairAmp g (L z) +
        (-pairAmp g g / 2 - pairAmp g (L z)) = 0 by ring, Complex.exp_zero, one_smul]
    simp_rw [hW]
    exact ((analyticAt_const.add (hLin g hg)).cexp).smul
      (((F.D g).toLinearIsometry.toContinuousLinearMap).analyticAt _ |>.comp h0)
  intro z _
  have hs : AnalyticAt ℂ (fun w : D => w - z) z := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℂ (fun w => F.expVec ((f + L z) + L w)) ((fun w : D => w - z) z) := by
    simpa using hAff (f + L z) (amplitude_add hf (hL z))
  convert (AnalyticAt.comp (f := fun w : D => w - z) ha hs) using 1
  funext w
  simp only [Function.comp_apply, map_sub]
  congr 1
  abel

end PowerSeries

end QG.Scalar.Geometry.NativeCoherentAnalytic
