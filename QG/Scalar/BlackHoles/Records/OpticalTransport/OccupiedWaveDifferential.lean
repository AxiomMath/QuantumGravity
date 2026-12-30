import QG.Scalar.Scattering.Radial.Injections
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Boson.Completion
import QG.Boson.Coordinates
import QG.Boson.Coherent
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Symmetric occupied columns and their derivatives in the original Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open QG.Scalar.Scattering (ordered_symmetrize wave_extensionality)
open private AmbientSector sectorRep sectorInner_rep packWave from QG.Boson.Completion
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections

variable {n : ℕ} {c : Constants}

private theorem screened_amplitude (v : amplitudeSpace) : Amplitude (frameRep v) :=
  ⟨fun j => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) j).comp_memLp (v : RealFrameAmbient), v.2⟩

private theorem productSector_ordered (f : Fin n → Amp) (hf : ∀ j, Amplitude (f j)) :
    Ordered (productSector f) := ⟨product_mem hf, product_screen hf⟩

private def orderedWaveLp (f : Sector n) (hf : ∀ i, MemLp (fun k => f k i) 2 volume) :
    AmbientSector n :=
  ((EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval hf)).toLp (packWave f)

private theorem orderedWaveLp_ae (f : Sector n) (hf : ∀ i, MemLp (fun k => f k i) 2 volume) :
    sectorRep (orderedWaveLp f hf) =ᵐ[volume] f := by
  unfold orderedWaveLp
  filter_upwards [MemLp.coeFn_toLp (f := packWave f)
    ((EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp'
      (MemLp.of_eval hf))] with k hk
  exact congrArg WithLp.ofLp hk

private theorem orderedWaveLp_norm_sq (f : Sector n)
    (hf : ∀ i, MemLp (fun k => f k i) 2 volume) :
    ‖orderedWaveLp f hf‖^2 = (sectorInner f f).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← sectorInner_rep,
    sectorInner_congr (orderedWaveLp_ae f hf) (orderedWaveLp_ae f hf)]
  rfl

private theorem sectorRep_ext' {v w : AmbientSector n}
    (h : sectorRep v =ᵐ[volume] sectorRep w) : v = w := by
  apply Lp.ext
  filter_upwards [h] with k hk
  exact PiLp.ext fun i => congrFun hk i

private theorem productSector_perm (f : Fin n → Amp) (σ : Equiv.Perm (Fin n))
    (k : Shell n) (a : Spins n) :
    productSector f (k ∘ σ) (a ∘ σ) = productSector (f ∘ σ.symm) k a := by
  simpa only [productSector, Function.comp_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun j => f (σ.symm j) (k j) (a j))

private theorem orderedWaveLp_product_norm (f : Fin n → Amp) (hf : ∀ j, Amplitude (f j)) :
    ‖orderedWaveLp (productSector f) (product_mem hf)‖ = ∏ j, normAmp (f j) := by
  have hs : ‖orderedWaveLp (productSector f) (product_mem hf)‖^2 = (∏ j, normAmp (f j))^2 := by
    rw [orderedWaveLp_norm_sq, product_inner]
    simp_rw [pair_norm_sq (hf _), ← Complex.ofReal_pow, ← Complex.ofReal_prod,
      Complex.ofReal_re, ← Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)).mp hs

private theorem symmProduct_norm (f : Fin n → Amp) (hf : ∀ j, Amplitude (f j)) :
    ‖orderedWaveLp (symmetrize (productSector f))
      (ordered_symmetrize (productSector_ordered f hf)).1‖ ≤ ∏ j, normAmp (f j) := by
  let r (σ : Equiv.Perm (Fin n)) :=
    orderedWaveLp (productSector (f ∘ σ.symm)) (product_mem fun j => hf (σ.symm j))
  have he : orderedWaveLp (symmetrize (productSector f))
      (ordered_symmetrize (productSector_ordered f hf)).1 =
        ((n.factorial : ℂ)⁻¹) • ∑ σ, r σ := by
    apply sectorRep_ext'
    refine (orderedWaveLp_ae _ _).trans ?_
    have hae : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ : Equiv.Perm (Fin n),
        sectorRep (r σ) k = productSector (f ∘ σ.symm) k :=
      ae_all_iff.mpr fun σ => orderedWaveLp_ae _ _
    filter_upwards [hae, Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) (∑ σ, r σ),
      Lp.coeFn_finsetSum Finset.univ r] with k hk hsm hsum
    funext j
    change _ = (↑((↑n.factorial : ℂ)⁻¹ • ∑ σ, r σ) : Shell n → _ ) k j
    rw [hsm, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, hsum]
    simp only [symmetrize, productSector_perm, ← hk, smul_eq_mul, div_eq_inv_mul]
    congr 1
    rw [Finset.sum_apply]
    exact (map_sum (PiLp.proj 2 (fun _ : Spins n => ℂ) (𝕜 := ℂ) j)
      (fun σ => r σ k) Finset.univ).symm
  rw [he, norm_smul, norm_inv, Complex.norm_natCast]
  have hb (σ : Equiv.Perm (Fin n)) : ‖r σ‖ = ∏ j, normAmp (f j) := by
    exact (orderedWaveLp_product_norm (f ∘ σ.symm) (fun j => hf (σ.symm j))).trans
      (Equiv.prod_comp σ.symm fun j => normAmp (f j))
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ σ, ‖r σ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = _ := by
      simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp

private def occupiedProductVector (x : Realized c) (v : Fin n → amplitudeSpace) : x.H.E :=
  (exists_singleOccupation x (ordered_symmetrize
    (productSector_ordered (fun j => frameRep (v j)) (fun j => screened_amplitude (v j))))).choose

private theorem occupiedProductVector_wave (x : Realized c) (v : Fin n → amplitudeSpace) :
    (x.F.wave n (occupiedProductVector x v) =ᵐ[volume]
      symmetrize (productSector fun j => frameRep (v j))) ∧
    ∀ m, n ≠ m → x.F.wave m (occupiedProductVector x v) =ᵐ[volume] 0 :=
  (exists_singleOccupation x (ordered_symmetrize
    (productSector_ordered (fun j => frameRep (v j)) (fun j => screened_amplitude (v j))))).choose_spec

private theorem occupiedProductVector_norm (x : Realized c) (v : Fin n → amplitudeSpace) :
    ‖occupiedProductVector x v‖ ≤ ∏ j, ‖v j‖ := by
  let g := occupiedProductVector x v
  let f := fun j => frameRep (v j)
  let W := orderedWaveLp (symmetrize (productSector f))
    (ordered_symmetrize (productSector_ordered f (fun j => screened_amplitude (v j)))).1
  obtain ⟨hv, hzero⟩ := occupiedProductVector_wave x v
  have htail (m : ℕ) (hm : m ≠ n) : sectorInner (x.F.wave m g) (x.F.wave m g) = 0 := by
    rw [sectorInner_congr (hzero m (Ne.symm hm)) (hzero m (Ne.symm hm))]
    simp [sectorInner]
  have hSq : ‖g‖^2 = ‖W‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← (x.F.inner g g).tsum_eq, tsum_eq_single n htail,
      orderedWaveLp_norm_sq, sectorInner_congr hv hv]
    rfl
  have hn (j : Fin n) : normAmp (f j) = ‖v j‖ := by
    rw [← ampLp_norm (screened_amplitude (v j))]
    exact congrArg norm (frameRep_ext (frameRep_ampLp (screened_amplitude (v j))))
  rw [(sq_eq_sq₀ (norm_nonneg g) (norm_nonneg W)).mp hSq]
  simpa only [hn] using symmProduct_norm f fun j => screened_amplitude (v j)

private theorem productSector_congr' {f g : Fin n → Amp} (h : ∀ j, f j =ᵐ[volume] g j) :
    productSector f =ᵐ[volume] productSector g := by
  have hae : ∀ᵐ k : Shell n ∂volume, ∀ j, f j (k j) = g j (k j) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae (h j)
  filter_upwards [hae] with k hk
  funext a
  exact Finset.prod_congr rfl fun j _ => congrFun (hk j) (a j)

private theorem symmetrize_congr' {f g : Sector n} (h : f =ᵐ[volume] g) :
    symmetrize f =ᵐ[volume] symmetrize g := by
  have hae : ∀ᵐ k : Shell n ∂volume, ∀ σ : Equiv.Perm (Fin n), f (k ∘ σ) = g (k ∘ σ) :=
    ae_all_iff.mpr fun σ => (shell_perm_preserving σ).quasiMeasurePreserving.ae h
  filter_upwards [hae] with k hk
  funext a
  simp only [symmetrize, hk]

private theorem productSector_update_apply (f : Fin n → Amp) (j : Fin n) (u : Amp)
    (k : Shell n) (a : Spins n) :
    productSector (Function.update f j u) k a =
      (∏ l ∈ Finset.univ.erase j, f l (k l) (a l)) * u (k j) (a j) := by
  rw [productSector, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private theorem productSector_update_add (f : Fin n → Amp) (j : Fin n) (u v : Amp) :
    productSector (Function.update f j (u + v)) =
      productSector (Function.update f j u) + productSector (Function.update f j v) := by
  funext k a
  simp only [Pi.add_apply, productSector_update_apply, mul_add]

private theorem productSector_update_smul (f : Fin n → Amp) (j : Fin n) (z : ℂ) (u : Amp) :
    productSector (Function.update f j (z • u)) = z • productSector (Function.update f j u) := by
  funext k a
  simp only [Pi.smul_apply, productSector_update_apply, smul_eq_mul]
  ring

private theorem occupiedProductVector_sector_update (x : Realized c)
    (v : Fin n → amplitudeSpace) (j : Fin n) (w : amplitudeSpace) :
    x.F.wave n (occupiedProductVector x (Function.update v j w)) =ᵐ[volume]
      symmetrize (productSector (Function.update (fun l => frameRep (v l)) j (frameRep w))) := by
  apply (occupiedProductVector_wave x _).1.trans
  apply symmetrize_congr'
  apply productSector_congr'
  intro l
  by_cases h : l = j
  · subst l
    simp [Function.update_self]
  · simp [Function.update_of_ne h]

private def occupiedProductMultilinear (x : Realized c) :
    MultilinearMap ℂ (fun _ : Fin n => amplitudeSpace) x.H.E := by
  refine MultilinearMap.mk' (occupiedProductVector x) ?_ ?_
  · intro v j u w
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply wave_extensionality x.F
    intro m
    by_cases hm : m = n
    · subst m
      refine (occupiedProductVector_sector_update x v j (u + w)).trans ?_
      have hfun : symmetrize (productSector (Function.update (fun l => frameRep (v l)) j (frameRep ↑(u + w)))) =ᵐ[volume]
          symmetrize (productSector (Function.update (fun l => frameRep (v l)) j (frameRep u + frameRep w))) := by
        apply symmetrize_congr'
        apply productSector_congr'
        intro l
        by_cases h : l = j
        · subst l
          simpa only [Function.update_self, Submodule.coe_add] using frameRep_add (u : RealFrameAmbient) w
        · simp [Function.update_of_ne h]
      refine hfun.trans ?_
      rw [productSector_update_add]
      refine ((S.wave_add n _ _).trans ?_).symm
      refine ((occupiedProductVector_sector_update x v j u).add
        (occupiedProductVector_sector_update x v j w)).trans (ae_of_all _ fun k => ?_)
      funext a
      simp only [symmetrize, Pi.add_apply, Finset.sum_add_distrib, add_div]
    · refine ((occupiedProductVector_wave x _).2 m (Ne.symm hm)).trans ?_
      refine ((S.wave_add m _ _).trans ?_).symm
      exact ((occupiedProductVector_wave x _).2 m (Ne.symm hm)).add
        ((occupiedProductVector_wave x _).2 m (Ne.symm hm)) |>.trans (by simp)
  · intro v j z u
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply wave_extensionality x.F
    intro m
    by_cases hm : m = n
    · subst m
      refine (occupiedProductVector_sector_update x v j (z • u)).trans ?_
      have hfun : symmetrize (productSector (Function.update (fun l => frameRep (v l)) j (frameRep ↑(z • u)))) =ᵐ[volume]
          symmetrize (productSector (Function.update (fun l => frameRep (v l)) j (z • frameRep u))) := by
        apply symmetrize_congr'
        apply productSector_congr'
        intro l
        by_cases h : l = j
        · subst l
          simpa only [Function.update_self, Submodule.coe_smul] using frameRep_smul z (u : RealFrameAmbient)
        · simp [Function.update_of_ne h]
      refine hfun.trans ?_
      rw [productSector_update_smul]
      refine ((S.wave_smul n _ _).trans ?_).symm
      refine ((occupiedProductVector_sector_update x v j u).const_smul z).trans (ae_of_all _ fun k => ?_)
      funext a
      simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    · refine ((occupiedProductVector_wave x _).2 m (Ne.symm hm)).trans ?_
      refine ((S.wave_smul m _ _).trans ?_).symm
      exact ((occupiedProductVector_wave x _).2 m (Ne.symm hm)).const_smul z |>.trans (by simp)

/-- The symmetrized physical (n)-particle column, using the full
Lebesgue sector and the original realized Fock representation. -/
def occupiedProduct (x : Realized c) (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => amplitudeSpace) x.H.E :=
  (occupiedProductMultilinear x).mkContinuous 1 fun v =>
    (occupiedProductVector_norm x v).trans_eq (one_mul _).symm

theorem occupiedProduct_wave (x : Realized c) (v : Fin n → amplitudeSpace) :
    (x.F.wave n (occupiedProduct x n v) =ᵐ[volume]
      symmetrize (productSector fun j => frameRep (v j))) ∧
    ∀ m, n ≠ m → x.F.wave m (occupiedProduct x n v) =ᵐ[volume] 0 :=
  occupiedProductVector_wave x v

theorem occupiedProduct_norm_le (x : Realized c) (v : Fin n → amplitudeSpace) :
    ‖occupiedProduct x n v‖ ≤ ∏ j, ‖v j‖ :=
  occupiedProductVector_norm x v

/-- The occupied derivative acts once on each leg. A unit-norm bound
on the other legs makes the total forcing at most the sum of their
individual forcing norms. -/
theorem occupiedProduct_derivative (x : Realized c) {v : Fin n → ℝ → amplitudeSpace}
    {w e : Fin n → amplitudeSpace} {q : ℝ}
    (hd : ∀ j, HasDerivAt (v j) (-Complex.I • w j + e j) q)
    (hv : ∀ j, ‖v j q‖ ≤ 1) :
    let p := fun j => v j q
    let lift := occupiedProduct x n
    let r := ∑ j, lift (Function.update p j (e j))
    HasDerivAt (fun s => lift (fun j => v j s))
      (-Complex.I • (∑ j, lift (Function.update p j (w j))) + r) q ∧
    ‖r‖ ≤ ∑ j, ‖e j‖ := by
  dsimp only
  let p := fun j => v j q
  let lift := occupiedProduct x n
  let liftr := lift.restrictScalars ℝ
  have hvec : HasDerivAt (fun s => fun j => v j s) (fun j => -Complex.I • w j + e j) q :=
    hasDerivAt_pi.mpr hd
  have hd' := (liftr.hasFDerivAt p).comp_hasDerivAt q hvec
  constructor
  · rw [ContinuousMultilinearMap.linearDeriv_apply] at hd'
    change HasDerivAt (fun s => lift (fun j => v j s))
      (∑ j, lift (Function.update p j (-Complex.I • w j + e j))) q at hd'
    simpa only [lift.map_update_add, lift.map_update_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum] using hd'
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (occupiedProduct_norm_le x _).trans ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact hv i

end QG.Scalar.Records
