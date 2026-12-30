import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

/-! The scalar Fock sign commutes with the fixed-degree position chart and exterior mask. -/

noncomputable section

set_option maxHeartbeats 1200000

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical InnerProductSpace FourierTransform

namespace QG.Scalar.Binding.PrivateSignExterior

open PressureFillingOccupationLocalization
open PressureFillingOneParticle (screened momentumAmp physicalAmp_valid)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingSemiclassical (Spatial)
open QG.Scalar.Microscopic (visitSectors)
open private sectorRep from QG.Boson.Completion
open private ambient_eq ambientWave_rep ambientWave from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private positionAmp physicalSource ScreenWord orderedWave product_mem_of_memLp
  momentumSynthesis positionSynthesis
  momentumClosure chartIsometry chart_synthesis momentumSector
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

private def legSign (i : Component) : ℂ := if i = sc then -1 else 1

private theorem legSign_norm (i : Component) : ‖legSign i‖ = 1 := by
  by_cases h : i = sc <;> simp [legSign, h]

private theorem legSign_sq (i : Component) : legSign i * legSign i = 1 := by
  by_cases h : i = sc <;> simp [legSign, h]

private theorem weight_norm {n : ℕ} (σ : Spins n) : ‖RowSign.weight σ‖ = 1 := by
  simp only [RowSign.weight, ← show ∀ i, legSign i = (if i = sc then (-1 : ℂ) else 1) from fun _ => rfl,
    norm_prod, legSign_norm, Finset.prod_const_one]

private theorem weight_sq {n : ℕ} (σ : Spins n) : RowSign.weight σ * RowSign.weight σ = 1 := by
  change (∏ j, legSign (σ j)) * (∏ j, legSign (σ j)) = 1
  rw [← Finset.prod_mul_distrib]
  simp only [legSign_sq, Finset.prod_const_one]

private def fibreSign (n : ℕ) : EuclideanSpace ℂ (Spins n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Spins n) where
  toFun u := WithLp.toLp 2 fun σ => RowSign.weight σ * u σ
  map_add' u v := by
    apply PiLp.ext
    intro σ
    exact mul_add _ _ _
  map_smul' z u := by
    apply PiLp.ext
    intro σ
    exact mul_left_comm _ _ _
  norm_map' u := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    change ‖RowSign.weight σ * u σ‖ ^ 2 = ‖u σ‖ ^ 2
    rw [norm_mul, weight_norm, one_mul]

private def sectorSign (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  (fibreSign n).toContinuousLinearMap.compLpL 2 volume

private theorem sectorSign_ae (n : ℕ) (u : PositionSector n) :
    ∀ᵐ k ∂volume, ∀ σ : Spins n, sectorRep (sectorSign n u) k σ =
      RowSign.weight σ * sectorRep u k σ := by
  filter_upwards [(fibreSign n).toContinuousLinearMap.coeFn_compLpL u] with k hk
  exact fun σ => congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) hk

private theorem sectorSign_norm (n : ℕ) (u : PositionSector n) : ‖sectorSign n u‖ = ‖u‖ := by
  have h : ∀ᵐ k ∂volume, ‖sectorSign n u k‖ = ‖u k‖ := by
    filter_upwards [(fibreSign n).toContinuousLinearMap.coeFn_compLpL u] with k hk
    change sectorSign n u k = fibreSign n (u k) at hk
    rw [hk, (fibreSign n).norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.ge))

private def sectorSignIsometry (n : ℕ) : PositionSector n →ₗᵢ[ℂ] PositionSector n :=
  ⟨(sectorSign n).toLinearMap, sectorSign_norm n⟩

private theorem sectorSign_involutive (n : ℕ) : Function.Involutive (sectorSign n) := by
  intro u
  apply ambient_eq
  filter_upwards [sectorSign_ae n (sectorSign n u), sectorSign_ae n u] with k h₁ h₂
  funext σ
  rw [h₁ σ, h₂ σ, ← mul_assoc, weight_sq, one_mul]

private theorem exterior_sectorSign (r : ℝ) (n : ℕ) (u : PositionSector n) :
    exterior r n (sectorSign n u) = sectorSign n (exterior r n u) := by
  apply ambient_eq
  filter_upwards [exterior_ae_eq r n (sectorSign n u), exterior_ae_eq r n u,
    sectorSign_ae n u, sectorSign_ae n (exterior r n u)] with k h₁ h₂ h₃ h₄
  funext σ
  have h₁' := congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) h₁
  have h₂' := congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) h₂
  rw [h₄ σ]
  change sectorRep (exterior r n (sectorSign n u)) k σ =
    RowSign.weight σ * sectorRep (exterior r n u) k σ
  rw [show sectorRep (exterior r n (sectorSign n u)) k σ = _ from h₁',
    show sectorRep (exterior r n u) k σ = _ from h₂']
  by_cases hk : k ∈ {k : Shell n | ∃ j, r ≤ ‖k j‖}
  · simp only [indicator_of_mem hk]
    exact h₃ σ
  · simp [hk]

private def signedLeg (u : ComponentSpace Component) : ComponentSpace Component :=
  WithLp.toLp 2 fun i => legSign i • u i

private theorem positionAmp_signedLeg (u : ComponentSpace Component) :
    ∀ᵐ k ∂volume, ∀ i, positionAmp (signedLeg u) k i = legSign i * positionAmp u k i := by
  apply ae_all_iff.mpr
  intro i
  exact Lp.coeFn_smul (legSign i) (u i)

private theorem momentumAmp_signedLeg (u : ComponentSpace Component) :
    ∀ᵐ k ∂volume, ∀ i, momentumAmp (signedLeg u) k i = legSign i * momentumAmp u k i := by
  apply ae_all_iff.mpr
  intro i
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change (fun k => (F (legSign i • u i) : Spatial) k) =ᵐ[volume]
    fun k => legSign i * (F (u i) : Spatial) k
  rw [map_smul]
  exact Lp.coeFn_smul (legSign i) (F (u i))

private def signedScreen (u : screened) : screened := by
  refine ⟨signedLeg u, ?_⟩
  change ∀ᵐ k ∂volume, Screen k (momentumAmp (signedLeg (u : ComponentSpace Component)) k)
  filter_upwards [u.property, momentumAmp_signedLeg (u : ComponentSpace Component)] with k hk he
  have h (i j : Axis) :
      momentumAmp (signedLeg (u : ComponentSpace Component)) k (tt i j) = momentumAmp u k (tt i j) := by
    simp [he, legSign, tt, sc]
  simpa only [Screen, h] using hk

private theorem physicalSource_signedScreen {a : ℝ} (ha : 0 < a) (u : screened) :
    ∀ᵐ k ∂volume, ∀ i, physicalSource a (signedScreen u) k i =
      legSign i * physicalSource a u k i := by
  have ha' : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) ha').ae
      (momentumAmp_signedLeg (u : ComponentSpace Component))] with k hk
  intro i
  change ∀ i, momentumAmp (signedLeg (u : ComponentSpace Component))
      ((a / (2 * Real.pi)) • k) i =
    legSign i * momentumAmp u ((a / (2 * Real.pi)) • k) i at hk
  simp only [physicalSource, PressureFillingOneParticle.physicalAmp, dilate, signedScreen, hk i,
    mul_left_comm]

private theorem orderedWave_sign {n : ℕ} {f g : Fin n → Amp}
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume)
    (hg : ∀ j i, MemLp (fun k => g j k i) 2 volume)
    (h : ∀ j, ∀ᵐ k ∂volume, ∀ i, g j k i = legSign i * f j k i) :
    sectorSign n (orderedWave f hf) = orderedWave g hg := by
  have hLeg : ∀ᵐ k : Shell n ∂volume, ∀ j, ∀ i, g j (k j) i = legSign i * f j (k j) i :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae (h j)
  apply ambient_eq
  have hRepF : sectorRep (orderedWave f hf) =ᵐ[volume] productSector f :=
    ambientWave_rep (productSector f) (product_mem_of_memLp hf)
  have hRepG : sectorRep (orderedWave g hg) =ᵐ[volume] productSector g :=
    ambientWave_rep (productSector g) (product_mem_of_memLp hg)
  filter_upwards [sectorSign_ae n (orderedWave f hf), hRepF, hRepG, hLeg] with k hs hf' hg' hk
  funext σ
  rw [hs σ, congrFun hf' σ, congrFun hg' σ]
  change (∏ j, legSign (σ j)) * (∏ j, f j (k j) (σ j)) = ∏ j, g j (k j) (σ j)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (hk j (σ j)).symm

private def signedWord {n : ℕ} (u : ScreenWord n) : ScreenWord n := signedScreen ∘ u

private theorem momentumSynthesis_sign {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ScreenWord n →₀ ℂ) :
    sectorSign n (momentumSynthesis ha n z) =
      momentumSynthesis ha n (Finsupp.lmapDomain ℂ ℂ signedWord z) := by
  have he : (momentumSynthesis ha n).comp (Finsupp.lmapDomain ℂ ℂ signedWord) =
      (sectorSign n).toLinearMap.comp (momentumSynthesis ha n) := by
    unfold momentumSynthesis
    apply Finsupp.lmapDomain_linearCombination
    intro u
    exact orderedWave_sign (fun j => (physicalAmp_valid ha (u j)).1)
      (fun j => (physicalAmp_valid ha (signedWord u j)).1)
      (fun j => physicalSource_signedScreen ha (u j))
  exact (DFunLike.congr_fun he z).symm

private theorem positionSynthesis_sign (n : ℕ) (z : ScreenWord n →₀ ℂ) :
    sectorSign n (positionSynthesis n z) =
      positionSynthesis n (Finsupp.lmapDomain ℂ ℂ signedWord z) := by
  have he : (positionSynthesis n).comp (Finsupp.lmapDomain ℂ ℂ signedWord) =
      (sectorSign n).toLinearMap.comp (positionSynthesis n) := by
    unfold positionSynthesis
    apply Finsupp.lmapDomain_linearCombination
    intro u
    exact orderedWave_sign (fun j i => Lp.memLp ((u j : ComponentSpace Component) i))
      (fun j i => Lp.memLp ((signedWord u j : ComponentSpace Component) i))
      (fun j => positionAmp_signedLeg (u j))
  exact (DFunLike.congr_fun he z).symm

private theorem momentumClosure_sign {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MapsTo (sectorSign n) (momentumClosure ha n) (momentumClosure ha n) := by
  have hClosed : IsClosed (momentumClosure ha n : Set (PositionSector n)) :=
    (LinearMap.range (momentumSynthesis ha n)).isClosed_topologicalClosure
  change closure (Set.range (momentumSynthesis ha n)) ⊆
    (sectorSign n) ⁻¹' (momentumClosure ha n : Set (PositionSector n))
  apply closure_minimal _ (hClosed.preimage (sectorSign n).continuous)
  rintro _ ⟨z, rfl⟩
  change sectorSign n (momentumSynthesis ha n z) ∈ momentumClosure ha n
  rw [momentumSynthesis_sign]
  exact (LinearMap.range (momentumSynthesis ha n)).le_topologicalClosure (LinearMap.mem_range_self _ _)

private theorem projection_sign {a : ℝ} (ha : 0 < a) (n : ℕ) (u : PositionSector n) :
    (momentumClosure ha n).starProjection (sectorSign n u) =
      sectorSign n ((momentumClosure ha n).starProjection u) := by
  let K := momentumClosure ha n
  apply K.eq_starProjection_of_mem_of_inner_eq_zero
  · exact momentumClosure_sign ha n (K.starProjection_apply_mem u)
  · intro w hw
    rw [← map_sub]
    have h := (sectorSignIsometry n).inner_map_map (u - K.starProjection u) (sectorSign n w)
    change ⟪sectorSign n (u - K.starProjection u), sectorSign n (sectorSign n w)⟫_ℂ =
      ⟪u - K.starProjection u, sectorSign n w⟫_ℂ at h
    rw [sectorSign_involutive n w] at h
    exact h.trans (K.starProjection_inner_eq_zero u _ (momentumClosure_sign ha n hw))

private theorem chart_sign_of_mem {a : ℝ} (ha : 0 < a) (n : ℕ) {u : PositionSector n}
    (hu : u ∈ momentumClosure ha n) :
    chart ha n (sectorSign n u) = sectorSign n (chart ha n u) := by
  have h : closure (Set.range (momentumSynthesis ha n)) ⊆
      {w | chart ha n (sectorSign n w) = sectorSign n (chart ha n w)} := by
    apply closure_minimal _ (isClosed_eq ((chart ha n).continuous.comp (sectorSign n).continuous)
      ((sectorSign n).continuous.comp (chart ha n).continuous))
    rintro _ ⟨z, rfl⟩
    exact (congrArg (chart ha n) (momentumSynthesis_sign ha n z)).trans
      ((chart_synthesis ha n _).trans ((positionSynthesis_sign n z).symm.trans
        (congrArg (sectorSign n) (chart_synthesis ha n z).symm)))
  exact h hu

private theorem chart_project {a : ℝ} (ha : 0 < a) (n : ℕ) (u : PositionSector n) :
    chart ha n ((momentumClosure ha n).starProjection u) = chart ha n u := by
  change chartIsometry ha n ((momentumClosure ha n).orthogonalProjectionOnto
    (↑((momentumClosure ha n).orthogonalProjectionOnto u) : PositionSector n)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

private theorem chart_sign {a : ℝ} (ha : 0 < a) (n : ℕ) (u : PositionSector n) :
    chart ha n (sectorSign n u) = sectorSign n (chart ha n u) := by
  rw [← chart_project ha n (sectorSign n u), projection_sign,
    chart_sign_of_mem ha n ((momentumClosure ha n).starProjection_apply_mem u), chart_project]

private theorem momentumSector_sign {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    momentumSector (visitSectors x) n (x.θ.boundary.symmetry.sign v) =
      sectorSign n (momentumSector (visitSectors x) n v) := by
  apply ambient_eq
  let T := x.θ.boundary.symmetry
  have h (w : x.H.E) : sectorRep (momentumSector (visitSectors x) n w) =ᵐ[volume] x.F.wave n w :=
    ambientWave_rep (x.F.wave n w) (x.F.valid n w).1
  filter_upwards [h (T.sign v), h v, sectorSign_ae n (momentumSector (visitSectors x) n v),
    RowSign.wave_sign T n v] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₃ σ, congrFun h₁ σ, congrFun h₂ σ]
  exact h₄ σ

/-- Scalar sign preserves the norm of the physical fixed-degree exterior read. -/
theorem test_sign_norm {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : ℝ) (n : ℕ) (v : x.H.E) :
    ‖test x hℓ e n (x.θ.boundary.symmetry.sign v)‖ = ‖test x hℓ e n v‖ := by
  change ‖exterior e n (chart hℓ n
    (momentumSector (visitSectors x) n (x.θ.boundary.symmetry.sign v)))‖ = _
  rw [momentumSector_sign, chart_sign, exterior_sectorSign, sectorSign_norm]
  rfl

/-- Either actual scalar parity projection contracts the same exterior test. -/
theorem test_parity_le {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : ℝ) (n : ℕ) (s : Bool) (v : x.H.E) :
    ‖test x hℓ e n (RowSign.parity x.θ.boundary.symmetry s v)‖ ≤ ‖test x hℓ e n v‖ := by
  let A := test x hℓ e n
  let T := x.θ.boundary.symmetry
  have hs : ‖RowSign.eigenvalue s‖ = 1 := by cases s <;> simp [RowSign.eigenvalue]
  have hh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  change ‖A (RowSign.parity T s v)‖ ≤ ‖A v‖
  rw [RowSign.parity_apply, map_smul, map_add, map_smul, norm_smul, hh]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖A v‖ + ‖RowSign.eigenvalue s • A (T.sign v)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖A v‖ := by
      rw [norm_smul, hs, one_mul, test_sign_norm x hℓ e n v]
      ring


end QG.Scalar.Binding.PrivateSignExterior
