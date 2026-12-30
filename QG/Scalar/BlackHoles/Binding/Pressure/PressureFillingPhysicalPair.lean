import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedOffsets
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMotionOffsets
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRigidMotion
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedCross
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert

/-! The retained positive half and its mate are polar normalized in the
original one-particle Fock carrier with exact common frequency support. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPhysicalPair

set_option synthInstance.maxHeartbeats 150000

open QG.ScalarModel.BH (frequency)
open QG.Canonical.BodyPlacement (Supported)
open PressureFillingSemiclassical (Spatial exteriorProjection realMultiplier_ae realMultiplier_norm)
open PressureFillingWeylFlight (scalarFlight scalarFlight_read scalarFlight_norm flightPhase flightPhase_angular)
open QG.Recognition (wave)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open PressureFillingOneParticle (screened momentumAmp embed embed_band retained_le_screened)
open PressureFillingPhysicalMotion (screenedMate screenedMotion screenedMotion_refl_apply embed_mate)
open PressureFillingGateCovariance (componentMotion componentRealMate componentRealMate_apply
  fourier_positionConjugation_ae)
open PressureFillingWeylConjugateMotion (positionMotion positionConjugation)
open PressureFillingPairedPolar (pairHilbert pairMate pairSynthesis finiteMate finiteMate_involutive
  pairSynthesis_gram pair_polar_gram side polar_cross_motion)
open PressureFillingNeutralSpectral (rotation spatial translation)
open PressureFillingRigidMotion (embed_rotation_translation embed_rotation_translation_mate)
open private sectors from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
open private positionMotion_ae positionConjugation_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
open private exteriorIndicator_measurable exteriorIndicator_bound from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private pairSynthesis_apply reflected_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

/-- The retained finite subspace with its induced Hilbert structure. -/
abbrev retainedHilbert (E : Submodule ℂ (ComponentSpace Component)) [FiniteDimensional ℂ E] : Hilbert where
  E := E
  separable := by
    let I := (stdOrthonormalBasis ℂ E).repr.symm
    exact I.surjective.denseRange.separableSpace I.continuous

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)

/-- The retained half, in the original Fock sector at the fixed physical chart. -/
def physicalHalf {c : Constants} (x : Realized c) {A : ℝ} (hA : 0 < A)
    {E : Submodule ℂ (ComponentSpace Component)} [FiniteDimensional ℂ E]
    (hE : E ≤ screened) : Iso (retainedHilbert E) x.H := by
  let I : E →ₗᵢ[ℂ] screened :=
    { toLinearMap := Submodule.inclusion hE, norm_map' := fun _ => rfl }
  exact (embed x (mul_pos hA (length_pos c))).comp I

private theorem supported_add {c : Constants} (x : Realized c)
    {v w : x.H.E} {test : ∀ n, Shell n → Spins n → Prop}
    (hv : Supported x v test) (hw : Supported x w test) : Supported x (v + w) test := by
  intro n
  filter_upwards [hv n, hw n, (sectors x).wave_add n v w] with k h₁ h₂ h₃
  intro σ hσ
  by_contra ht
  have hvz : x.F.wave n v k σ = 0 := by by_contra! h; exact ht (h₁ σ h)
  have hwz : x.F.wave n w k σ = 0 := by by_contra! h; exact ht (h₂ σ h)
  apply hσ
  rw [show x.F.wave n (v + w) k = x.F.wave n v k + x.F.wave n w k from h₃]
  simp only [Pi.add_apply, hvz, hwz, add_zero]

private theorem mate_annular {K α β : ℝ} (u : screened)
    (h : ∀ᵐ p ∂volume, let k := (K / (2 * Real.pi))⁻¹ • p
      (¬ (α < ‖k‖ ∧ ‖k‖ < β) → momentumAmp u p = 0)) :
    ∀ᵐ p ∂volume, let k := (K / (2 * Real.pi))⁻¹ • p
      (¬ (α < ‖k‖ ∧ ‖k‖ < β) → momentumAmp (screenedMate u) p = 0) := by
  have hRead (i : Component) := fourier_positionConjugation_ae ((u : ComponentSpace Component) i)
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h,
    ae_all_iff.mpr hRead] with p hp hM
  change (¬ (α < ‖(K / (2 * Real.pi))⁻¹ • p‖ ∧ ‖(K / (2 * Real.pi))⁻¹ • p‖ < β) → _)
  intro hOut
  have hNeg : momentumAmp u (-p) = 0 := hp (by simpa only [smul_neg, norm_neg] using hOut)
  funext i
  change (𝓕 (componentRealMate u i) : Spatial) p = 0
  rw [componentRealMate_apply, hM i]
  have hZero : (𝓕 ((u : ComponentSpace Component) i) : Spatial) (-p) = 0 := congrFun hNeg i
  rw [hZero, map_zero]

private theorem componentMotion_zero (u : screened) :
    componentMotion (LinearIsometryEquiv.refl ℝ Space3) 0 u = (u : ComponentSpace Component) := by
  apply PiLp.ext
  intro i
  change (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) 0 u).val i = _
  rw [screenedMotion_refl_apply]
  apply Lp.ext
  exact (positionMotion_ae (LinearIsometryEquiv.refl ℝ Space3) 0 _).mono
    (fun _ h => by dsimp only at h; rw [sub_zero] at h; exact h)

private theorem half_mate_cross {c : Constants} (x : Realized c) {A : ℝ} (hA : 0 < A)
    {E : Submodule ℂ (ComponentSpace Component)} [FiniteDimensional ℂ E] (hE : E ≤ screened)
    {e : ℝ} (hCross : ∀ u v : E,
      ‖⟪(u : ComponentSpace Component), componentMotion (LinearIsometryEquiv.refl ℝ Space3) 0
        (componentRealMate v)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) :
    ∀ u v : E, ‖⟪physicalHalf x hA hE u,
      bindingRealFockMate x.θ.boundary.symmetry (physicalHalf x hA hE v)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖ := by
  intro u v
  let w : screened := ⟨v, hE v.property⟩
  let z : screened := ⟨u, hE u.property⟩
  let hL := mul_pos hA (length_pos c)
  change ‖⟪embed x hL z, x.θ.boundary.symmetry.mate (embed x hL w)⟫_ℂ‖ ≤ _
  rw [← embed_mate x hL w, (embed x hL).inner_map_map, Submodule.coe_inner]
  have h := hCross u v
  change ‖⟪(u : ComponentSpace Component), componentMotion (LinearIsometryEquiv.refl ℝ Space3) 0
    ((screenedMate w : screened) : ComponentSpace Component)⟫_ℂ‖ ≤ _ at h
  rw [componentMotion_zero (screenedMate w)] at h
  exact h

private theorem half_rigid_mate_cross {c : Constants} (x : Realized c) {A : ℝ} (hA : 0 < A)
    {E : Submodule ℂ (ComponentSpace Component)} [FiniteDimensional ℂ E] (hE : E ≤ screened)
    (g : VacancySO3) (z : Space3) {e : ℝ}
    (hCross : ∀ u v : E,
      ‖⟪(u : ComponentSpace Component), componentMotion (spatial g)
        (spatial g (-(c.length / (A * c.length)) • z)) (componentRealMate v)⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) :
    ∀ u v : E, ‖⟪physicalHalf x hA hE u,
      rotation x g (translation x z
        (bindingRealFockMate x.θ.boundary.symmetry (physicalHalf x hA hE v)))⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖ := by
  intro u v
  let w : screened := ⟨v, hE v.property⟩
  let q : screened := ⟨u, hE u.property⟩
  let hL := mul_pos hA (length_pos c)
  change ‖⟪embed x hL q, rotation x g
    (translation x z (x.θ.boundary.symmetry.mate (embed x hL w)))⟫_ℂ‖ ≤ _
  rw [← embed_mate x hL w, embed_rotation_translation x hL, (embed x hL).inner_map_map,
    Submodule.coe_inner]
  exact hCross u v

private def gramDefect {H K : Hilbert} (V : H.E →L[ℂ] K.E) : ℝ :=
  ‖V.adjoint.comp V - 1‖

/-- Polar normalization is performed on the original one-particle Fock
columns. It keeps the exact annulus, intertwines the bank-swapping real
mate, and its error obeys every available cross-pairing bound on the same
output. -/
theorem physical_retained_polar {c : Constants} (x : Realized c) {A K α β : ℝ}
    (hA : 0 < A) (hK : 0 < K) {E : Submodule ℂ (ComponentSpace Component)}
    [FiniteDimensional ℂ E] (hE : E ≤ screened)
    (hBand : ∀ u : E, ∀ᵐ p ∂volume, let k := (K / (2 * Real.pi))⁻¹ • p
      (¬ (α < ‖k‖ ∧ ‖k‖ < β) → momentumAmp u p = 0))
    {small : ℝ} (hSmall : 0 ≤ small) (hSmall₁ : small < 1)
    (hCross : ∀ u v : E,
      ‖⟪(u : ComponentSpace Component), componentMotion (LinearIsometryEquiv.refl ℝ Space3) 0
        (componentRealMate v)⟫_ℂ‖ ≤ small * ‖u‖ * ‖v‖) :
    let H := retainedHilbert E
    let C := bindingRealFockMate x.θ.boundary.symmetry
    let J := finiteMate H
    let L := physicalHalf x hA hE
    let V := pairSynthesis L J C
    ∃ (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) x.H),
      W.toContinuousLinearMap = V.comp R ∧
      (∀ u, Supported x (W u)
        (fun n k _ => n = 1 ∧ ∀ j, frequency c (k j) ∈ Set.Ioo (α * K / A) (β * K / A))) ∧
      (∀ u, W (pairMate J (finiteMate_involutive H) u) = C (W u)) ∧
      ‖W.toContinuousLinearMap - V‖ ≤ gramDefect (H := pairHilbert H) (K := x.H) V := by
  intro H C J L V
  have hGram : gramDefect (H := pairHilbert H) (K := x.H) V ≤ small := pairSynthesis_gram L J C hSmall
    (half_mate_cross x hA hE hCross)
  have hC : Function.Involutive C := x.θ.boundary.symmetry.involutive
  obtain ⟨R, W, hWV, hErr, hMate⟩ := pair_polar_gram L J C
    (finiteMate_involutive H) hC (hGram.trans_lt hSmall₁)
  refine ⟨R, W, hWV, fun u => ?_, hMate, hErr⟩
  have hWu : W u = V (R u) := DFunLike.congr_fun hWV u
  rw [hWu]
  change Supported x (pairSynthesis L J C (R u)) _
  rw [pairSynthesis_apply, reflected_apply]
  apply supported_add x
  · exact embed_band x hA hK ⟨(R u) false, hE ((R u) false).property⟩ (hBand ((R u) false))
  · let a : E := J ((R u) true)
    let s : screened := ⟨a, hE a.property⟩
    let hL := mul_pos hA (length_pos c)
    change Supported x (x.θ.boundary.symmetry.mate (embed x hL s)) _
    rw [← embed_mate x hL s]
    exact embed_band x hA hK (screenedMate s) (mate_annular s (hBand a))

private theorem conjugation_norm (u : Spatial) : ‖positionConjugation u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [positionConjugation_ae u] with x hx
  rw [hx, Complex.norm_conj]

private theorem scalarFlight_mate (t : ℝ) (u : Spatial) :
    scalarFlight t (positionConjugation u) = positionConjugation (scalarFlight (-t) u) := by
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
  apply Lp.ext
  filter_upwards [scalarFlight_read t (positionConjugation u), fourier_positionConjugation_ae u,
    fourier_positionConjugation_ae (scalarFlight (-t) u),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (scalarFlight_read (-t) u)]
    with p h₁ h₂ h₃ h₄
  change (𝓕 (scalarFlight t (positionConjugation u)) : Spatial) p =
    (𝓕 (positionConjugation (scalarFlight (-t) u)) : Spatial) p
  rw [h₁, h₂, h₃, h₄, map_mul]
  have hphase : conj (flightPhase (-t) (-p)) = flightPhase t p := by
    rw [flightPhase_angular, flightPhase_angular, neg_neg, norm_neg]
    simp [wave, ← Complex.exp_conj, map_ofNat]
  rw [hphase]

private theorem exteriorProjection_mate (r : ℝ) (u : Spatial) :
    exteriorProjection r (positionConjugation u) = positionConjugation (exteriorProjection r u) := by
  apply Lp.ext
  filter_upwards [realMultiplier_ae (exteriorIndicator_measurable r) (exteriorIndicator_bound r)
    (positionConjugation u), realMultiplier_ae (exteriorIndicator_measurable r)
    (exteriorIndicator_bound r) u, positionConjugation_ae u,
    positionConjugation_ae (exteriorProjection r u)] with p h₁ h₂ h₃ h₄
  rw [show exteriorProjection r (positionConjugation u) p = _ from h₁, h₃, h₄,
    show exteriorProjection r u p = _ from h₂, map_mul, Complex.conj_ofReal]

variable {c : Constants} (x : Realized c) {A : ℝ}
variable {E : Submodule ℂ (ComponentSpace Component)} [FiniteDimensional ℂ E]

private def spatialSynthesis (hE : E ≤ screened) (u : (pairHilbert (retainedHilbert E)).E) : screened :=
  ⟨u false, hE (u false).property⟩ +
    screenedMate ⟨finiteMate (retainedHilbert E) (u true), hE (finiteMate (retainedHilbert E) (u true)).property⟩

private theorem embed_spatialSynthesis (hA : 0 < A) (hE : E ≤ screened)
    (u : (pairHilbert (retainedHilbert E)).E) :
    embed x (mul_pos hA (length_pos c)) (spatialSynthesis hE u) =
      pairSynthesis (physicalHalf x hA hE) (finiteMate (retainedHilbert E))
        (bindingRealFockMate x.θ.boundary.symmetry) u := by
  rw [spatialSynthesis, map_add, embed_mate, pairSynthesis_apply, reflected_apply]
  rfl

open PressureFillingOneParticle (spatialRead spatialRead_free)

/-- A uniform one-sided short-flight tail transfers to the entire
simultaneously corrected pair on the original Fock space. -/
theorem physical_pair_exterior (hh : 0 < c.hbar) (hA : 0 < A) (hE : E ≤ screened)
    {b t B e : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ (u : E) i,
      ‖exteriorProjection b (scalarFlight t ((u : ComponentSpace Component) i))‖ ≤ B * ‖u‖)
    (hTailNeg : ∀ (u : E) i,
      ‖exteriorProjection b (scalarFlight (-t) ((u : ComponentSpace Component) i))‖ ≤ B * ‖u‖) :
    let H := retainedHilbert E
    let V := pairSynthesis (physicalHalf x hA hE) (finiteMate H)
      (bindingRealFockMate x.θ.boundary.symmetry)
    ∀ (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) x.H),
      W.toContinuousLinearMap = V.comp R → ‖W.toContinuousLinearMap - V‖ ≤ e →
      ∀ (u : (pairHilbert H).E) (i : Component),
        ‖exteriorProjection b
          (spatialRead x (A * c.length) (x.F.free ((A * c.length) * t) (W u)) i)‖ ≤
            (2 * B + e) * ‖W u‖ := by
  intro H V R W hWV hError u i
  let hL := mul_pos hA (length_pos c)
  let F := embed x hL
  let q := spatialSynthesis hE (R u)
  let p := spatialSynthesis hE u
  let Q := (exteriorProjection b).comp (scalarFlight t)
  have hQ : ‖Q‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [exteriorProjection, one_mul] using mul_le_mul (realMultiplier_norm (exteriorIndicator_measurable b)
      (exteriorIndicator_bound b)) (scalarFlight_norm t) (norm_nonneg _) zero_le_one)
  have hFu : F q = W u := (embed_spatialSynthesis x hA hE (R u)).trans (DFunLike.congr_fun hWV u).symm
  have hFp : F p = V u := embed_spatialSynthesis x hA hE u
  have hRaw : ‖Q ((p : ComponentSpace Component) i)‖ ≤ (2 * B) * ‖u‖ := by
    let v := finiteMate H (u true)
    change ‖Q (((u false : E) : ComponentSpace Component) i +
      componentRealMate (v : ComponentSpace Component) i)‖ ≤ _
    rw [map_add, componentRealMate_apply]
    have ht := hTail (u false) i
    have hn := hTailNeg v i
    change ‖Q (((u false : E) : ComponentSpace Component) i)‖ ≤ _ at ht
    have hMateNorm : ‖Q (positionConjugation ((v : ComponentSpace Component) i))‖ =
        ‖exteriorProjection b (scalarFlight (-t) ((v : ComponentSpace Component) i))‖ := by
      change ‖exteriorProjection b (scalarFlight t (positionConjugation _))‖ = _
      rw [scalarFlight_mate, exteriorProjection_mate, conjugation_norm]
    have hv : ‖v‖ ≤ ‖u‖ := ((finiteMate H).norm_map _).le.trans (PiLp.norm_apply_le u true)
    calc
      _ ≤ ‖Q (((u false : E) : ComponentSpace Component) i)‖ +
          ‖Q (positionConjugation ((v : ComponentSpace Component) i))‖ := norm_add_le _ _
      _ ≤ B * ‖u‖ + B * ‖u‖ := add_le_add
        (ht.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u false) hB))
        ((hMateNorm.le.trans hn).trans (mul_le_mul_of_nonneg_left hv hB))
      _ = _ := by ring
  have hDiff : ‖q - p‖ ≤ e * ‖u‖ := calc
    _ = ‖W u - V u‖ := by rw [← hFu, ← hFp, ← F.map_sub, F.norm_map]
    _ ≤ _ := (W.toContinuousLinearMap - V).le_of_opNorm_le hError u
  have hComp : ‖Q ((q : ComponentSpace Component) i - (p : ComponentSpace Component) i)‖ ≤ e * ‖u‖ :=
    (Q.le_of_opNorm_le hQ _).trans (by
      rw [one_mul]
      exact (PiLp.norm_apply_le ((q - p : screened) : ComponentSpace Component) i).trans hDiff)
  rw [← hFu, spatialRead_free x hL hh t q, hFu, W.norm_map]
  change ‖Q ((q : ComponentSpace Component) i)‖ ≤ _
  calc
    _ = ‖Q ((p : ComponentSpace Component) i) +
        Q ((q : ComponentSpace Component) i - (p : ComponentSpace Component) i)‖ := by
      rw [← map_add]
      congr 2
      abel
    _ ≤ (2 * B) * ‖u‖ + e * ‖u‖ := (norm_add_le _ _).trans (add_le_add hRaw hComp)
    _ = _ := by ring

private theorem paired_finrank (E : Submodule ℂ (ComponentSpace Component)) [FiniteDimensional ℂ E] :
    Module.finrank ℂ (pairHilbert (retainedHilbert E)).E = 2 * Module.finrank ℂ E := by
  rw [(PiLp.continuousLinearEquiv 2 ℂ (fun _ : Bool => E)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp

open scoped Matrix.Norms.Elementwise in
/-- For any fixed design loss, the physical pair attains twice the
one-sided phase count. The same corrected isometry has exact annular
support, the original mate, and rapid short-flight exterior leakage on
its full span, at any positive body scale. -/
theorem physical_attained_pair (hh : 0 < c.hbar) {b α β ξ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hαβ : α < β) (hξ : 0 < ξ) :
    ∃ τ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ ∀ᶠ K : ℝ in atTop,
      ∃ (E : Submodule ℂ (ComponentSpace Component)) (hE : FiniteDimensional ℂ E),
        let H := @retainedHilbert E hE
        2 * ((1 - ξ) * (b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)) * K ^ 3) ≤
          (Module.finrank ℂ (pairHilbert H).E : ℝ) ∧
        ∀ (A : ℝ) (hA : 0 < A), ∃ W : Iso (pairHilbert H) x.H,
          (∀ u, Supported x (W u)
            (fun n k _ => n = 1 ∧ ∀ j, frequency c (k j) ∈ Set.Ioo (α * K / A) (β * K / A))) ∧
          (∀ u, W (pairMate (@finiteMate H hE) (@finiteMate_involutive H hE) u) =
            x.θ.boundary.symmetry.mate (W u)) ∧
          (∀ (N : ℕ) t, |t| ≤ τ → ∀ (u : (pairHilbert H).E) (i : Component),
            ‖exteriorProjection b
              (spatialRead x (A * c.length) (x.F.free ((A * c.length) * t) (W u)) i)‖ ≤
                C N * (K ^ N)⁻¹ * ‖W u‖) ∧
          (∀ (N : ℕ) (g : VacancySO3) (z : Space3), ‖z‖ ≤ ρ * A → ∀ u v : E,
            ‖⟪W (side H false u), rotation x g (translation x z (W (side H true v)))⟫_ℂ‖ ≤
              C N * (K ^ N)⁻¹ * ‖u‖ * ‖v‖) ∧
          (∀ (g : VacancySO3) (z : Space3) (u : (pairHilbert H).E),
            ‖rotation x g (translation x z (W u)) - W u‖ ≤
              2 * (M * K ^ 4 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖ + β * K / A * ‖z‖) * ‖W u‖) ∧
          (∀ u, ∃ p : screened,
            W u = embed x (mul_pos hA (length_pos c)) p) := by
  obtain ⟨r, a, a', δ, ε, d, hr, hrb, hαa, haa', _, hδ, hε, hd, T, hT, hModes⟩ :=
    PressureFillingLocalizedHalf.localized_half_modes hb hα hαβ hξ
  have ha := hα.trans hαa
  have ha' := ha.trans haa'
  have hβ := hα.trans hαβ
  choose B hB hCross using fun N =>
    PressureFillingRetainedCross.filling_retained_motion_mate_cross hr.le ha ha'.le hδ hε hα hβ.le hd N
  obtain ⟨M, hM, hMotion⟩ := PressureFillingMotionOffsets.retained_embed_motion_offset x
    (δ := δ) hr.le ha ha'.le hε hα hβ.le hd
  let ρ := δ / (2 * (a' + 1))
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  let C N := 2 * T N + 3 * B N
  refine ⟨(b - r) / 4, div_pos (sub_pos.mpr hrb) (by norm_num), ρ, hρ, M, hM, C, fun N => by
    exact add_nonneg (mul_nonneg (by norm_num) (hT N)) (mul_nonneg (by norm_num) (hB N)), ?_⟩
  filter_upwards [hModes, eventually_ge_atTop (2 * B 1 + 1)] with K hK hKlarge
  have hK₁ : 1 ≤ K := (by linarith only [hB 1] : 1 ≤ 2 * B 1 + 1).trans hKlarge
  have hKpos : 0 < K := zero_lt_one.trans_le hK₁
  obtain ⟨O⟩ := hK.1
  obtain ⟨E, hFin, hRank, D, hD, hInv, hSupport, hTail⟩ := hK.2 O
  let _ : FiniteDimensional ℂ E := hFin
  let H := retainedHilbert E
  have hSE := retained_le_screened hKpos hβ.le hd O E D hD
  have hBand (u : E) := (hSupport u).mono fun _ h => h.1
  have hRate (N : ℕ) := hCross N K hKpos O E D hD hInv (LinearIsometryEquiv.refl ℝ Space3) 0 (by simpa using (half_pos hδ).le)
  have hHalf : B 1 / K ^ 1 ≤ 1 / 2 := by
    rw [pow_one, div_le_iff₀ hKpos]
    linarith only [hKlarge]
  have hSmall : B 1 / K ^ 1 < 1 := hHalf.trans_lt (by norm_num)
  refine ⟨E, hFin, ?_, ?_⟩
  · rw [paired_finrank, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hRank (by norm_num)
  intro A hA
  obtain ⟨R, W, hWV, hSup, hMate, hErr⟩ := physical_retained_polar x hA hKpos hSE hBand
    (div_nonneg (hB 1) (pow_nonneg hKpos.le _)) hSmall (hRate 1)
  have hGram (N : ℕ) := pairSynthesis_gram (physicalHalf x hA hSE) (finiteMate H)
    (bindingRealFockMate x.θ.boundary.symmetry) (div_nonneg (hB N) (pow_nonneg hKpos.le _))
    (half_mate_cross x hA hSE (hRate N))
  refine ⟨W, hSup, hMate, ?_, ?_, ?_, ?_⟩
  · intro N t ht u i
    have h := physical_pair_exterior x hh hA hSE
      (mul_nonneg (hT N) (inv_nonneg.mpr (pow_nonneg hKpos.le _)))
      (hTail N t ht)
      (hTail N (-t) (by simpa only [abs_neg] using ht)) R W hWV (hErr.trans (hGram N)) u i
    refine h.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [C, div_eq_mul_inv]
    nlinarith [mul_nonneg (hB N) (inv_nonneg.mpr (pow_nonneg hKpos.le N))]
  · intro N g z hz u v
    let y := spatial g (-(c.length / (A * c.length)) • z)
    have hLength : c.length / (A * c.length) = A⁻¹ := by
      field_simp [hA.ne', (length_pos c).ne']
    have hyNorm : ‖y‖ ≤ ρ := by
      dsimp only [y]
      rw [(spatial g).norm_map, norm_smul, norm_neg, hLength,
        Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hA).mpr hz
    have hy : ‖y‖ * (a' + 1) ≤ δ / 2 := calc
      _ ≤ ρ * (a' + 1) := mul_le_mul_of_nonneg_right hyNorm (by positivity)
      _ = _ := by dsimp only [ρ]; field_simp
    let U : Unitary x.H x.H := (translation x z).trans (rotation x g)
    have h := polar_cross_motion (physicalHalf x hA hSE) (finiteMate H)
      (bindingRealFockMate x.θ.boundary.symmetry) W U (hErr.trans (hGram N))
      (half_rigid_mate_cross x hA hSE g z (hCross N K hKpos O E D hD hInv _ y hy)) u v
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [C, div_eq_mul_inv]
    nlinarith [mul_nonneg (hT N) (inv_nonneg.mpr (pow_nonneg hKpos.le N))]

  · intro g z u
    let hL := mul_pos hA (length_pos c)
    let L := physicalHalf x hA hSE
    let U : Unitary x.H x.H := (translation x z).trans (rotation x g)
    let d := M * K ^ 4 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖ + β * K / A * ‖z‖
    have hd₀ : 0 ≤ d := by dsimp only [d]; positivity
    have hComm (v : E) : U (bindingRealFockMate x.θ.boundary.symmetry (L v)) =
        bindingRealFockMate x.θ.boundary.symmetry (U (L v)) :=
      embed_rotation_translation_mate x hL g z ⟨v, hSE v.property⟩
    have hOff (v : E) : ‖U (L v) - L v‖ ≤ d * ‖v‖ := by
      have hLength : c.length / (A * c.length) = A⁻¹ := by
        field_simp [hA.ne', (length_pos c).ne']
      let p : screened := ⟨v, hSE v.property⟩
      change ‖rotation x g (translation x z (embed x hL p)) - embed x hL p‖ ≤ d * ‖v‖
      have h := hMotion K hK₁ O E D hD hInv (A * c.length) hL g z v
      change ‖rotation x g (translation x z (embed x hL p)) - embed x hL p‖ ≤ _ at h
      rw [hLength] at h
      simpa only [d, div_eq_mul_inv] using h
    rw [W.norm_map]
    exact PressureFillingPairedOffsets.polar_motion_offset_half L (finiteMate H)
      (bindingRealFockMate x.θ.boundary.symmetry) R W ((hGram 1).trans hHalf) hWV U hd₀ hComm hOff u

  · intro u
    exact ⟨spatialSynthesis hSE (R u),
      (DFunLike.congr_fun hWV u).trans (embed_spatialSynthesis x hA hSE (R u)).symm⟩

end QG.Scalar.Binding.PressureFillingPhysicalPair
