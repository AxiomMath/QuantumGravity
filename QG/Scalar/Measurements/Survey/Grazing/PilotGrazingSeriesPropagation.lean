import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesStrong
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior
import Mathlib.Analysis.Normed.Group.Bounded

/-! Propagation, the actual Fourier defect and exterior bounds for one signed-interval hierarchy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Set MeasureTheory
open scoped Matrix SchwartzMap ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

/-- An initially empty leading component stays zero for a diagonal central row.
Off-diagonal central entries bounded by `l⁻¹` give a uniform bound after rescaling by `l`. -/
theorem pilotGrazingSeries_propagation_row (τ : Type) [Fintype τ] [DecidableEq τ]
    (n k j r : ℕ) {c R b : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hb : 0 < b) (m : ℕ → ℕ)
    {V : ℝ} (hV : 0 ≤ V) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p v w : ℝ → Space3)
      (F : ℝ → Phase → ℂ) (G : ℝ → τ → τ → Phase → ℂ) (A B C Z : ℝ → Mat)
      (u : ℕ → τ → Poly),
    (∀ t ∈ Icc (-b) b, ‖p t‖ ≤ V) →
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b) b) ∧
      ContinuousOn (fun t => C t i j) (Icc (-b) b)) →
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b) b)) →
    (∀ i < k, ∀ h : PilotGrazingPair k, ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-b) b)) →
    (∀ t ∈ Icc (-b) b, HasDerivAt y (v t) t ∧ HasDerivAt p (w t) t ∧
      PilotGrazingSymbolBounds l c k 2 m T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G t a d)) ∧
      PilotGrazingHamiltonJets (F t) (p t) (v t) (w t) (A t) (B t) (C t) ∧
      (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
    (∀ i ≤ k, ∀ a, (u i a).totalDegree ≤ n+i*(k+2) ∧ ∀ h, ‖coeff h (u i a)‖ ≤ R) →
    ∃ q : ℝ → ℕ → τ → Poly, (∀ i ≤ k, q 0 i = u i ∧
      (∀ t a, (q t i a).totalDegree ≤ n+i*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ a h, ‖coeff h (q t i a)‖ ≤ K ∧
        DifferentiableAt ℝ (fun s => coeff h (q s i a)) t) ∧
    ((∀ a : τ, u 0 a = 0 → (∀ t ∈ Icc (-b) b, ∀ d, d ≠ a → G t a d 0 = 0) →
      ∀ t ∈ Icc (-b) b, q t 0 a = 0) ∧
    (∀ a : τ, u 0 a = 0 → (∀ t ∈ Icc (-b) b, ∀ d, d ≠ a → ‖G t a d 0‖ ≤ l⁻¹) →
      ∀ t ∈ Icc (-b) b, ∀ h, l * ‖coeff h (q t 0 a)‖ ≤ K)) ∧
    ∃ u v : τ → ℝ → Lp ℂ 2 (volume : Measure Space3),
    ∀ t ∈ Ioo (-b) b, ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval (Z t) (q t i d) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) ∧
      ∀ a, HasDerivAt (u a) (v a t) t ∧
      (∃ D : Lp ℂ 2 (volume : Measure Space3),
        (⇑D =ᵐ[volume] fun z =>
          ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t) *
            ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
              pilotGrazingEnvelopeAction l (F t) (G t) (g i) a (l • (z-y t))) ∧
        ‖Complex.I • v a t - D‖ ≤ K * (l⁻¹)^(k+1)) ∧
      ∃ f : 𝓢(Space3, ℂ), (⇑(u a t) =ᵐ[volume] f) ∧
        (∀ z, f z = pilotGrazingSeries l (y t) (p t) (Z t) (q t) k a z) ∧
        (∀ x, faceFlatComplexFourier f x =
          (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-x) (y t) *
            ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (x-l^2 • p t))) ∧
        ∀ P > (0:ℝ), ∀ U : Set Space3, MeasurableSet U →
        ((∀ z ∈ U, P ≤ l * ‖z-y t‖) →
          (∫ z in U, ((1+l * ‖z-y t‖)^j * ‖f z‖)^2) ≤ (K/P^r)^2) ∧
        ((∀ x ∈ U, P ≤ l⁻¹ * ‖x-l^2 • p t‖) →
          (∫ x in U, ((1+‖x‖/l^2)^j * ‖faceFlatComplexFourier f x‖)^2) ≤ (K/P^r)^2) := by
  obtain ⟨Kpath, hKpath, S, hS, solve⟩ :=
    pilotGrazingSeries_path_row τ n k 3 hc hR hb m T hT
  obtain ⟨Cint, _, integrate⟩ := pilotGrazingSeries_integrated τ
  obtain ⟨Aext, hAext, exterior⟩ := pilotGrazingSeries_exterior (τ := τ) k S hS hV j r
  let K := max (max Kpath (Cint * Kpath)) Aext
  have hPathK : Kpath ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hIntK : Cint * Kpath ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hExtK : Aext ≤ K := le_max_right _ _
  refine ⟨K, hKpath.trans hPathK, S, hS, ?_⟩
  intro l hl y p v w F G A B C Z u hp hBC hConstant hCoeff hData hInit
  obtain ⟨q, hq, hRow, hPath⟩ := solve hl y p v w F G A B C Z u hBC hConstant hCoeff hData hInit
  let Bres := Kpath * (l⁻¹)^(k+1)
  have hlInv : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
  have hBres : 0 ≤ Bres := mul_nonneg (zero_le_one.trans hKpath) (pow_nonneg hlInv _)
  have hYcont : ContinuousOn y (Icc (-b) b) :=
    fun t ht => (hData t ht).1.continuousAt.continuousWithinAt
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hYcont
  have strong (a : τ) :=
    pilotGrazingSeries_strong hl hc hBres (le_max_left (0 : ℝ) Ry)
      isOpen_Ioo (convex_Ioo (-b) b) hT S hS y p Z q F G
      (fun t ht => (hRy t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))
      (fun t ht => by
        have ht' : t ∈ Icc (-b) b := Ioo_subset_Icc_self ht
        obtain ⟨_, _, hF, hG, _⟩ := hData t ht'
        exact ⟨hF, hG, hPath t ht'⟩) a
  choose U W hUW using strong
  refine ⟨q, ?_, ⟨hRow.1, fun a hInit hSmall t ht h => (hRow.2 a hInit hSmall t ht h).trans hPathK⟩,
    U, W, ?_⟩
  · intro i hi
    obtain ⟨hInit, hDeg, hTime⟩ := hq i hi
    refine ⟨hInit, hDeg, fun t ht a h => ?_⟩
    obtain ⟨hBound, hDiff⟩ := hTime t ht a h
    exact ⟨hBound.trans hPathK, hDiff⟩
  · intro t ht
    have ht' : t ∈ Icc (-b) b := Ioo_subset_Icc_self ht
    obtain ⟨_, _, hF, hG, _⟩ := hData t ht'
    obtain ⟨g, hg, hResidual⟩ := hPath t ht'
    refine ⟨g, hg, fun a => ?_⟩
    obtain ⟨hu, hv, hDeriv⟩ := hUW a t ht
    refine ⟨hDeriv, ?_, ?_⟩
    · let defect := pilotGrazingSeriesDefect l y p Z q k (F t) (G t) g t a
      obtain ⟨hDefect, hDefectNorm⟩ :=
        integrate hl hc hT hBres y p Z q (F t) (G t) g t a hF hG (hResidual a)
      let D := Complex.I • W a t - hDefect.toLp defect
      refine ⟨D, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_sub (Complex.I • W a t) (hDefect.toLp defect),
          Lp.coeFn_smul Complex.I (W a t), hv, hDefect.coeFn_toLp] with z hz hi hvz hd
        show (Complex.I • W a t - hDefect.toLp defect) z = _
        rw [hz, Pi.sub_apply, hi, Pi.smul_apply, hvz, hd, smul_eq_mul]
        exact sub_sub_cancel _ _
      · change ‖Complex.I • W a t - (Complex.I • W a t - hDefect.toLp defect)‖ ≤ _
        rw [sub_sub_cancel]
        refine hDefectNorm.trans ?_
        dsimp only [Bres]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hIntK (pow_nonneg hlInv _)
    · obtain ⟨f, hf, hFourier, hExterior⟩ := exterior hl (y t) (p t) (Z t) (q t) g (hp t ht') hg a
      refine ⟨f, ?_, hf, hFourier, ?_⟩
      · filter_upwards [hu] with z hz
        exact hz.trans (hf z).symm
      · intro P hP E hE
        have hTail : (Aext/P^r)^2 ≤ (K/P^r)^2 :=
          pow_le_pow_left₀ (div_nonneg hAext (pow_nonneg hP.le _))
            (div_le_div_of_nonneg_right hExtK (pow_nonneg hP.le _)) _
        obtain ⟨hPhysical, hFrequency⟩ := hExterior P hP E hE
        exact ⟨fun h => (hPhysical h).2.trans hTail, fun h => (hFrequency h).2.trans hTail⟩

theorem pilotGrazingSeries_propagation (τ : Type) [Fintype τ] [DecidableEq τ]
    (n k j r : ℕ) {c R b : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hb : 0 < b) (m : ℕ → ℕ)
    {V : ℝ} (hV : 0 ≤ V) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p v w : ℝ → Space3)
      (F : ℝ → Phase → ℂ) (G : ℝ → τ → τ → Phase → ℂ) (A B C Z : ℝ → Mat)
      (u : ℕ → τ → Poly),
    (∀ t ∈ Icc (-b) b, ‖p t‖ ≤ V) →
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b) b) ∧
      ContinuousOn (fun t => C t i j) (Icc (-b) b)) →
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-b) b)) →
    (∀ i < k, ∀ h : PilotGrazingPair k, ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-b) b)) →
    (∀ t ∈ Icc (-b) b, HasDerivAt y (v t) t ∧ HasDerivAt p (w t) t ∧
      PilotGrazingSymbolBounds l c k 2 m T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G t a d)) ∧
      PilotGrazingHamiltonJets (F t) (p t) (v t) (w t) (A t) (B t) (C t) ∧
      (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
    (∀ i ≤ k, ∀ a, (u i a).totalDegree ≤ n+i*(k+2) ∧ ∀ h, ‖coeff h (u i a)‖ ≤ R) →
    ∃ q : ℝ → ℕ → τ → Poly, (∀ i ≤ k, q 0 i = u i ∧
      (∀ t a, (q t i a).totalDegree ≤ n+i*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ a h, ‖coeff h (q t i a)‖ ≤ K ∧
        DifferentiableAt ℝ (fun s => coeff h (q s i a)) t) ∧
    ∃ u v : τ → ℝ → Lp ℂ 2 (volume : Measure Space3),
    ∀ t ∈ Ioo (-b) b, ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval (Z t) (q t i d) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) ∧
      ∀ a, HasDerivAt (u a) (v a t) t ∧
      (∃ D : Lp ℂ 2 (volume : Measure Space3),
        (⇑D =ᵐ[volume] fun z =>
          ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t) *
            ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
              pilotGrazingEnvelopeAction l (F t) (G t) (g i) a (l • (z-y t))) ∧
        ‖Complex.I • v a t - D‖ ≤ K * (l⁻¹)^(k+1)) ∧
      ∃ f : 𝓢(Space3, ℂ), (⇑(u a t) =ᵐ[volume] f) ∧
        (∀ z, f z = pilotGrazingSeries l (y t) (p t) (Z t) (q t) k a z) ∧
        (∀ x, faceFlatComplexFourier f x =
          (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-x) (y t) *
            ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (x-l^2 • p t))) ∧
        ∀ P > (0:ℝ), ∀ U : Set Space3, MeasurableSet U →
        ((∀ z ∈ U, P ≤ l * ‖z-y t‖) →
          (∫ z in U, ((1+l * ‖z-y t‖)^j * ‖f z‖)^2) ≤ (K/P^r)^2) ∧
        ((∀ x ∈ U, P ≤ l⁻¹ * ‖x-l^2 • p t‖) →
          (∫ x in U, ((1+‖x‖/l^2)^j * ‖faceFlatComplexFourier f x‖)^2) ≤ (K/P^r)^2) := by
  obtain ⟨K,hK,S,hS,solve⟩ := pilotGrazingSeries_propagation_row τ n k j r hc hR hb m hV T hT
  refine ⟨K,hK,S,hS,?_⟩
  intro l hl y p v w F G A B C Z u hp hBC hd hD hData hu
  obtain ⟨q,hq,_,hPath⟩ := solve hl y p v w F G A B C Z u hp hBC hd hD hData hu
  exact ⟨q,hq,hPath⟩

end QG.Scalar.Measurements.Stations
