import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingGeneratorRow
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScalarShift
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExpansion
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesMoments
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingProject

/-! Propagate a supplied Cartesian launch and project both its time derivative
and its left Fourier action by the same physical screen. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MeasureTheory ScalarModel Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open scoped Matrix SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "Env" => 𝓢(Space3, ℂ)
local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

/-- One signed trajectory. The raw series f, its left action D, and the
two projected amplitudes m and A use the same envelopes and symbol.
At zero, the raw Schwartz field is the specified launch expansion. -/
def PilotGrazingSeriesEvolution (l Δ K : ℝ) (n r : ℕ) (S : ℕ × ℕ → ℝ)
    (y p : ℝ → Space3) (F : ℝ → Phase → ℂ) (G : ℝ → Component → Component → Phase → ℂ)
    (Z : ℝ → Mat) (z : Amp) (u : ℕ → Component → Poly) (f₀ : Component → Env)
    (q : ℝ → ℕ → Component → Poly) (m w : ℝ → amplitudeSpace) : Prop :=
  (∀ e ≤ 2*r, q 0 e = u e ∧ (∀ t a, (q t e a).totalDegree ≤ n+e*(2*r+2)) ∧
    ∀ t ∈ Icc (-Δ) Δ, ∀ a h, ‖coeff h (q t e a)‖ ≤ K ∧
      DifferentiableAt ℝ (fun s => coeff h (q s e a)) t) ∧
  (∀ t ∈ Icc (-Δ) Δ, q t 0 sc = 0) ∧
  ∀ t ∈ Ioo (-Δ) Δ, HasDerivAt m (w t) t ∧
    ∃ (A : amplitudeSpace) (g : ℕ → Component → Env) (f D : Component → Env),
      ‖Complex.I • w t - A‖ ≤ K*(l⁻¹)^(2*r+1) ∧ ‖Complex.I • w t - A‖ ≤ K*(l⁻¹)^10 ∧
      (∀ e ≤ 2*r, ∀ a, (∀ x : Space3, g e a x = pilotGrazingEval (Z t) (q t e a) (fun i => x i)) ∧
        ∀ i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) ∧
      (∀ a x, f a x = pilotGrazingSeries l (y t) (p t) (Z t) (q t) (2*r) a x) ∧
      (∀ a k, faceFlatComplexFourier (f a) k =
        (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) (y t) *
          ∑ e ∈ Finset.range (2*r+1), ((l⁻¹:ℝ):ℂ)^e *
            faceFlatComplexFourier (g e a) (l⁻¹ • (k-l^2 • p t))) ∧
      (∀ a x, D a x = pilotGrazingLeftRow l (y t) (p t)
        (fun b v => l^2 • (if a = b then F t v else 0) + G t a b v) f x) ∧
      Amplitude (frameRep (m t).val) ∧ Amplitude (frameRep A.val) ∧
      (∀ᵐ k ∂volume, frameRep (m t).val k =
        radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)) ∧
      (∀ᵐ k ∂volume, frameRep A.val k =
        radialMeshFibreProjection k (fun a => faceFlatComplexFourier (D a) k)) ∧
      (t = 0 → f = f₀ ∧ ∀ a, let E := ∫ k,
          ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f a) k‖)^2
        E ≤ (K*(l⁻¹)^r)^2 ∧ E ≤ (K*(l⁻¹)^16)^2) ∧
      ∀ P > (0:ℝ), ∀ W : Set Space3, MeasurableSet W →
        ((∀ x ∈ W, P ≤ l * ‖x-y t‖) →
          ∀ a, (∫ x in W, ((1+l * ‖x-y t‖)^1 * ‖f a x‖)^2) ≤ (K/P^r)^2) ∧
        ((∀ k ∈ W, P ≤ l⁻¹ * ‖k-l^2 • p t‖) →
          (∀ a, (∫ k in W, ((1+‖k‖/l^2)^1 * ‖faceFlatComplexFourier (f a) k‖)^2) ≤ (K/P^r)^2) ∧
          ∀ a, (∫ k in W, ‖frameRep (m t).val k a‖^2) ≤ (K/P^r)^2)

/-- For the scalar row the leading transport can be diagonal, or its
off-diagonal central entries can be of order at most the inverse scale. -/
abbrev PilotGrazingCentralEntry (small : Bool) (l : ℝ) (z : ℂ) : Prop :=
  match small with
  | false => z = 0
  | true => ‖z‖ ≤ l⁻¹

/-- The constants precede the input tensor, its particular expansion,
the ray, and all matrix entries of the lower symbol. Absorbing the
leading scalar polynomial into the next order preserves the whole
Schwartz function, including its projected derivative and left action. -/
theorem pilotGrazingProjectedSeries (n r : ℕ) (hr : 16 ≤ r) {c R H Δ : ℝ}
    (hc : 0 < c) (hR : 1 ≤ R) (hH : 1 ≤ H) (hΔ : 0 < Δ)
    (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i) (small : Bool := false) :
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p v w : ℝ → Space3)
      (F : ℝ → Phase → ℂ) (G : ℝ → Component → Component → Phase → ℂ) (A B C Z : ℝ → Mat),
    Z 0 = Complex.I • 1 → (∀ t ∈ Icc (-Δ) Δ, 1/4 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 4) →
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-Δ) Δ) ∧
      ContinuousOn (fun t => C t i j) (Icc (-Δ) Δ)) →
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) (Icc (-Δ) Δ)) →
    (∀ i < 2*r, ∀ h : PilotGrazingPair (2*r), ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-Δ) Δ)) →
    (∀ t ∈ Icc (-Δ) Δ, HasDerivAt y (v t) t ∧ HasDerivAt p (w t) t ∧
      PilotGrazingSymbolBounds l c (2*r) 2 order T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c (2*r) 0 order T (G t a d)) ∧
      PilotGrazingHamiltonJets (F t) (p t) (v t) (w t) (A t) (B t) (C t) ∧
      (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) →
    (∀ t ∈ Icc (-Δ) Δ, ∀ d, d ≠ sc → PilotGrazingCentralEntry small l (G t sc d 0)) →
    ∀ (z : Amp) (u : ℕ → Component → Poly) (f₀ : Component → Env),
    u 0 sc = 0 →
    (∀ i ≤ 2*r, ∀ a, (u i a).totalDegree ≤ n+i*(2*r+2) ∧ ∀ h, ‖coeff h (u i a)‖ ≤ R) →
    (∀ a x, f₀ a x = pilotGrazingSeries l (y 0) (p 0) (Complex.I • (1 : Mat)) u (2*r) a x) →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f₀ a) k‖)^2) ≤ (H*(l⁻¹)^r)^2) →
    ∃ q m w', PilotGrazingSeriesEvolution l Δ K n r S y p F G Z z u f₀ q m w' := by
  obtain ⟨π,_,valid,project,formula⟩ := flight_grazing_project
  obtain ⟨L,hL,S,hS,solve⟩ :=
    pilotGrazingSeries_propagation_row Component n (2*r) 1 r hc hR hΔ order
      (by norm_num : (0:ℝ) ≤ 4) T hT
  obtain ⟨S',hS',expand⟩ := pilotGrazingSeriesExpansion Component n (2*r)
    (R := max R (L+L)) (hR.trans (le_max_left ..))
  let C₀ := Real.sqrt (Fintype.card Component)
  let K := max (max H (L+L)) (C₀*L)
  have hLL : L+L ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hLK : L ≤ K := (le_add_of_nonneg_right (zero_le_one.trans hL)).trans hLL
  have hHK : H ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hCL : C₀*L ≤ K := le_max_right ..
  have hK := hL.trans hLK
  refine ⟨K,hK,S',hS',?_⟩
  intro l hl y p v w F G A B C Z hZ hp hBC hd hD hData hRow z u f₀ hu hPoly hInit hGraph
  have hl₀ := zero_lt_one.trans_le hl
  have hInv : 0 ≤ l⁻¹ := by positivity
  have hSmall := inv_le_one_of_one_le₀ hl
  have hSmallRow : ∀ t ∈ Icc (-Δ) Δ, ∀ d, d ≠ sc → ‖G t sc d 0‖ ≤ l⁻¹ := by
    intro t ht d hd'
    have h := hRow t ht d hd'
    cases small
    · change G t sc d 0 = 0 at h
      rwa [h,norm_zero]
    · exact h
  obtain ⟨q,hq,⟨_,hScaled⟩,U,W,path⟩ := solve hl y p v w F G A B C Z u
    (fun t ht => (hp t ht).2) hBC hd hD hData hPoly
  obtain ⟨q',hq',hSc,hSum⟩ := pilotGrazingScalarShift hl (by omega : 1 ≤ 2*r)
    hL hL q u sc hu hq (hScaled sc hu hSmallRow)
  let m (s : ℝ) := π (fun a => U a s)
  let w' (s : ℝ) := π (fun a => W a s)
  refine ⟨q',m,w',fun e he => ?_,fun t _ => hSc t,?_⟩
  · obtain ⟨hStart,degree,bounds⟩ := hq' e he
    exact ⟨hStart,degree,fun t ht a h => ⟨((bounds t ht a h).1).trans hLL,(bounds t ht a h).2⟩⟩
  intro t ht
  obtain ⟨g,hg,raw⟩ := path t ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨_,_,hF,hG,_,_,hSym,hEntries,_,hImag⟩ := hData t ht'
  choose D₀ hD₀ hErr using fun a => (raw a).2.1
  choose f hf hfEq hFourier hTail using fun a => (raw a).2.2
  have hfEq' (a : Component) (x : Space3) :
      f a x = pilotGrazingSeries l (y t) (p t) (Z t) (q' t) (2*r) a x :=
    (hfEq a x).trans (hSum t (y t) (p t) (Z t) a x).symm
  obtain ⟨g',hg',hFourier'⟩ := expand hl (y t) (p t) (Z t) (q' t) f hSym
    (fun i j => (hEntries i j).2.2.trans (le_max_left ..)) hImag
    (fun e he a => ⟨(hq' e he).2.1 t a,fun h =>
      ((hq' e he).2.2 t ht' a h).1.trans (le_max_right ..)⟩) hfEq'
  choose D hD' using pilotGrazingGeneratorRow hl hc (2*r) order T hT S hS (y t) (p t)
    (F t) (G t) hF hG g f (fun i hi a => (hg i hi a).2) hFourier
  have hDEq (a : Component) : ⇑(D₀ a) =ᵐ[volume] D a := by
    filter_upwards [hD₀ a] with x hx
    rw [hx,hD' a x]
    exact (pilotGrazingSymbolAction hl₀ (y t) (p t) (F t) (G t)
      (grazingIntegrated_temperate hl hT _ hF) (fun a b => grazingIntegrated_temperate hl hT _ (hG a b))
      (2*r) g f hFourier a x).symm
  obtain ⟨deriv,error⟩ := project U (fun a => W a t) D₀ t (L*(l⁻¹)^(2*r+1))
    (mul_nonneg (zero_le_one.trans hL) (pow_nonneg hInv _)) (fun a => ⟨(raw a).1,hErr a⟩)
  have bound : ‖Complex.I • w' t - π D₀‖ ≤ K*(l⁻¹)^(2*r+1) := by
    refine error.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCL (by positivity)
  obtain ⟨hProjected,hOutside⟩ := formula (fun a => U a t) f hf
  refine ⟨deriv,π D₀,g',f,D,bound,bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hInv hSmall (by omega)) (zero_le_one.trans hK)),
    hg',hfEq',hFourier',hD',valid _,valid _,hProjected,(formula D₀ D hDEq).1,?_,?_⟩
  · intro ht₀
    subst t
    have hEq : f = f₀ := by
      funext a
      apply SchwartzMap.ext
      intro x
      rw [hfEq,hInit,hZ,pilotGrazingSeries,pilotGrazingSeries]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(hq e (Nat.le_of_lt_succ (Finset.mem_range.mp he))).1]
    refine ⟨hEq,?_⟩
    rw [hEq]
    intro a E
    have err : E ≤ (K*(l⁻¹)^r)^2 := (hGraph a).trans
      (pow_le_pow_left₀ (by have := zero_le_one.trans hH; positivity)
        (mul_le_mul_of_nonneg_right hHK (pow_nonneg hInv _)) _)
    exact ⟨err,err.trans (pow_le_pow_left₀ (by have := zero_le_one.trans hK; positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hInv hSmall hr) (zero_le_one.trans hK)) _)⟩
  · intro P hP V hV
    have hL₀ := zero_le_one.trans hL
    have larger : (L/P^r)^2 ≤ (K/P^r)^2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hLK (by positivity)) _
    refine ⟨fun h a => ((hTail a P hP V hV).1 h).trans larger,fun h =>
      ⟨fun a => ((hTail a P hP V hV).2 h).trans larger,?_⟩⟩
    have unweighted (a : Component) :
        (∫ k in V, ‖faceFlatComplexFourier (f a) k‖^2) ≤ (L/P^r)^2 := by
      refine le_trans ?_ ((hTail a P hP V hV).2 h)
      let ψ := faceFlatComplexFourier (f a)
      have hψ := (ψ.memLp 2 volume).integrable_norm_pow (by decide)
      obtain ⟨_,_,moments⟩ := pilotGrazingSeries_moments (2*r) S hS
        (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1/4) 1 0
      obtain ⟨hlo,hhi⟩ := hp t (Ioo_subset_Icc_self ht)
      have hMom : Integrable (fun k => ((1+‖k‖/l^2)^1 * ‖ψ k‖)^2) := by
        simpa only [pow_zero,one_mul] using (moments hl (y t) (p t) (fun i => g i a)
          hlo hhi (fun i hi => (hg i hi a).2) (f a) (hFourier a)).1
      exact setIntegral_mono_on hψ.integrableOn hMom.integrableOn hV fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
          (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) _
    intro a
    refine (hOutside V hV unweighted a).trans ?_
    rw [← mul_div_assoc]
    exact pow_le_pow_left₀ (by have : 0 ≤ C₀ := Real.sqrt_nonneg _; positivity)
      (div_le_div_of_nonneg_right hCL (by positivity)) _

end QG.Scalar.Measurements.Stations
