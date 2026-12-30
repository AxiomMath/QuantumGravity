import QG.Scalar.Fields.Flight.Screen.FlightFramePair
import QG.Scalar.Fields.Flight.Columns.FlightFramePosition
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSite

/-! Apply the inverse frame and its reciprocal graph estimates to the
actual compact tensor. Keep the same coefficients for the signed path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory Canonical QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory.NativePilotAdmission
open private wing_norm_sq from QG.Scalar.Fields.Flight.Screen.FlightFrameWings
open private physical_complex_parseval_sq from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

/-- Only the spatial moment truncated at one is needed to freeze the
logarithm of the leading normalization. -/
def FlightFrameLocalized (y : Space3) (H : ℝ) (z : Amp) : Prop :=
  (∀ k, z k sc = 0) ∧ ∀ i j : Axis, ∃ g : 𝓢(Space3, ℂ),
    (∀ k, z k (tt i j) = faceFlatComplexFourier g k) ∧
    (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ H^2

private theorem frame_site_unit {z : Amp} (hz : Amplitude z) (h : normAmp z = 1)
    (a : Component) (g : 𝓢(Space3, ℂ)) (hg : ∀ k, z k a = faceFlatComplexFourier g k) :
    (∫ x, ‖g x‖^2) ≤ 1 := by
  rw [← physical_complex_parseval_sq]
  simp_rw [← hg]
  have he := wing_norm_sq hz
  rw [h,one_pow] at he
  rw [he]
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Component => ∫ k, ‖z k i‖^2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)

/-- All launch costs precede the resolution, the site and the predicted
frame. The compact source still supplies every order of the polynomial
Gaussian expansion in the same Cartesian coordinates. -/
theorem flight_frame_site (c : Constants) (D : PilotSettings.Design) {b R : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ χ : ContDiffBump (0 : Space3), ∃ a : Space3 → ℂ,
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ x ∈ tsupport a, χ.rOut < ‖x‖) ∧
    (∀ x, ‖x‖ ∈ Icc (3*b/4) (5*b/4) → a x = 1) ∧
    ∃ A > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ P : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ P r j) ∧
    ∃ C ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∃ E ≥ (0:ℝ), ∃ J ≥ (1:ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ y p : Space3,
    b-‖y‖ = D.depth/N → ‖p‖ = 1 → 1-(⟪y,p⟫_ℝ / ‖y‖)^2 = D.grazingSine^2/N →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w ∧
    let v := pilotGrazingLaunchTensor χ a (A:ℂ) l y p
    let m := Real.sqrt (∑ i, ∑ j, ∫ x, ‖v i j x‖^2)
    w/K ≤ m ∧ m ≤ K*w ∧
    ∃ (U W : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * v i j x ∧
        (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ W.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (W,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      FlightFrameLocalized y (C*l⁻¹) z ∧
      (∀ T, StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
        FlightFrameLaunch c T l R M z ∧
        FlightFrameLaunch c T l R M (Complex.I • z) ∧
        normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ J*(l⁻¹)^2 ∧
        normAmp (weightedAmp (Complex.I • z) (fun k => (1+b*‖k‖)⁻¹)) ≤ J*(l⁻¹)^2 ∧
        let f := flightFrameSeed c T l z
        let h := flightFrameSeed c T l (Complex.I • z)
        |(pairAmp (toAmp c f) (toAmp c h)).im - 1| ≤ E*(l⁻¹)^16) ∧
      ∀ r : ℕ,
      (∀ d, (∫ k in {k : Space3 | 1/2*l^2 ≤ ‖k-l^2 • p‖}, ‖z k d‖^2) ≤ (P r 0*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ P r 0*(l⁻¹)^r ∧
      ∃ u : ℕ → (Axis × Axis) → MvPolynomial (Fin 3) ℂ,
      (∀ i ≤ 2*r, ∀ d, (u i d).totalDegree ≤ n r+i*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u i d) h‖ ≤ P r 0) ∧
      ∀ d, ∃ h : 𝓢(Space3, ℂ),
        (∀ x, h x = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u (2*r) d x) ∧
        (∫ x, ‖g d x-h x‖^2) ≤ (P r 0*(l⁻¹)^(2*r+1))^2 ∧
        ∀ j : ℕ, let weight := fun k : Space3 => (1+‖k‖/l^2)^j
        (∫ k, (weight k * ‖faceFlatComplexFourier (g d) k‖)^2) ≤ (P r j)^2 ∧
        (∫ k, (weight k * ‖faceFlatComplexFourier (g d-h) k‖)^2) ≤ (P r j*(l⁻¹)^r)^2 := by
  obtain ⟨χ,a,ha,hc,hs,hOne,A,hA,K,hK,_,_,n,P,hP,hSite⟩ :=
    pilotGrazingLaunchSite c D hb κ hκ
  let H := max (P 16 0) (P 16 8)
  have hH₀ : P 16 0 ≤ H := le_max_left ..
  have hH₈ : P 16 8 ≤ H := le_max_right ..
  obtain ⟨M,hM,E,hE,J,hJ,hPair⟩ := flight_frame_pair c hb hR ((hP 16 0).trans hH₀)
  obtain ⟨C,hC,hPos⟩ := flight_frame_position (n 0) (hP 0 0)
  refine ⟨χ,a,ha,hc,hs,hOne,A,hA,K,hK,n,P,hP,C,hC,M,hM,E,hE,J,hJ,?_⟩
  filter_upwards [hSite] with N hN
  intro i hi y p hy hp hAngle l w
  obtain ⟨hl,hScale,hLo,hHi,U,W,g,z,hg,hSupp,hzEq,hz,hSmooth,hAmp,hUnit,_,_,_,_,hAll⟩ :=
    hN i hi y p hy hp hAngle
  have hFourier (j k : Axis) (v : Space3) := (hz v).2 j k
  refine ⟨hl,hScale,hLo,hHi,U,W,g,z,hg,hSupp,hzEq,hz,hSmooth,hAmp,hUnit,
    ⟨fun k => (hz k).1,?_⟩,?_,hAll⟩
  · obtain ⟨_,_,u,hu,hApprox⟩ := hAll 0
    intro a b
    obtain ⟨f,hf,he,_⟩ := hApprox (a,b)
    refine ⟨g (a,b),hFourier a b,hPos hl y p hp u ?_ (a,b) _ f hf
      (frame_site_unit hAmp hUnit _ _ (hFourier a b)) ?_⟩
    · simpa only [zero_mul,add_zero] using hu 0 (by decide)
    · simpa only [mul_zero,zero_add,pow_one] using he
  intro T hT hI
  obtain ⟨hTail,_,u,_,hGraph⟩ := hAll 16
  refine hPair hl hT hI hp hSmooth hAmp hUnit ?_ ?_
  · rintro (⟨a,b⟩ | ⟨⟩)
    · obtain ⟨_,_,_,h⟩ := hGraph (a,b)
      change (∫ k, ((1+‖k‖/l^2)^8 * ‖z k (tt a b)‖)^2) ≤ H^2
      simp_rw [hFourier]
      exact (h 8).1.trans (pow_le_pow_left₀ (zero_le_one.trans (hP 16 8)) hH₈ _)
    · have he (k) : z k (Sum.inr ()) = 0 := (hz k).1
      simpa only [he,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] using sq_nonneg H
  · intro d
    have h16 := zero_le_one.trans (hP 16 0)
    exact (hTail d).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hH₀ (by positivity)) 2)

end QG.Scalar.Fields
