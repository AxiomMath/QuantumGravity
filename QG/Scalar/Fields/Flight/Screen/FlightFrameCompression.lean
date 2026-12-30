import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Fields.Flight.Screen.FlightFrameDual
import QG.Scalar.Fields.Flight.Screen.FlightFrameScreenPair
import QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphPrice

/-! Compress reflected multiplication by a diagonal symbol to the physical
screen. Its exact complex bilinear symmetry makes both projections in
the frame construction act as the identity on this generator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Convolution

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- Physical multiplication by the inverse Fourier transform of the entries
of d, following complex conjugation in spatial coordinates. -/
def FlightFrameKernel (d : Component → Space3 → ℂ) (A : FrameOp) : Prop :=
  ∀ u, ∀ᵐ k ∂volume, frameRep (A u).val k =
    radialMeshFibreProjection k (fun a =>
      radialAngularProductSpectrum (d a) (fun p => conj (frameRep u.val (-p) a)) k)

private theorem frame_compression_fixed {A : FrameOp}
    (h : ∀ u, A (Complex.I • u) = -Complex.I • A u) :
    flightFramePart (A,A) = A := by
  apply ContinuousLinearMap.ext
  intro u
  change (1/4 : ℝ) • ((A u + A u) +
    Complex.I • (A (Complex.I • u) + A (Complex.I • u))) = A u
  rw [h,smul_add Complex.I,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  module

/-- One common moment bound includes the unweighted operator norm.
Projection and symmetrization preserve it, including the scalar slot. -/
theorem flight_frame_compression {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (d : Component → Space3 → ℂ) (hd : ∀ a, Measurable (d a)) (hi : ∀ a, Integrable (d a))
    (h : ∀ a, ∀ j : ℕ, j ≤ 8 →
      let f := fun k : Space3 => (1+b*‖k‖)^j * ‖d a k‖
      Integrable f ∧ lpNorm f 1 volume ≤ D) :
    ∃ A : FrameOp, FlightFrameKernel d A ∧ flightFramePart (A,A) = A ∧
      FlightFrameFactor b (‖radialAngularFactor‖ * D) (A,A) := by
  obtain ⟨U,V,hU,hV,_⟩ := flight_frame_slots
  choose C hC hI hWeight using fun a => flight_frame_convolution (hd a) (hi a)
  let Y : amplitudeSpace →L[ℝ] (Component → FourierLp) := ContinuousLinearMap.pi fun a =>
    (C a).comp ((ContinuousLinearMap.proj a).comp (U.restrictScalars ℝ))
  let A : FrameOp := (V.restrictScalars ℝ).comp Y
  have hA (u) : A u = V (Y u) := rfl
  have hY (u) (a) : Y u a = C a (U u a) := rfl
  have hAx (u) : ∀ᵐ k ∂volume,
      frameRep (A u).val k = radialMeshFibreProjection k (fun a => Y u a k) := hV (Y u)
  have hKernel : FlightFrameKernel d A := by
    intro u
    filter_upwards [hAx u, ae_all_iff.2 (fun a => hC a (U u a))] with k hk hk'
    rw [hk]
    refine congrArg (radialMeshFibreProjection k) (funext fun a => ?_)
    rw [hY,hk' a]
    have he : (fun p => conj (U u a (-p))) =ᵐ[volume]
        fun p => conj (frameRep u.val (-p) a) := by
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
        (hU u a)] with p hp
      exact congrArg conj hp
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl he]
  have hAnti (u) : A (Complex.I • u) = -Complex.I • A u := by
    rw [hA,hA,← map_smul]
    apply congrArg V
    funext a
    rw [hY,map_smul,Pi.smul_apply,hI,Pi.smul_apply,hY]
  have hPair (u v) : ⟪A u,v⟫_ℂ = ⟪A v,u⟫_ℂ := by
    rw [flight_frame_screen_pair (hAx u) (hU v),flight_frame_screen_pair (hAx v) (hU u)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he (s t : amplitudeSpace) :
        (∫ k, conj (Y s a k) * U t a k) =
          ∫ k, conj (radialAngularProductSpectrum (d a)
            (fun p => conj (U s a (-p))) k) * U t a k := by
      apply integral_congr_ae
      filter_upwards [hC a (U s a)] with k hk
      rw [hY,hk]
    rw [he,he]
    exact flight_frame_dual (hd a) (hi a) (U u a) (U v a)
  let M := ‖radialAngularFactor‖ * D
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) hD
  have hGraph (j : ℕ) (hj : j ≤ 8) :
      let w := fun k : Space3 => (1+b*‖k‖)^j
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        amplitudePoint hg = A (amplitudePoint hf) → Amplitude (weightedAmp f w) →
        Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w) := by
    intro w f g hf hg he hfw
    let u := amplitudePoint hf
    have hu (a) : ⇑(U u a) =ᵐ[volume] fun k => f k a := by
      filter_upwards [hU u a,frameRep_ampLp hf] with k hk hfk
      exact hk.trans (congrFun hfk a)
    have hv : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (fun a => Y u a k) := by
      have he' : ampLp g = (A u).val := congrArg Subtype.val he
      filter_upwards [frameRep_ampLp hg,hAx u] with k hk hk'
      rw [← hk,he',hk']
    have hw : Measurable w := by unfold w; fun_prop
    refine flight_frame_graph_price hg hu hv hw hfw hM ?_
    intro a ha
    obtain ⟨hInt,hD'⟩ := h a j hj
    obtain ⟨hm,hPrice⟩ := hWeight a hb j hInt (U u a) ha
    exact ⟨hm,hPrice.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD' (norm_nonneg _)) lpNorm_nonneg)⟩
  have hNorm : ‖A‖ ≤ M := by
    apply A.opNorm_le_bound hM
    intro u
    obtain ⟨f,hf,rfl⟩ := point_repr u
    obtain ⟨g,hg,he⟩ := point_repr (A (amplitudePoint hf))
    rw [← he]
    change ‖ampLp g‖ ≤ M * ‖ampLp f‖
    rw [ampLp_norm hg,ampLp_norm hf]
    have h₀ := hGraph 0 (by decide) hf hg he
    have hZero (v : Amp) : weightedAmp v (fun k => (1+b*‖k‖)^0) = v := by
      funext k
      simp only [weightedAmp,pow_zero,one_smul]
    rw [hZero,hZero] at h₀
    exact (h₀ hf).2
  refine ⟨A,hKernel,frame_compression_fixed hAnti,⟨?_,hNorm,hNorm,?_⟩⟩
  · intro u v
    rw [hPair]
    exact inner_re_symm (𝕜 := ℂ) (A v) u
  · intro j _ hj T hT
    have he : T = A := by simpa using hT
    rw [he]
    intro w f g hf hg
    exact hGraph j hj hf hg

end QG.Scalar.Fields
