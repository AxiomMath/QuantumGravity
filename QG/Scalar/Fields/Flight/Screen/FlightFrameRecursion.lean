import QG.Scalar.Fields.Flight.Screen.FlightFrameAnnular
import QG.Scalar.Fields.Flight.Screen.FlightFrameDivided
import QG.Scalar.Fields.Flight.Screen.FlightFramePairShift

/-! Iterate the divided spatial difference of the tensor logarithm.
Each projection is followed by a physical Fourier cutoff. The norm
error is charged at the requested order before the finite iteration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Tensor" => Axis → Axis → 𝓢(Space3, ℂ)

private theorem frame_shift_errors {l : ℝ} (hl : 1 ≤ l)
    {m n : Amp} (hm : Amplitude m) (hn : Amplitude n)
    {E : ℝ} (h : normAmp (m-n) ≤ E) :
    ‖l⁻¹ • amplitudePoint hm - l⁻¹ • amplitudePoint hn‖ ≤ E ∧
    ‖l⁻¹ • amplitudePoint (mate_valid hm) - l⁻¹ • amplitudePoint (mate_valid hn)‖ ≤ E := by
  have hBound {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
      (he : normAmp (u-v) ≤ E) : ‖l⁻¹ • amplitudePoint hu - l⁻¹ • amplitudePoint hv‖ ≤ E := by
    rw [← smul_sub l⁻¹ (amplitudePoint hu) (amplitudePoint hv),norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hl))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)).trans ?_
    change ‖ampLp u - ampLp v‖ ≤ _
    rwa [← ampLp_sub hu hv,ampLp_norm (amplitude_sub hu hv)]
  refine ⟨hBound hm hn h,hBound (mate_valid hm) (mate_valid hn) ?_⟩
  have he : realMate m - realMate n = realMate (m-n) := by
    funext k i
    simp only [realMate,Pi.sub_apply,map_sub]
  rw [he]
  simpa only [normAmp,mate_pair,Complex.conj_re] using h

/-- One family contains all screened envelopes through step n. The
zeroth input may be the projection of an arbitrary raw tensor. -/
theorem flight_frame_recursion (r : ℕ) (D : ℕ → ℝ) (hD : ∀ j, 0 ≤ D j)
    (n : ℕ) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∃ C ≥ (1:ℝ),
    ∀ {N : ℕ} {l : ℝ}, 16 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {d : Component → Space3 → ℂ} {A : FrameOp},
      (∀ j, Measurable (d j) ∧ Integrable (d j)) → FlightFrameKernel d A →
    ∀ (a : Space3 → ℂ), ContDiff ℝ ∞ a → (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ D j) →
    (∀ i j x, x ≠ 0 → radialAngularInverse (d (tt i j)) x = a x) →
    (∀ x, conj (a x) = a x) → ∀ {t : ℝ}, a y = (t:ℂ) →
    ∀ (F : Tensor), (∀ i j, F i j ∈ U) →
    let g := pilotGrazingSpectrum N 4 (l^2) y p F
    let w := fun k => radialMeshFibreProjection k (g k)
    Amplitude w ∧ ∃ G : ℕ → Tensor, (∀ j i k, G j i k ∈ V) ∧
      let z := fun j => pilotGrazingSpectrum N 4 (l^2) y p (G j)
      (∀ j k, z j k ≠ 0 → 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4) ∧
      normAmp (w-z 0) ≤ C*(l⁻¹)^r ∧ normAmp (z n) ≤ C*l^4 ∧
      ∃ h : ∀ j, Amplitude (z j),
        let u := fun j => amplitudePoint (h j)
        let v := fun j => amplitudePoint (mate_valid (h j))
        ∀ j < n, ‖A (u j) - t • v j - l⁻¹ • v (j+1)‖ ≤ C*(l⁻¹)^r ∧
          ‖A (v j) - t • u j - l⁻¹ • u (j+1)‖ ≤ C*(l⁻¹)^r := by
  induction n generalizing U with
  | zero =>
    obtain ⟨V,hV,C,hC,cut⟩ := flight_frame_annular hU r
    refine ⟨V,hV,C,hC,?_⟩
    intro N l hl hNl y p hp hp' d A hd hA a ha ha' hSymbol hr t ht F hF g w
    obtain ⟨J,hJ,hw,hz,hB,hAnn,hErr⟩ := cut hl hNl y p hp hp' F hF
    exact ⟨hw,fun _ => J,fun _ => hJ,fun _ => hAnn,hErr,hB,fun _ => hz,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n ih =>
    obtain ⟨V,hV,C,hC,cut⟩ := flight_frame_annular hU r
    obtain ⟨W,hW,shift⟩ := flight_frame_divided hV D hD
    obtain ⟨T,hT,B,hB,next⟩ := ih hW
    refine ⟨V ∪ T,hV.union hT,max C B,hC.trans (le_max_left ..),?_⟩
    intro N l hl hNl y p hp hp' d A hd hA a ha ha' hSymbol hr t ht F hF g w
    have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
    have hl₀ := zero_lt_one.trans_le hl₁
    obtain ⟨J,hJ,hw,hz,_,hAnn,hErr⟩ := cut hl hNl y p hp hp' F hF
    choose H hH hEntry using fun i j => shift _ (hJ i j) hl₁ y a ha ha'
    obtain ⟨hm,G,hG,hSupp,hInit,hFin,h,hStep⟩ := next hl hNl y p hp hp' hd hA a ha ha'
      hSymbol hr ht H hH
    let R : ℕ → Tensor := fun j => Nat.casesOn j J G
    let z := fun j => pilotGrazingSpectrum N 4 (l^2) y p (R j)
    have hz' (j) : Amplitude (z j) := by
      cases j with
      | zero => exact hz
      | succ j => exact h j
    have hPrice : B*(l⁻¹)^r ≤ max C B*(l⁻¹)^r :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    refine ⟨hw,R,?_,?_,hErr.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
      hFin.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)),hz',?_⟩
    · intro j i k
      cases j with
      | zero => exact Or.inl (hJ i k)
      | succ j => exact Or.inr (hG j i k)
    · intro j
      cases j with
      | zero => exact hAnn
      | succ j => exact hSupp j
    intro u v j hj
    cases j with
    | succ j =>
      obtain ⟨e₁,e₂⟩ := hStep j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨e₁.trans hPrice,e₂.trans hPrice⟩
    | zero =>
      obtain ⟨e₁,e₂⟩ := flight_frame_pair_shift hd hA hSymbol hr N hl₀ y p ht J H hEntry hz hm
      obtain ⟨h₁,h₂⟩ := frame_shift_errors hl₁ hm (h 0) hInit
      change ‖A (amplitudePoint hz) - t • amplitudePoint (mate_valid hz) -
          l⁻¹ • amplitudePoint (mate_valid (h 0))‖ ≤ _ ∧
        ‖A (amplitudePoint (mate_valid hz)) - t • amplitudePoint hz - l⁻¹ • amplitudePoint (h 0)‖ ≤ _
      rw [e₁,e₂,add_sub_cancel_left,add_sub_cancel_left]
      exact ⟨h₂.trans hPrice,h₁.trans hPrice⟩

end QG.Scalar.Fields
