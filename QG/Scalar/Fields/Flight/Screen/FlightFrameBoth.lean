import QG.Scalar.Fields.Flight.Screen.FlightFrameExpand
import QG.Scalar.Fields.Flight.Screen.FlightFrameReflected

/-! The leading inverse on two independently prescribed physical
tensor spectra. Both outputs use the same sign convention as the
angular repair of an odd trajectory. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private ordinarySlots_spectrum_linear from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Tensor" => Axis → Axis → 𝓢(Space3, ℂ)

private theorem frame_both_add (N : ℕ) (l : ℝ) (y p : Space3) (F G : Tensor) :
    pilotGrazingSpectrum N 4 (l^2) y p (F+G) =
      pilotGrazingSpectrum N 4 (l^2) y p F + pilotGrazingSpectrum N 4 (l^2) y p G := by
  funext k a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · simpa only [one_smul,one_mul,Pi.add_apply,tt] using!
      ordinarySlots_spectrum_linear N 4 (l^2) y p 1 1 F G k i j
  · simp only [Pi.add_apply,pilotGrazingSpectrum,Sum.elim_inr,add_zero]

private theorem frame_restore_add (c : Constants) (l : ℝ) (u v : amplitudeSpace) :
    flightFrameRestore c l (u+v) =ᵐ[volume] flightFrameRestore c l u + flightFrameRestore c l v := by
  filter_upwards [frameRep_add u.val v.val] with k hk
  by_cases h : 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4
  · simp only [flightFrameRestore,toEnergy,weightedAmp,Pi.add_apply,
      indicator_of_mem (show k ∈ {x : Space3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ l^4} from h),
      Submodule.coe_add,hk,smul_add]
  · simp only [flightFrameRestore,toEnergy,weightedAmp,Pi.add_apply,
      indicator_of_notMem (show k ∉ {x : Space3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ l^4} from h),
      smul_zero,add_zero]

theorem flight_frame_both (c : Constants) (r : ℕ) (D : ℕ → ℝ) (hD : ∀ j, 0 ≤ D j)
    {M : ℝ} (hM : 1 ≤ M) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∃ C ≥ (1:ℝ),
    ∀ {N : ℕ} {l : ℝ}, 16 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {d : Component → Space3 → ℂ} {A : FrameOp},
      (∀ j, Measurable (d j) ∧ Integrable (d j)) → FlightFrameKernel d A → ‖A‖ ≤ M →
    ∀ (a : Space3 → ℂ), ContDiff ℝ ∞ a → (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ D j) →
    (∀ i j x, x ≠ 0 → radialAngularInverse (d (tt i j)) x = a x) →
    (∀ x, conj (a x) = a x) → ∀ {t : ℝ}, a y = (t:ℂ) → |t| ≤ M →
    ∀ (F : Bool → Tensor), (∀ s i j, F s i j ∈ U) →
    let g := fun s => pilotGrazingSpectrum N 4 (l^2) y p (F s)
    let w := fun s k => radialMeshFibreProjection k (g s k)
    ∃ hw : Amplitude (w false + realMate (w true)),
    ∃ H : Bool → Tensor, (∀ s i j, H s i j ∈ V) ∧
      let m := fun s => pilotGrazingSpectrum N 4 (l^2) y p (H s)
      let x := toEnergy c (m false + realMate (m true))
      Amplitude x ∧ (∀ k, x k sc = 0) ∧
      normAmp (flightFrameRestore c l (NormedSpace.exp (-A) (amplitudePoint hw)) - x) ≤
        C*(l⁻¹)^r := by
  obtain ⟨U',hU',flip⟩ := flight_frame_reflected hU
  obtain ⟨V,hV,C,hC,expand⟩ := flight_frame_expand c r D hD hM (hU.union hU')
  obtain ⟨W,hW,back⟩ := flight_frame_reflected hV
  let add : 𝓢(Space3, ℂ) × 𝓢(Space3, ℂ) → 𝓢(Space3, ℂ) := fun z => z.1 + z.2
  refine ⟨add '' (V ×ˢ W),(hV.prod hW).image (continuous_fst.add continuous_snd),
    C+C,by linarith only [hC],?_⟩
  intro N l hl hNl y p hp hp' d A hd hA hAM a ha ha' hSymbol hr t ht ht' F hF g w
  obtain ⟨G,hG,_,hMate⟩ := flip N 4 (l^2) y p (F true) (hF true)
  obtain ⟨hu,J,hJ,hX,hX₀,hErr⟩ := expand hl hNl y p hp hp' hd hA hAM a ha ha'
    hSymbol hr ht ht' (F false) (fun i j => Or.inl (hF false i j))
  obtain ⟨hv,L,hL,hY,hY₀,hErr'⟩ := expand hl hNl y (-p) (by rwa [norm_neg]) (by rwa [norm_neg])
    hd hA hAM a ha ha' hSymbol hr ht ht' G (fun i j => Or.inr (hG i j))
  choose R hR hFlip using fun s => back N 4 (l^2) y (-p) (L s) (hL s)
  let u := amplitudePoint hu
  let v := amplitudePoint hv
  have hw : Amplitude (w false + realMate (w true)) := by
    rw [show realMate (w true) = _ from hMate]
    exact amplitude_add hu hv
  have hUV : amplitudePoint hw = u + v := by
    apply Subtype.ext
    change ampLp (w false + realMate (w true)) = ampLp (w false) + ampLp _
    rw [show realMate (w true) = _ from hMate,ampLp_add hu hv]
  let H : Bool → Tensor := fun s => J s + R (!s)
  refine ⟨hw,H,fun s i j => ⟨(J s i j,R (!s) i j),⟨hJ s i j,hR (!s) i j⟩,rfl⟩,?_⟩
  intro m x
  let P := fun s => pilotGrazingSpectrum N 4 (l^2) y p (J s)
  let Q := fun s => pilotGrazingSpectrum N 4 (l^2) y (-p) (L s)
  let X := toEnergy c (P false + realMate (P true))
  let Y := toEnergy c (Q false + realMate (Q true))
  have hm (s : Bool) : m s = P s + realMate (Q (!s)) := by
    have he := (hFlip (!s)).1
    rw [neg_neg] at he
    exact (frame_both_add _ _ _ _ _ _).trans (congrArg (P s + ·) he.symm)
  have hXQ : x = X + Y := by
    funext k i
    simp only [x,X,Y,hm,toEnergy,weightedAmp,Pi.add_apply,Pi.smul_apply,realMate,
      Bool.not_true,Bool.not_false,neg_neg,map_add,starRingEnd_self_apply,smul_add]
    abel
  rw [hXQ,hUV,map_add]
  refine ⟨amplitude_add hX hY,fun k => (congrArg₂ (· + ·) (hX₀ k) (hY₀ k)).trans (add_zero _),?_⟩
  let T := NormedSpace.exp (-A)
  have he := (frame_restore_add c l (T u) (T v)).sub (EventuallyEq.rfl (f := X+Y))
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hAmp (z) := X_zero_iff.mp ((flight_frame_restore c hl₁).1 z 0)
  have h₁ := amplitude_sub (hAmp (T u)) hX
  have h₂ := amplitude_sub (hAmp (T v)) hY
  rw [Geometry.DifferenceProof.normCongr he,add_sub_add_comm,add_mul]
  refine le_trans ?_ (add_le_add hErr hErr')
  rw [← ampLp_norm (amplitude_add h₁ h₂),ampLp_add h₁ h₂,← ampLp_norm h₁,← ampLp_norm h₂]
  exact norm_add_le _ _

end QG.Scalar.Fields
