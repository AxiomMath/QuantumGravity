import QG.Scalar.Fields.Flight.Columns.FlightFrameEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameSite
import QG.Scalar.Fields.Flight.Screen.FlightFrameCompression
import QG.Scalar.Fields.Flight.Columns.FlightFrameStable

/-! Both real quadratures of the same localized TT tensor see the same
frozen scalar on the transverse traceless range. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate SchwartzMap Convolution

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Boson QG.Scalar.Geometry
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem FlightFrameLocalized.phase {y : Space3} {H : ℝ} {z : Amp}
    (h : FlightFrameLocalized y H z) {a : ℂ} (ha : ‖a‖ = 1) :
    FlightFrameLocalized y H (a • z) := by
  refine ⟨fun k => by simp only [Pi.smul_apply,h.1,smul_zero],?_⟩
  intro i j
  obtain ⟨g,hg,hg'⟩ := h.2 i j
  refine ⟨a • g,?_,?_⟩
  · intro k
    rw [Pi.smul_apply,Pi.smul_apply,hg,faceFlatComplexFourier_apply,faceFlatComplexFourier_apply]
    simp only [smul_apply,smul_eq_mul]
    rw [mul_left_comm a,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => mul_left_comm _ _ _
  · simpa only [smul_apply,norm_smul,ha,one_mul] using hg'

private theorem frame_freeze_component {r K H : ℝ} {y : Space3}
    {d : Component → Space3 → ℂ} (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (h : ∀ i j x, ‖radialAngularInverse (d (tt i j)) x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖)
    {z f : Amp} (hz : FlightFrameLocalized y H z) (hf : f = z ∨ f = realMate z)
    (a : Component) :
    let q := fun k => radialAngularProductSpectrum (d a) (fun p => f p a) k - (r:ℂ) * f k a
    MemLp q 2 volume ∧ (∫ k, ‖q k‖^2) ≤ (K*H)^2 := by
  rcases a with ⟨i,j⟩|⟨⟩
  · obtain ⟨g,hg,hg'⟩ := hz.2 i j
    refine flight_frame_entry (hd (tt i j)).1 (hd (tt i j)).2 (h i j) g ?_ hg'
    rcases hf with rfl|rfl
    · exact Or.inl hg
    · exact Or.inr fun k => congrArg conj (hg (-k))
  · have he (k) : f k (Sum.inr ()) = 0 := by
      rcases hf with rfl|rfl
      · exact hz.1 k
      · exact (congrArg conj (hz.1 (-k))).trans (map_zero _)
    intro q
    have hq : q = 0 := by
      funext k
      simp [q,radialAngularProductSpectrum,he,convolution_def]
    rw [hq]
    exact ⟨MemLp.zero,by simpa using sq_nonneg (K*H)⟩

theorem flight_frame_freeze {r K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    {y : Space3} {A : FrameOp} {d : Component → Space3 → ℂ}
    (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (h : ∀ i j x, ‖radialAngularInverse (d (tt i j)) x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖)
    (hA : FlightFrameKernel d A)
    {z : Amp} (hz : Amplitude z) (hLoc : FlightFrameLocalized y H z) :
    let u := amplitudePoint hz
    let v := amplitudePoint (mate_valid hz)
    let E := Real.sqrt (Fintype.card Component) * (K*H)
    ‖A u - r • v‖ ≤ E ∧ ‖A v - r • u‖ ≤ E := by
  have hMap {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (he : realMate f = g) (hCase : g = z ∨ g = realMate z) :
      ‖A (amplitudePoint hf) - r • amplitudePoint hg‖ ≤
        Real.sqrt (Fintype.card Component) * (K*H) := by
    let F : Amp := fun k a => radialAngularProductSpectrum (d a) (fun p => g p a) k
    refine flight_frame_stable (F := F) hg ?_ (mul_nonneg hK hH)
      (frame_freeze_component hd h hLoc hCase)
    filter_upwards [hA (amplitudePoint hf)] with k hk
    rw [hk]
    refine congrArg (radialMeshFibreProjection k) (funext fun a => ?_)
    have he' : (fun p => conj (frameRep (amplitudePoint hf).val (-p) a)) =ᵐ[volume]
        fun p => g p a := by
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
        (frameRep_ampLp hf)] with p hp
      rw [← he]
      exact congrArg conj (congrFun hp a)
    unfold F radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl he']
  exact ⟨hMap hz (mate_valid hz) rfl (Or.inr rfl),
    hMap (mate_valid hz) hz (mate_involutive z) (Or.inl rfl)⟩

end QG.Scalar.Fields
