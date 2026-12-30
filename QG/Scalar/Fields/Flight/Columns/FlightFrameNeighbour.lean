import QG.Scalar.Fields.Flight.Columns.FlightFrameNear
import QG.Scalar.Fields.Flight.Columns.FlightFrameEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameTransfer
import QG.Scalar.Fields.Flight.Columns.FlightFrameStable
import QG.Scalar.Fields.Flight.Screen.FlightFrameCompression

/-! Freezing the logarithmic multiplier after projection. The nearby
tensor entries have a truncated physical moment. Their discrepancy
also prices the entire scalar component, with its opposite exponent. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Convolution SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Boson QG.Scalar.Geometry
open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

def FlightFrameNear (y : Space3) (H δ : ℝ) (z : Amp) : Prop :=
  ∀ a : Component, ∃ g : 𝓢(Space3, ℂ), (a = sc → g = 0) ∧
    (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ H^2 ∧
    (∫ k, ‖z k a - faceFlatComplexFourier g k‖^2) ≤ δ^2

theorem FlightFrameNear.phase {y : Space3} {H δ : ℝ} {z : Amp}
    (h : FlightFrameNear y H δ z) {u : ℂ} (hu : ‖u‖ = 1) :
    FlightFrameNear y H δ (u • z) := by
  intro a
  obtain ⟨g,hg,hx,hk⟩ := h a
  refine ⟨u • g,fun ha => by rw [hg ha,smul_zero],?_,?_⟩
  · simpa only [smul_apply,norm_smul,hu,one_mul] using hx
  · simp only [faceFlatComplexFourier_eq_grazing, map_smul, smul_apply,
      Pi.smul_apply, ← smul_sub, norm_smul,hu,one_mul]
    simpa only [faceFlatComplexFourier_eq_grazing] using hk

private theorem frame_product_transfer {d f g : Space3 → ℂ}
    (hd : Measurable d) (hi : Integrable d) (hf : MemLp f 2 volume)
    (hg : Measurable g) (hg₂ : MemLp g 2 volume)
    {r D E δ : ℝ} (hD : lpNorm (fun q => ‖d q‖) 1 volume ≤ D) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (he : (∫ k, ‖f k - g k‖^2) ≤ δ^2)
    (h : (∫ k, ‖radialAngularProductSpectrum d g k - (r:ℂ)*g k‖^2) ≤ E^2) :
    let u := fun k => radialAngularProductSpectrum d f k - (r:ℂ)*f k
    MemLp u 2 volume ∧ (∫ k, ‖u k‖^2) ≤ ((‖radialAngularFactor‖ * D + |r|) * δ + E)^2 := by
  intro u
  let f' := hf.aestronglyMeasurable.mk f
  have heq : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have he' : (∫ k, ‖f' k - g k‖^2) ≤ δ^2 := by
    refine Eq.trans_le (integral_congr_ae ?_) he
    filter_upwards [heq] with k hk
    rw [hk]
  obtain ⟨hm,hn⟩ := flight_frame_transfer hd hi hf.aestronglyMeasurable.measurable_mk
    ((memLp_congr_ae heq).mp hf) hg hg₂ hD hE hδ he' h
  have hconv : radialAngularProductSpectrum d f = radialAngularProductSpectrum d f' := by
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl heq]
  have hu : u =ᵐ[volume] fun k => radialAngularProductSpectrum d f' k - (r:ℂ)*f' k := by
    filter_upwards [heq] with k hk
    dsimp only [u]
    rw [hconv,hk]
  refine ⟨(memLp_congr_ae hu).mpr hm,Eq.trans_le (integral_congr_ae ?_) hn⟩
  filter_upwards [hu] with k hk
  rw [hk]

private theorem frame_near_entry {r K H D δ : ℝ} {y : Space3}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    {d : Component → Space3 → ℂ} (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (hD : ∀ a, lpNorm (fun q => ‖d a q‖) 1 volume ≤ D)
    (h : ∀ i j x, ‖radialAngularInverse (d (tt i j)) x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖)
    {z f : Amp} (hz : FlightFrameNear y H δ z) (hF : Amplitude f) (hf : f = z ∨ f = realMate z)
    (a : Component) :
    let q := fun k => radialAngularProductSpectrum (d a) (fun p => f p a) k - (r:ℂ) * f k a
    MemLp q 2 volume ∧ (∫ k, ‖q k‖^2) ≤ ((‖radialAngularFactor‖ * D + |r|) * δ + K*H)^2 := by
  obtain ⟨g,hg,hx,hk⟩ := hz a
  let G := faceFlatComplexFourier g
  have hG : ∃ v : Space3 → ℂ, Measurable v ∧ MemLp v 2 volume ∧
      ((∀ k, v k = G k) ∨ (∀ k, v k = conj (G (-k)))) ∧
      (∫ k, ‖f k a - v k‖^2) ≤ δ^2 := by
    rcases hf with rfl|rfl
    · exact ⟨G,G.continuous.measurable,G.memLp 2 volume,Or.inl (fun _ => rfl),hk⟩
    let v := fun k => conj (G (-k))
    have hm : Measurable v := (continuous_star.comp (G.continuous.comp continuous_neg)).measurable
    have hN := Measure.measurePreserving_neg (volume : Measure Space3)
    refine ⟨v,hm,((G.memLp 2 volume).comp_measurePreserving hN).mono hm.aestronglyMeasurable
      (.of_forall fun k => (Complex.norm_conj _).le),Or.inr (fun _ => rfl),?_⟩
    rw [← integral_neg_eq_self (fun k : Space3 => ‖z k a - faceFlatComplexFourier g k‖^2) volume] at hk
    simpa only [realMate,v,G,← map_sub,Complex.norm_conj] using hk
  obtain ⟨v,hm,hv,hv',he⟩ := hG
  refine frame_product_transfer (hd a).1 (hd a).2 (hF.1 a) hm hv (hD a) (mul_nonneg hK hH) hδ he ?_
  rcases a with ⟨i,j⟩|⟨⟩
  · exact (flight_frame_entry (hd _).1 (hd _).2 (h i j) g hv' hx).2
  have hz' : G = 0 := by simp only [G,hg rfl,faceFlatComplexFourier_eq_grazing,map_zero]
  have hv₀ (k) : v k = 0 := by
    rcases hv' with h'|h' <;> simp [h',hz']
  simp [hv₀,radialAngularProductSpectrum,convolution_def,sq_nonneg]

theorem flight_frame_neighbour {r K H D δ : ℝ} {y : Space3}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hD₀ : 0 ≤ D) (hδ : 0 ≤ δ)
    {d : Component → Space3 → ℂ} (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (hD : ∀ a, lpNorm (fun q => ‖d a q‖) 1 volume ≤ D)
    (h : ∀ i j x, ‖radialAngularInverse (d (tt i j)) x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖)
    {A : FrameOp} (hA : FlightFrameKernel d A)
    {z : Amp} (hz : Amplitude z) (hLoc : FlightFrameNear y H δ z) :
    let u := amplitudePoint hz
    let v := amplitudePoint (mate_valid hz)
    let E := Real.sqrt (Fintype.card Component) * ((‖radialAngularFactor‖*D+|r|)*δ+K*H)
    ‖A u - r • v‖ ≤ E ∧ ‖A v - r • u‖ ≤ E := by
  have hMap {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (he : realMate f = g) (hCase : g = z ∨ g = realMate z) :
      ‖A (amplitudePoint hf) - r • amplitudePoint hg‖ ≤
        Real.sqrt (Fintype.card Component) * ((‖radialAngularFactor‖*D+|r|)*δ+K*H) := by
    let F : Amp := fun k a => radialAngularProductSpectrum (d a) (fun p => g p a) k
    refine flight_frame_stable (F := F) hg ?_ (by positivity)
      (frame_near_entry hK hH hδ hd hD h hLoc hg hCase)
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
