import QG.Scalar.Fields.Flight.Columns.FlightFrameEntryShift
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeze

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ComplexConjugate Convolution

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open Boson.TensorTests
open private screenCoordinate_conj from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

set_option maxHeartbeats 1800000 in
theorem flight_frame_pair_shift {d : Component → Space3 → ℂ}
    (hd : ∀ a, Measurable (d a) ∧ Integrable (d a)) {A : FrameOp} (hA : FlightFrameKernel d A)
    {a : Space3 → ℂ} (ha : ∀ i j x, x ≠ 0 → radialAngularInverse (d (tt i j)) x = a x)
    (hr : ∀ x, conj (a x) = a x) (N : ℕ) {l : ℝ} (hl : 0 < l) (y p : Space3)
    {t : ℝ} (ht : a y = (t:ℂ)) (F G : Axis → Axis → 𝓢(Space3, ℂ))
    (hg : ∀ i j X, G i j X = (l:ℂ) * (a (y + l⁻¹ • X) - a y) * F i j X) :
    let u := pilotGrazingSpectrum N 4 (l^2) y p F
    let v := fun k => radialMeshFibreProjection k (pilotGrazingSpectrum N 4 (l^2) y p G k)
    ∀ (hu : Amplitude u) (hv : Amplitude v),
      A (amplitudePoint hu) = t • amplitudePoint (mate_valid hu) +
        l⁻¹ • amplitudePoint (mate_valid hv) ∧
      A (amplitudePoint (mate_valid hu)) = t • amplitudePoint hu +
        l⁻¹ • amplitudePoint hv := by
  intro u v hu hv
  let z := pilotGrazingSpectrum N 4 (l^2) y p G
  let ε : ℂ := ((l⁻¹ : ℝ) : ℂ)
  have hEntry (b : Component) :
      (radialAngularProductSpectrum (d b) (fun k => u k b) =ᵐ[volume]
        fun k => (t:ℂ) * u k b + ε * z k b) ∧
      (radialAngularProductSpectrum (d b) (fun k => realMate u k b) =ᵐ[volume]
        fun k => (t:ℂ) * realMate u k b + ε * realMate z k b) := by
    rcases b with ⟨i,j⟩ | b
    · simpa only [u, z, ε, realMate, ht, tt] using
        flight_frame_entry_shift (hd (tt i j)).1 (hd (tt i j)).2 (ha i j) hr N 4 hl y p
          F G i j (hg i j)
    · cases b
      have hu₀ (k : Space3) : u k (Sum.inr ()) = 0 := rfl
      have hz₀ (k : Space3) : z k (Sum.inr ()) = 0 := rfl
      constructor <;> apply Eventually.of_forall <;> intro k <;>
        simp [radialAngularProductSpectrum, convolution_def, realMate, hu₀, hz₀]
  have hMateProj (k : Space3) : radialMeshFibreProjection k (realMate z k) = realMate v k := by
    have hNeg (b c : Component) : screenCoordinate b (-k) c = screenCoordinate b k c := by
      simpa only [neg_smul, one_smul] using radialMeshScreen_scale b c k (r := -1) (by norm_num)
    funext b
    simp only [v, z, realMate, radialMeshFibreProjection, map_sum, map_mul, screenCoordinate_conj,
      hNeg]
  have hMap {f s g w : Amp} (hf : Amplitude f) (hs : Amplitude s) (hw : Amplitude w)
      (hMate : realMate f = s) (hProj : ∀ k, radialMeshFibreProjection k (g k) = w k)
      (hEntry' : ∀ b, radialAngularProductSpectrum (d b) (fun k => s k b) =ᵐ[volume]
        fun k => (t:ℂ) * s k b + ε * g k b) :
      A (amplitudePoint hf) = t • amplitudePoint hs + l⁻¹ • amplitudePoint hw := by
    have hRepr : frameRep (t • amplitudePoint hs + l⁻¹ • amplitudePoint hw).val =ᵐ[volume]
        (t:ℂ) • s + ε • w := by
      change frameRep (t • ampLp s + l⁻¹ • ampLp w) =ᵐ[volume] _
      have hVal : t • ampLp s + l⁻¹ • ampLp w = (t:ℂ) • ampLp s + ε • ampLp w :=
        congrArg₂ (fun x y : RealFrameAmbient => x+y)
          (Complex.coe_smul t (ampLp s)).symm (Complex.coe_smul l⁻¹ (ampLp w)).symm
      rw [hVal, ← ampLp_smul _ hs, ← ampLp_smul _ hw,
        ← ampLp_add (amplitude_smul (t:ℂ) hs) (amplitude_smul ε hw)]
      exact frameRep_ampLp (amplitude_add (amplitude_smul (t:ℂ) hs) (amplitude_smul ε hw))
    have hReflect (b : Component) :
        (fun k => conj (frameRep (amplitudePoint hf).val (-k) b)) =ᵐ[volume] fun k => s k b := by
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
        (frameRep_ampLp hf)] with k hk
      rw [← hMate]
      exact congrArg conj (congrFun hk b)
    have hProduct (b : Component) :
        radialAngularProductSpectrum (d b) (fun k => conj (frameRep (amplitudePoint hf).val (-k) b))
        =ᵐ[volume] fun k => (t:ℂ) * s k b + ε * g k b := by
      have he : radialAngularProductSpectrum (d b)
          (fun k => conj (frameRep (amplitudePoint hf).val (-k) b)) =
          radialAngularProductSpectrum (d b) (fun k => s k b) := by
        unfold radialAngularProductSpectrum
        rw [convolution_congr _ EventuallyEq.rfl (hReflect b)]
      rw [he]
      exact hEntry' b
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hA (amplitudePoint hf), ae_all_iff.mpr hProduct, hs.2,
      Measure.ae_ne (volume : Measure Space3) (0 : Space3), hRepr] with k hKernel hEntries hScreen hk hRhs
    rw [hKernel, hRhs]
    change _ = (t:ℂ) • s k + ε • w k
    rw [← hProj k]
    calc
      _ = radialMeshFibreProjection k (fun b => (t:ℂ) * s k b + ε * g k b) :=
        congrArg (radialMeshFibreProjection k) (funext hEntries)
      _ = (t:ℂ) • radialMeshFibreProjection k (s k) + ε • radialMeshFibreProjection k (g k) := by
        funext b
        simp only [radialMeshFibreProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [radialMeshFibreProjection_eq_of_screen hk hScreen]
  exact ⟨hMap hu (mate_valid hu) (mate_valid hv) rfl hMateProj (fun b => (hEntry b).2),
    hMap (mate_valid hu) hu hv (mate_involutive u) (fun _ => rfl) (fun b => (hEntry b).1)⟩

end QG.Scalar.Fields
