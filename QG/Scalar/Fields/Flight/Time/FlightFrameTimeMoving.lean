import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTranslate
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWord

/-! Strong Fourier differentiation for a moving centre at fixed width and momentum. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry
open scoped Matrix SchwartzMap InnerProductSpace

open private grazingFourierMomentum grazingFourierMomentum_apply grazingFourierMomentum_transform
  faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Width" => Matrix Axis Axis ℂ
local notation "Poly" => MvPolynomial Axis ℂ
theorem flight_frame_time_moving {l : ℝ} (hl : 0 < l) {p : Space3}
    {Z : Width} (hZ : Zᵀ = Z) {P : Poly}
    {g : Env} (hg : ∀ X : Space3, g X = pilotGrazingEval Z P (fun i => X i))
    {y : ℝ → Space3} {v : Space3} {s : ℝ} (hy : HasDerivAt y v s)
    {f : ℝ → Env} (hf : ∀ t z, f t z =
      pilotGrazingWave l (y t) (l^2 • p) (pilotGrazingEval Z P) z)
    {u : Axis → Env} (hu : ∀ i z, u i z =
      pilotGrazingWave l (y s) (l^2 • p) (pilotGrazingEval Z (pilotGrazingD Z i P)) z) :
    let a := fun t => (faceFlatComplexFourier (f t)).toLp 2 volume
    HasDerivAt a ((-Complex.I * (⟪l^2 • p,v⟫_ℝ : ℂ)) • a s +
      ∑ i, (-Complex.I * (l:ℂ) * (v i:ℂ)) • (faceFlatComplexFourier (u i)).toLp 2 volume) s := by
  intro a
  let ξ : Space3 := l^2 • p
  let scale : ℂ := ((l * Real.sqrt l)⁻¹ : ℝ)
  let offset (k : Space3) : Space3 := l⁻¹ • (k-ξ)
  have hWave (x : Space3) (G : (Axis → ℝ) → ℂ) (e w : Env)
      (he : ∀ X : Space3, e X = G (fun i => X i))
      (hw : ∀ z, w z = pilotGrazingWave l x ξ G z) (k : Space3) :
      faceFlatComplexFourier w k =
        scale * grazingCarrierPhase (-k) x * faceFlatComplexFourier e (offset k) := by
    obtain ⟨w', hw', hTransform⟩ := pilotGrazingWave_fourier hl x ξ G e he
    have hEq : w = w' := SchwartzMap.ext fun z => (hw z).trans (hw' z).symm
    rw [hEq]
    exact hTransform k
  obtain ⟨f₀, _, hFourier₀⟩ := pilotGrazingWave_fourier hl 0 ξ (pilotGrazingEval Z P) g hg
  let F₀ := faceFlatComplexFourier f₀
  let A₀ : FourierLp := F₀.toLp 2 volume
  have hF (t : ℝ) (k : Space3) :
      faceFlatComplexFourier (f t) k = grazingCarrierPhase (-k) (y t) * F₀ k := by
    rw [hWave (y t) (pilotGrazingEval Z P) g (f t) hg (hf t) k]
    change scale * grazingCarrierPhase (-k) (y t) * faceFlatComplexFourier g (offset k) =
      grazingCarrierPhase (-k) (y t) * faceFlatComplexFourier f₀ k
    rw [hFourier₀ k]
    simp only [grazingCarrierPhase, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, scale, offset]
    ring
  let W (k : Space3) : ℝ := 1 + ‖k‖^2
  have hW : (fun k => (W k : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const (1 : ℝ)).fun_add (Function.hasTemperateGrowth_norm_sq Space3))
  let weighted := SchwartzMap.smulLeftCLM ℂ (fun k => (W k : ℂ)) F₀
  have hMoment : MemLp (fun k : Space3 => ‖k‖ • F₀ k) 2 volume := by
    refine (weighted.memLp 2 volume).mono
      (continuous_norm.smul F₀.continuous).aestronglyMeasurable (.of_forall fun k => ?_)
    change ‖‖k‖ • F₀ k‖ ≤ ‖(SchwartzMap.smulLeftCLM ℂ (fun k => (W k : ℂ)) F₀) k‖
    rw [SchwartzMap.smulLeftCLM_apply_apply hW, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg k), Real.norm_of_nonneg (by dsimp only [W]; positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [W]
    nlinarith only [sq_nonneg (‖k‖ - 1/2)]
  have hA₀ : ⇑A₀ =ᵐ[volume] F₀ := F₀.coeFn_toLp 2 volume
  have hA₀Moment : MemLp (fun k : Space3 => ‖k‖ • A₀ k) 2 volume :=
    hMoment.ae_eq (hA₀.mono fun k hk => congrArg (fun z : ℂ => ‖k‖ • z) hk.symm)
  obtain ⟨a', ha', hDerivative⟩ := flight_frame_time_translate hA₀Moment y
  have hSame : a' = a := by
    funext t
    apply Lp.ext
    filter_upwards [ha' t, hA₀, (faceFlatComplexFourier (f t)).coeFn_toLp 2 volume]
      with k hk h₀ hAt
    exact hk.trans (by rw [h₀, hAt, hF])
  obtain ⟨hDeriv, hDerivRep⟩ := hDerivative s v hy
  rw [hSame] at hDeriv hDerivRep
  have hProfile (i : Axis) (k : Space3) :
      grazingFourierMomentum i g k = pilotGrazingEval Z (pilotGrazingD Z i P) (fun j => k j) := by
    rw [grazingFourierMomentum_apply i g (pilotGrazingEval Z P) hg, pilotGrazingMomentum_eval hZ]
  have hMomentum (i : Axis) (k : Space3) :
      faceFlatComplexFourier (grazingFourierMomentum i g) k = (k i : ℂ) * faceFlatComplexFourier g k := by
    simp only [faceFlatComplexFourier_eq_grazing, grazingFourierMomentum_transform,
      grazingSchwartzX_apply, grazingCoordinate]
  have hUF (i : Axis) (k : Space3) :
      faceFlatComplexFourier (u i) k = ((offset k) i : ℂ) * faceFlatComplexFourier (f s) k := by
    rw [hWave (y s) _ (grazingFourierMomentum i g) (u i) (hProfile i) (hu i) k,
      hMomentum,
      hWave (y s) (pilotGrazingEval Z P) g (f s) hg (hf s) k]
    ring
  have hInner (k : Space3) : (⟪k,v⟫_ℝ : ℂ) =
      (⟪ξ,v⟫_ℝ : ℂ) + (l : ℂ) * ∑ i, (v i : ℂ) * ((offset k) i : ℂ) := by
    have hk : ξ + l • offset k = k := by
      dsimp only [offset]
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm ξ, sub_add_cancel]
    have hCoords (q : Space3) : ⟪q,v⟫_ℝ = ∑ i, v i * q i := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    calc
      _ = (⟪ξ + l • offset k,v⟫_ℝ : ℂ) := by rw [hk]
      _ = _ := by
        simp only [inner_add_left, real_inner_smul_left, hCoords (offset k), Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_sum]
  let c : ℂ := -Complex.I * (⟪ξ,v⟫_ℝ : ℂ)
  let b (i : Axis) : ℂ := -Complex.I * (l:ℂ) * (v i:ℂ)
  let term (i : Axis) : FourierLp := b i • (faceFlatComplexFourier (u i)).toLp 2 volume
  have hTerm (i : Axis) : ⇑(term i) =ᵐ[volume] fun k =>
      b i * (((offset k) i : ℂ) * faceFlatComplexFourier (f s) k) := by
    filter_upwards [Lp.coeFn_smul (b i) ((faceFlatComplexFourier (u i)).toLp 2 volume),
      (faceFlatComplexFourier (u i)).coeFn_toLp 2 volume] with k hSmul hRaw
    simp only [term, hSmul, Pi.smul_apply, smul_eq_mul, hRaw, hUF i k]
  have hValue : deriv a s = c • a s + ∑ i, term i := by
    apply Lp.ext
    filter_upwards [hDerivRep, (faceFlatComplexFourier (f s)).coeFn_toLp 2 volume,
      Lp.coeFn_add (c • a s) (∑ i, term i), Lp.coeFn_smul c (a s),
      Lp.coeFn_finsetSum Finset.univ term, ae_all_iff.mpr hTerm]
      with k hD hA hAdd hSmul hSum hTerms
    change a s k = faceFlatComplexFourier (f s) k at hA
    rw [hD, hAdd, Pi.add_apply, hSmul, Pi.smul_apply, smul_eq_mul, hSum, Finset.sum_apply, hInner, hA]
    simp only [hTerms, c, b, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hValue] at hDeriv
  exact hDeriv

end QG.Scalar.Fields
