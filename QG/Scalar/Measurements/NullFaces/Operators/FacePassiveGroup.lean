import QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath
import QG.Recognition.Actions

/-! The rotations form a strongly continuous unitary group on the original split. -/

noncomputable section

open Filter
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private theorem facePassiveLeft_add (θ φ : ℝ) (a b : s → ℂ) :
    facePassiveLeft θ (facePassiveLeft φ a b) (facePassiveRight φ a b) =
      facePassiveLeft (θ + φ) a b := by
  funext i
  simp only [facePassiveLeft, facePassiveRight, Real.cos_add, Real.sin_add,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem facePassiveRight_add (θ φ : ℝ) (a b : s → ℂ) :
    facePassiveRight θ (facePassiveLeft φ a b) (facePassiveRight φ a b) =
      facePassiveRight (θ + φ) a b := by
  funext i
  simp only [facePassiveLeft, facePassiveRight, Real.cos_add, Real.sin_add,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

open private facePassiveTriple facePassiveTriple_total facePassiveTriple_inner from QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

private theorem facePassivePath_triple (θ : ℝ) (a b : s → ℂ) (r : (faceRemainderFock F u s).E) :
    facePassivePath F hu hOrtho J θ (facePassiveTriple F hu hOrtho J ((a,r),b)) =
      facePassiveTriple F hu hOrtho J ((facePassiveLeft θ a b,r),facePassiveRight θ a b) :=
  facePassivePath_pair F hu hOrtho J θ a b r

theorem facePassivePath_zero :
    facePassivePath F hu hOrtho J 0 = LinearIsometryEquiv.refl ℂ Y.E := by
  apply unitaryOnTotal (facePassiveTriple_total F hu hOrtho J)
  rintro ⟨⟨a,r⟩,b⟩
  change facePassivePath F hu hOrtho J 0 (facePassiveTriple F hu hOrtho J ((a,r),b)) =
    facePassiveTriple F hu hOrtho J ((a,r),b)
  rw [facePassivePath_triple]
  have hA : facePassiveLeft 0 a b = a := by
    funext i
    simp [facePassiveLeft]
  have hB : facePassiveRight 0 a b = b := by
    funext i
    simp [facePassiveRight]
  rw [hA, hB]

theorem facePassivePath_add (θ φ : ℝ) :
    (facePassivePath F hu hOrtho J φ).trans (facePassivePath F hu hOrtho J θ) =
      facePassivePath F hu hOrtho J (θ + φ) := by
  apply unitaryOnTotal (facePassiveTriple_total F hu hOrtho J)
  rintro ⟨⟨a,r⟩,b⟩
  rw [LinearIsometryEquiv.trans_apply,
    facePassivePath_triple F hu hOrtho J φ, facePassivePath_triple F hu hOrtho J θ,
    facePassivePath_triple F hu hOrtho J (θ + φ), facePassiveLeft_add, facePassiveRight_add]

theorem facePassivePath_continuous (v : Y.E) :
    Continuous (fun θ => facePassivePath F hu hOrtho J θ v) := by
  apply continuous_iff_continuousAt.mpr
  intro θ₀
  apply strongOnTotal (facePassiveTriple_total F hu hOrtho J) (facePassivePath F hu hOrtho J)
    (facePassivePath F hu hOrtho J θ₀) _ v
  rintro ⟨⟨a,r⟩,b⟩
  let z := facePassiveTriple F hu hOrtho J ((a,r),b)
  let x (θ : ℝ) := facePassivePath F hu hOrtho J θ z
  change Tendsto x (𝓝 θ₀) (𝓝 (x θ₀))
  have hInner (θ : ℝ) : ⟪x θ₀,x θ⟫_ℂ =
      Complex.exp ((∑ i, conj (facePassiveLeft θ₀ a b i) * facePassiveLeft θ a b i) +
        ∑ i, conj (facePassiveRight θ₀ a b i) * facePassiveRight θ a b i) * ⟪r,r⟫_ℂ := by
    dsimp only [x,z]
    rw [facePassivePath_triple F hu hOrtho J θ₀, facePassivePath_triple F hu hOrtho J θ,
      facePassiveTriple_inner]
  have hContinuous : Continuous (fun θ => ⟪x θ₀,x θ⟫_ℂ) := by
    simp_rw [hInner]
    unfold facePassiveLeft facePassiveRight
    fun_prop
  have hNorm (θ : ℝ) : ‖x θ₀ - x θ‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * (⟪x θ₀,x θ⟫_ℂ).re + ‖z‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    simp only [x, LinearIsometryEquiv.norm_map]
  have hSq : Continuous (fun θ => ‖x θ₀ - x θ‖ ^ 2) := by
    simp_rw [hNorm]
    fun_prop
  have hLim : Tendsto (fun θ => ‖x θ₀ - x θ‖ ^ 2) (𝓝 θ₀) (𝓝 0) := by
    have hAt : ContinuousAt (fun θ => ‖x θ₀ - x θ‖ ^ 2) θ₀ := hSq.continuousAt
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hAt.tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), norm_sub_rev] using hLim.sqrt

end QG.Scalar.Laboratory
