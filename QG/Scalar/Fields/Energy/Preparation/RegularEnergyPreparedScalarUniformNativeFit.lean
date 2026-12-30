import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarUniformFit

/-! Transfer the native late-stage aperture to actual scalar mesh curves. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule active r units)

open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private regularEnergy_translate_sub regularEnergy_translate_cancel from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Late stages of the full native aperture use the glued lift along any
curve with accessible native labels whose actual prepared data stay scalar.
The stage threshold is uniform over active ratios and bounded translations. -/
theorem regularEnergyPreparedScalar_native_fit_coefficients_eventually
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hNative : ∀ j z, (S j).project z = nativeRadialPhysicalProject s j z)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∃ lift : Amp → Aux, ∀ᶠ j : ℕ in atTop, ∀ R, active R j →
      ∀ a : Space3, ‖a‖ ≤ T → ∀ z : ℝ → Amp,
      let L := R / r j
      let x := -(L⁻¹ • a)
      let p (τ : ℝ) : EuclideanSpace ℂ (Fin (S j).modes.d) :=
        WithLp.toLp 2 (fun i => pairAmp ((S j).modes.b i) (DS.translate a (z τ)))
      let prepare := regularEnergyInverseShearPrepare (S j) (regularEnergyAnnularInverse D)
      let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare ((S j).project ((S j).modes.vector (p τ))))
      let F (solve : Amp → Aux) (w : Amp) :=
        Energy.action units (prepare w) 0 (dilatedSolve L solve (prepare w))
      let Q (solve : Amp → Aux) := regularEnergyMeshLocal (S j).modes (S j).mesh
        (regularEnergyLocalQuotient (S j).probe (S j).cutoff (F solve) (regularEnergyNativeFree (S j)))
      let selected (y : Amp) := shiftAuxFields x (A.solve t (DS.translate x y))
      (∀ᶠ τ in 𝓝 0, Amplitude (z τ) ∧
        normAmp (z τ - native R j (A.y t)) ≤ 1 / s.band j ^ (9 : ℕ) ∧
        ScalarOnly (DS.translate x (y τ))) →
      (Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p) ∧
      ∀ N : ℕ, (fun i : Fin N => rayCoeff i.val (Q lift ∘ p)) =
        (fun i : Fin N => rayCoeff i.val (Q selected ∘ p)) := by
  obtain ⟨lift,e,he,hLift⟩ :=
    regularEnergyPreparedScalar_fit_coefficients_ball A t hC hd chart hNonzero (4*T)
  refine ⟨lift,?_⟩
  filter_upwards [regularEnergyPrepared_native_full_eventual_margin A t S hNative D hlo hhi T he]
    with j hMargin R hR a ha z
  intro L x p prepare y F Q selected hCurve
  obtain ⟨hLo,hHi⟩ := active_ratio R j hR
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 1/4).trans_le hLo
  have hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hLpos]
      linarith only [hHi]
    · rw [← one_div, div_le_iff₀ hLpos]
      linarith only [hLo]
  have hx : ‖x‖ ≤ 4*T := by
    rw [show x = -(L⁻¹ • a) from rfl,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]
    exact mul_le_mul hL.2 ha (norm_nonneg _) (by norm_num)
  obtain ⟨hSmooth,_⟩ := regularEnergyAnnularInverse_mesh_coordinates (S j) D hL
  apply hLift (S j) D L x hx p
  filter_upwards [hCurve] with τ hτ
  refine ⟨hSmooth (p τ),hτ.2.2,?_⟩
  have h := hMargin R hR a ha (z τ) hτ.1 hτ.2.1
  have heq : DS.translate x (y τ - DS.translate (L⁻¹ • a) (A.y t)) =
      DS.translate x (y τ) - A.y t := by
    have hCancel : DS.translate x (DS.translate (L⁻¹ • a) (A.y t)) = A.y t := by
      simpa only [x, neg_neg] using regularEnergy_translate_cancel (-(L⁻¹ • a)) (A.y t)
    rw [regularEnergy_translate_sub,hCancel]
  rw [← heq,xNorm_translate]
  exact h

end QG.Scalar.Fields
