import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit
import QG.Scalar.Measurements.Area.Modular.AreaAngularLogitGraph

/-! Bochner L² profiles and their exact countable angular coefficients. -/

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open private enclosureProfile_norm from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit

variable {ι : Type} [Countable ι] [DecidableEq ι]

private abbrev Modes (ι : Type) := lp (fun _ : ι => ℂ) 2
private abbrev slot (i : ι) : ℂ →L[ℂ] Modes ι :=
  lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i
private abbrev coefficient (i : ι) : Modes ι →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i

private def profileColumn (μ : Measure ℝ) (i : ι) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp (Modes ι) 2 μ where
  toLinearMap := (slot i).compLpₗ 2 μ
  norm_map' f := by
    change ‖(slot i).compLp f‖ = ‖f‖
    rw [enclosureProfile_norm, enclosureProfile_norm]
    congr 1
    apply integral_congr_ae
    filter_upwards [(slot i).coeFn_compLp f] with x hx
    rw [hx, lp.singleContinuousLinearMap_apply, lp.norm_single]
    norm_num

omit [Countable ι] in
private theorem profileColumn_pair (μ : Measure ℝ) (i : ι) (f : Lp ℂ 2 μ)
    (g : Lp (Modes ι) 2 μ) :
    ⟪profileColumn μ i f,g⟫_ℂ = ⟪f,(coefficient i).compLp g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(slot i).coeFn_compLp f, (coefficient i).coeFn_compLp g] with x hx hy
  change ⟪(slot i).compLp f x,g x⟫_ℂ = ⟪f x,(coefficient i).compLp g x⟫_ℂ
  rw [hx,hy,lp.singleContinuousLinearMap_apply,lp.inner_single_left]
  rfl

private theorem profileColumn_total (μ : Measure ℝ) (u : Lp (Modes ι) 2 μ)
    (h : ∀ (i : ι) (f : Lp ℂ 2 μ), ⟪profileColumn μ i f,u⟫_ℂ = 0) : u = 0 := by
  have hZero (i : ι) : (coefficient i).compLp u = 0 := by
    have hPair := profileColumn_pair μ i ((coefficient i).compLp u) u
    rw [h] at hPair
    exact inner_self_eq_zero.mp hPair.symm
  have hCoeff : ∀ᵐ x ∂μ, ∀ i : ι, u x i = 0 := by
    apply ae_all_iff.mpr
    intro i
    have h := (coefficient i).coeFn_compLp u
    rw [hZero] at h
    filter_upwards [h, Lp.coeFn_zero ℂ 2 μ] with x hx hy
    exact hx.symm.trans hy
  apply Lp.ext
  filter_upwards [hCoeff, Lp.coeFn_zero (Modes ι) 2 μ] with x hx hz
  rw [hz]
  exact lp.ext (funext hx)

private theorem profileHilbertSum (μ : Measure ℝ) :
    IsHilbertSum ℂ (fun _ : ι => Lp ℂ 2 μ) (profileColumn μ) := by
  refine IsHilbertSum.mk ?_ ?_
  · intro i j hij f g
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [(slot i).coeFn_compLp f,(slot j).coeFn_compLp g] with x hx hy
    change ⟪(slot i).compLp f x,(slot j).compLp g x⟫_ℂ = 0
    rw [hx,hy,lp.singleContinuousLinearMap_apply,lp.singleContinuousLinearMap_apply,
      lp.inner_single_left, lp.single_apply_ne _ _ _ hij]
    exact inner_zero_right _
  · let K : Submodule ℂ (Lp (Modes ι) 2 μ) := ⨆ i, LinearMap.range (profileColumn μ i).toLinearMap
    change ⊤ ≤ K.topologicalClosure
    have hK : Kᗮ = ⊥ := by
      apply le_antisymm _ bot_le
      intro u hu
      rw [Submodule.mem_bot]
      apply profileColumn_total μ
      intro i f
      exact (K.mem_orthogonal u).mp hu _ (Submodule.mem_iSup_of_mem i ⟨f,rfl⟩)
    rw [← K.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]

/-- Parseval as an isometry between angular families of scalar profiles
and profiles valued in the full complex angular carrier. -/
def areaEnclosureProfileCoordinates (μ : Measure ℝ) :
    Lp (Modes ι) 2 μ ≃ₗᵢ[ℂ] lp (fun _ : ι => Lp ℂ 2 μ) 2 :=
  (profileHilbertSum μ).linearIsometryEquiv

theorem areaEnclosureProfileCoordinates_apply_ae (μ : Measure ℝ)
    (u : Lp (Modes ι) 2 μ) (i : ι) :
    areaEnclosureProfileCoordinates μ u i =ᵐ[μ] fun x => u x i := by
  have h : areaEnclosureProfileCoordinates μ u i = (coefficient i).compLp u := by
    apply ext_inner_left ℂ
    intro f
    rw [← lp.inner_single_left i f (areaEnclosureProfileCoordinates μ u),
      ← (areaEnclosureProfileCoordinates μ).symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply]
    change ⟪(profileHilbertSum μ).linearIsometryEquiv.symm (lp.single 2 i f),u⟫_ℂ = _
    rw [(profileHilbertSum μ).linearIsometryEquiv_symm_apply_single]
    exact profileColumn_pair μ i f u
  rw [h]
  exact (coefficient i).coeFn_compLp u

end QG.Scalar.Laboratory
