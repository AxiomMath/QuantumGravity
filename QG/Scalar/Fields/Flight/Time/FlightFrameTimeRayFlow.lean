import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedWidth
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingConeHamilton
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

/-! Signed canonical rays and Gaussian widths launched at arbitrary physical dates. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Matrix Set ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace Matrix Topology Matrix.Norms.Elementwise

open private pilotFlow_constant from QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

set_option autoImplicit false

local notation "Mat" => Matrix Axis Axis ℂ

theorem flight_frame_time_ray_flow {g : Param → Metric4} {K U : Set PilotRayState}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hC : ContDiffOn ℝ ∞ (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2) U)
    (hEuler : ∀ a ∈ U, ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2 =
      ⟪a.2.2.2,(pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2).1⟫_ℝ) :
    ∃ T > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ (θ : Param) (s : ℝ) (y p : Space3), (θ,s,y,p) ∈ K →
    ∃ (Y P v w : ℝ → Space3) (A B C Z : ℝ → Mat),
      Y 0 = y ∧ P 0 = p ∧ Z 0 = Complex.I • 1 ∧
      (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-T) T) ∧
        ContinuousOn (fun t => C t i j) (Icc (-T) T)) ∧
      ∀ t ∈ Icc (-T) T, (θ,s+t,Y t,P t) ∈ U ∧
        HasDerivAt Y (v t) t ∧ HasDerivAt P (w t) t ∧
        (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun b => Z b i j)
          (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
        (∀ X : Space3, (1/2:ℝ)*‖X‖^2 ≤ grazingGaussianImag (Z t) X) ∧
        ∀ F : Space3 × Space3 → ℂ,
          F =ᶠ[𝓝 0] (fun u => (ScalarModel.Stations.coneFrequency (g θ) (s+t)
            (Y t+u.1) (P t+u.2) : ℂ)) →
          PilotGrazingHamiltonJets F (P t) (v t) (w t) (A t) (B t) (C t) := by
  obtain ⟨A₀, B₀, C₀, hA, hB, hC₀, hASym, hCSym, hHamilton⟩ :=
    pilotGrazingConeHamilton hU hC hEuler
  have hSpray := pilotParamConeSpray_contDiffOn hU (hC.of_le (by simp))
  obtain ⟨δ, hδ, R, hR, hWidth⟩ :=
    pilotGrazingSignedWidth hK hU hKU hSpray hA hB hC₀ hASym hCSym
  let T := δ / 2
  have hTδ : T < δ := half_lt_self hδ
  have hDates : Icc (-T) T ⊆ Ioo (-δ) δ :=
    fun _ ht => ⟨(neg_lt_neg hTδ).trans_le ht.1, ht.2.trans_lt hTδ⟩
  refine ⟨T, half_pos hδ, R, hR, ?_⟩
  intro θ s y p hStart
  obtain ⟨u, Z, hu₀, hZ₀, hu⟩ := hWidth (θ, s, y, p) hStart
  let Y (t : ℝ) := (u t).2.2.1
  let P (t : ℝ) := (u t).2.2.2
  let V (t : ℝ) := pilotConeVector (g θ) (s+t) (Y t) (P t)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt u (pilotParamConeSpray g (u t)) t := (hu t (Ioo_subset_Icc_self ht)).2.1
  have hParam (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (u t).1 = θ :=
    (pilotFlow_constant hδ (fun r hr => (hDeriv r hr).fst) ht).trans (congrArg Prod.fst hu₀)
  have hClock (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (u t).2.1 = s+t := by
    have hDiff (r : ℝ) (hr : r ∈ Ioo (-δ) δ) :
        HasDerivAt (fun b => (u b).2.1 - b) 0 r := by
      have h : HasDerivAt (fun b => (u b).2.1) 1 r := (hDeriv r hr).snd.fst
      have h' := h.fun_sub (hasDerivAt_id r)
      change HasDerivAt (fun b => (u b).2.1 - b) ((1 : ℝ) - 1) r at h'
      rwa [sub_self] at h'
    exact sub_eq_iff_eq_add.mp ((pilotFlow_constant hδ hDiff ht).trans (by simp [hu₀]))
  have hState (t : ℝ) (ht : t ∈ Icc (-T) T) : u t = (θ, s+t, Y t, P t) :=
    Prod.ext (hParam t (hDates ht)) (Prod.ext (hClock t (hDates ht)) rfl)
  have hRange : MapsTo u (Icc (-T) T) U :=
    fun t ht => (hu t (Ioo_subset_Icc_self (hDates ht))).1
  have hCont : ContinuousOn u (Icc (-T) T) :=
    fun t ht => (hDeriv t (hDates ht)).continuousAt.continuousWithinAt
  have hEntry (i j : Axis) : Continuous (fun M : Mat => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine ⟨Y, P, (fun t => (V t).1), (fun t => (V t).2), A₀ ∘ u, B₀ ∘ u, C₀ ∘ u, Z,
    by simp [Y, hu₀], by simp [P, hu₀], hZ₀,
    fun i j => ⟨(hEntry i j).comp_continuousOn (hB.continuousOn.comp hCont hRange),
      (hEntry i j).comp_continuousOn (hC₀.continuousOn.comp hCont hRange)⟩, ?_⟩
  intro t ht
  obtain ⟨hUt, hDu, hZSym, hBounds, hRate, hImag⟩ := hu t (Ioo_subset_Icc_self (hDates ht))
  have hYP := hDu.snd.snd
  change HasDerivAt (fun r => (Y r, P r))
    (pilotConeVector (g (u t).1) (u t).2.1 (Y t) (P t)) t at hYP
  rw [hParam t (hDates ht), hClock t (hDates ht)] at hYP
  have hAt : (θ, s+t, Y t, P t) ∈ U := hState t ht ▸ hUt
  refine ⟨hAt, hYP.fst, hYP.snd, hCSym _ hUt, hZSym, hBounds, hRate, hImag, ?_⟩
  intro F hF
  change PilotGrazingHamiltonJets F (P t) (V t).1 (V t).2
    (A₀ (u t)) (B₀ (u t)) (C₀ (u t))
  rw [hState t ht]
  exact hHamilton _ hAt F hF

end QG.Scalar.Fields
