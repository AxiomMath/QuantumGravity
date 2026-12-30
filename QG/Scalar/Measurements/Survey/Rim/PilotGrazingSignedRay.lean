import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedWidth
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

/-! Signed extensions of the predicted canonical rays with their Gaussian widths. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Matrix ContDiff Topology Matrix.Norms.Elementwise

open private pilotFlow_constant from QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

set_option autoImplicit false
set_option maxHeartbeats 1100000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private theorem pilotConeSpray_agree {g : Param → Metric4} {U : Set PilotRayState}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (pilotParamConeSpray g) U)
    {u v : ℝ → PilotRayState} {b : ℝ}
    (hu : ∀ t ∈ Icc 0 b, u t ∈ U ∧ HasDerivAt u (pilotParamConeSpray g (u t)) t)
    (hv : ∀ t ∈ Icc 0 b, v t ∈ U ∧ HasDerivAt v (pilotParamConeSpray g (v t)) t)
    (hStart : u 0 = v 0) : EqOn u v (Icc 0 b) := by
  let S := u '' Icc 0 b ∪ v '' Icc 0 b
  have huC : ContinuousOn u (Icc 0 b) := fun t ht => (hu t ht).2.continuousAt.continuousWithinAt
  have hvC : ContinuousOn v (Icc 0 b) := fun t ht => (hv t ht).2.continuousAt.continuousWithinAt
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn huC).union (isCompact_Icc.image_of_continuousOn hvC)
  have hSU : S ⊆ U := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (hu t ht).1
    · exact (hv t ht).1
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    (f := pilotParamConeSpray g) (fun a ha => by
      obtain ⟨L, V, hV, hLip⟩ := (hf.contDiffAt (hU.mem_nhds (hSU ha))).exists_lipschitzOnWith
      exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => pilotParamConeSpray g) (s := fun _ => S)
    (fun _ _ => hL) huC (fun t ht => (hu t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hvC (fun t ht => (hv t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hStart

/-- Extend a predicted canonical ray and its width on a signed interval
uniform over the compact set of launch states. -/
theorem pilotGrazingSignedRay {g : Param → Metric4} {K U : Set PilotRayState}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hp : ∀ a ∈ U, a.2.2.2 ≠ 0) (hf : ContDiffOn ℝ 1 (pilotParamConeSpray g) U)
    {A B C : PilotRayState → Mat}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U)
    (hAs : ∀ x ∈ U, (A x)ᵀ = A x) (hCs : ∀ x ∈ U, (C x)ᵀ = C x) :
    ∃ T > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ {θ : Param} {t₀ : ℝ}, t₀ ∈ Ioc 0 T →
    ∀ y p : ℝ → Space3, ScalarModel.Stations.ray (g θ) 0 t₀ y p → (θ,0,y 0,p 0) ∈ K →
    (∀ t ∈ Icc 0 t₀, (θ,t,y t,p t) ∈ U) →
    ∃ (Y P : ℝ → Space3) (Z : ℝ → Mat), EqOn Y y (Icc 0 t₀) ∧ EqOn P p (Icc 0 t₀) ∧
      ScalarModel.Stations.ray (g θ) (-T) T Y P ∧ Z 0 = Complex.I • 1 ∧
      ∀ t ∈ Icc (-T) T, let a : PilotRayState := (θ,t,Y t,P t)
        a ∈ U ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B a i j‖ ≤ R ∧ ‖C a i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A a) (B a) (C a) (Z t) i j) t) ∧
        (∀ v, (1/2:ℝ)*‖v‖^2 ≤ grazingGaussianImag (Z t) v) := by
  obtain ⟨δ, hδ, R, hR, hWidth⟩ := pilotGrazingSignedWidth hK hU hKU hf hA hB hC hAs hCs
  let T := δ / 2
  have hT : 0 < T := half_pos hδ
  have hTδ : T < δ := half_lt_self hδ
  have hDates : Icc (-T) T ⊆ Ioo (-δ) δ :=
    fun _ ht => ⟨(neg_lt_neg hTδ).trans_le ht.1, ht.2.trans_lt hTδ⟩
  refine ⟨T, hT, R, hR, ?_⟩
  intro θ t₀ ht₀ y p hRay hStart hForwardU
  obtain ⟨u, Z, hu₀, hZ₀, hu⟩ := hWidth (θ, 0, y 0, p 0) hStart
  let Y (t : ℝ) := (u t).2.2.1
  let P (t : ℝ) := (u t).2.2.2
  let forward (t : ℝ) : PilotRayState := (θ, t, y t, p t)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt u (pilotParamConeSpray g (u t)) t := (hu t (Ioo_subset_Icc_self ht)).2.1
  have hParam (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (u t).1 = θ :=
    (pilotFlow_constant hδ (fun s hs => (hDeriv s hs).fst) ht).trans (congrArg Prod.fst hu₀)
  have hClock (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (u t).2.1 = t := by
    have hDiff (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
        HasDerivAt (fun v => (u v).2.1 - v) 0 s := by
      have h : HasDerivAt (fun v => (u v).2.1) 1 s := (hDeriv s hs).snd.fst
      have h' := h.fun_sub (hasDerivAt_id s)
      change HasDerivAt (fun v => (u v).2.1 - v) ((1:ℝ) - 1) s at h'
      rwa [sub_self] at h'
    exact sub_eq_zero.mp ((pilotFlow_constant hδ hDiff ht).trans (by simp [hu₀]))
  have hState (t : ℝ) (ht : t ∈ Icc (-T) T) : u t = (θ, t, Y t, P t) :=
    Prod.ext (hParam t (hDates ht)) (Prod.ext (hClock t (hDates ht)) rfl)
  have hForward (t : ℝ) (ht : t ∈ Icc 0 t₀) :
      HasDerivAt forward (pilotParamConeSpray g (forward t)) t := by
    obtain ⟨_, hy, hp⟩ := hRay t ht
    exact (hasDerivAt_const t θ).prodMk ((hasDerivAt_id t).prodMk (hy.prodMk hp))
  have hForwardDates : Icc 0 t₀ ⊆ Icc (-T) T :=
    fun _ ht => ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2.trans ht₀.2⟩
  have hAgree : EqOn u forward (Icc 0 t₀) :=
    pilotConeSpray_agree hU hf
      (fun t ht => ⟨(hu t (Ioo_subset_Icc_self (hDates (hForwardDates ht)))).1,
        hDeriv t (hDates (hForwardDates ht))⟩)
      (fun t ht => ⟨hForwardU t ht, hForward t ht⟩) hu₀
  refine ⟨Y, P, Z, fun t ht => congrArg (fun a : PilotRayState => a.2.2.1) (hAgree ht),
    fun t ht => congrArg (fun a : PilotRayState => a.2.2.2) (hAgree ht), ?_, hZ₀, ?_⟩
  · intro t ht
    have h := (hDeriv t (hDates ht)).snd.snd
    change HasDerivAt (fun s => (Y s, P s))
      (pilotConeVector (g (u t).1) (u t).2.1 (Y t) (P t)) t at h
    rw [hParam t (hDates ht), hClock t (hDates ht)] at h
    exact ⟨hp (u t) (hu t (Ioo_subset_Icc_self (hDates ht))).1, h.fst, h.snd⟩
  · intro t ht
    obtain ⟨hUt, _, hSym, hBounds, hRiccati, hImag⟩ := hu t (Ioo_subset_Icc_self (hDates ht))
    rw [hState t ht] at hUt hBounds hRiccati
    exact ⟨hUt, hSym, hBounds, hRiccati, hImag⟩

end QG.Scalar.Measurements.Stations
