import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingReflectedSky
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Compare the actual signed affine flow with the existing forward sky. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private compactTube_vectorField from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

set_option maxHeartbeats 1000000 in
/-- A forward ray is the restriction of the signed affine flow with the same initial point
and its actual one-sided launch derivative. -/
theorem signedRay_eq_of_forwardLaunch {V : Set (ℝ × Four)} (hV : IsOpen V) {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    {a b : ℝ} (hb : 0 < b) {U X W : ℝ → Four}
    (hGeo : geodesic (g a) U (Icc 0 b))
    (hOld : ∀ t ∈ Icc 0 b, (a,U t) ∈ V)
    (hNew : ∀ t ∈ Icc 0 b, (a,X t) ∈ V ∧ HasDerivAt X (W t) t ∧
      HasDerivAt W (-connectionAlong (g a) (X t) (W t) (W t)) t)
    (hTip : U 0 = X 0) (hVel : HasDerivWithinAt U (W 0) (Icc 0 b) 0) :
    EqOn U X (Icc 0 b) := by
  let I := Icc (0 : ℝ) b
  let D := Ioo (0 : ℝ) b
  let Z (t : ℝ) := ((a,U t),derivWithin U I t)
  let Z' (t : ℝ) := ((a,X t),W t)
  let f := signedGeodesicSpray g
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl,hb.le⟩
  have hUZ : ContinuousOn Z I :=
    (continuousOn_const.prodMk (hGeo.1 0).continuousOn).prodMk
      ((hGeo.1 2).continuousOn_derivWithin (uniqueDiffOn_Icc hb) (by decide))
  have hXDer (t : ℝ) (ht : t ∈ I) : HasDerivAt Z' (f (Z' t)) t :=
    ((hasDerivAt_const t a).prodMk (hNew t ht).2.1).prodMk (hNew t ht).2.2
  have hXZ : ContinuousOn Z' I := HasDerivAt.continuousOn hXDer
  have hOldDer (t : ℝ) (ht : t ∈ D) : HasDerivAt Z (f (Z t)) t := by
    have hEq : Z =ᶠ[𝓝 t] fun s => ((a,U s),deriv U s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change ((a,U s),derivWithin U I s) = _
      rw [derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)]
    rw [hEq.self_of_nhds]
    exact (signedGeodesic_hasDerivAt_spray hGeo ht).congr_of_eventuallyEq hEq
  let K := Z '' I ∪ Z' '' I
  have hCompact : IsCompact K := (isCompact_Icc.image_of_continuousOn hUZ).union
    (isCompact_Icc.image_of_continuousOn hXZ)
  have hK : K ⊆ V ×ˢ (univ : Set Four) := by
    rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact ⟨hOld s hs,mem_univ _⟩
    · exact ⟨(hNew s hs).1,mem_univ _⟩
  have hSpray : ContDiffOn ℝ (1 : ℕ) f (V ×ˢ (univ : Set Four)) :=
    signedGeodesicSpray_contDiffOn hV (n := 1) hg hInv
  obtain ⟨O,F,L,lips,hO,hKO,hOV,hAgree,hF,_,hLip⟩ :=
    compactTube_vectorField (m := 1) (by decide) (hV.prod isOpen_univ) hCompact hK hSpray
  have hFZ (t : ℝ) (ht : t ∈ I) : F (Z t) = f (Z t) :=
    hAgree (hKO (Or.inl ⟨t,ht,rfl⟩))
  have hFZ' (t : ℝ) (ht : t ∈ I) : F (Z' t) = f (Z' t) :=
    hAgree (hKO (Or.inr ⟨t,ht,rfl⟩))
  have hNear : D ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb
  have hLimitZ : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 (Z 0)) :=
    (hUZ 0 h0).mono_left (nhdsWithin_le_of_mem (mem_of_superset hNear Ioo_subset_Icc_self))
  have hLimitDer : Tendsto (deriv Z) (𝓝[>] (0 : ℝ)) (𝓝 (F (Z 0))) := by
    have h := (hF.continuous.continuousAt (x := Z 0)).tendsto.comp hLimitZ
    apply h.congr'
    filter_upwards [hNear] with s hs
    exact (hFZ s (Ioo_subset_Icc_self hs)).trans (hOldDer s hs).deriv.symm
  have hOld0 : HasDerivWithinAt Z (F (Z 0)) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hOldDer t ht).differentiableAt.differentiableWithinAt)
      ((hUZ 0 h0).mono Ioo_subset_Icc_self) hNear hLimitDer
  have hEq0 : Z 0 = Z' 0 := by
    change ((a,U 0),derivWithin U I 0) = ((a,X 0),W 0)
    rw [hTip,hVel.derivWithin (uniqueDiffOn_Icc hb 0 h0)]
  have hEq : EqOn Z Z' I := by
    apply ODE_solution_unique (v := fun _ => F) (fun _ => hLip) hUZ _ hXZ _ hEq0
    · intro t ht
      rcases ht.1.eq_or_lt with he | hp
      · subst t
        exact hOld0
      · rw [hFZ t (Ico_subset_Icc_self ht)]
        exact (hOldDer t ⟨hp,ht.2⟩).hasDerivWithinAt
    · intro t ht
      rw [hFZ' t (Ico_subset_Icc_self ht)]
      exact (hXDer t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  exact fun t ht => congrArg (fun p : (ℝ × Four) × Four => p.1.2) (hEq ht)

end QG.Scalar.Laboratory
