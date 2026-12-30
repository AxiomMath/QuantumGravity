import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayFlow
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLocalFlow

/-! The exact canonical spray with the seed parameter frozen along trajectories. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev PilotRayState := Param × (ℝ × Space3 × Space3)

def pilotParamConeSpray (g : Param → Metric4) (a : PilotRayState) : PilotRayState :=
  (0,pilotConeSpray (g a.1) a.2)

theorem pilotParamConeSpray_contDiffOn {g : Param → Metric4} {U : Set PilotRayState}
    (hU : IsOpen U)
    (hC : ContDiffOn ℝ 2 (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2) U) :
    ContDiffOn ℝ 1 (pilotParamConeSpray g) U := by
  let B (a : PilotRayState) :=
    ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2
  have hD := hC.fderivWithin hU.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  suffices hPos : ContDiffOn ℝ 1 (fun a : PilotRayState =>
      (pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2).1) U by
    suffices hCov : ContDiffOn ℝ 1 (fun a : PilotRayState =>
        (pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2).2) U by
      exact contDiffOn_const.prodMk (contDiffOn_const.prodMk (hPos.prodMk hCov))
    apply contDiffOn_euclidean.mpr
    intro i
    apply ContDiffOn.neg
    apply (hD.clm_apply (contDiffOn_const (c := ((0 : Param),(0 : ℝ),axis i,(0 : Space3))))).congr
    intro a ha
    have hB := (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)
    have hInsert : HasFDerivAt (fun y : Space3 => (a.1,a.2.1,y,a.2.2.2))
        ((0 : Space3 →L[ℝ] Param).prod ((0 : Space3 →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.id ℝ Space3).prod (0 : Space3 →L[ℝ] Space3)))) a.2.2.1 :=
      (hasFDerivAt_const a.1 a.2.2.1).prodMk
      ((hasFDerivAt_const a.2.1 a.2.2.1).prodMk ((hasFDerivAt_id a.2.2.1).prodMk
        (hasFDerivAt_const a.2.2.2 a.2.2.1)))
    have h := hB.hasFDerivAt.comp a.2.2.1 hInsert
    rw [fderivWithin_of_isOpen hU ha]
    change fderiv ℝ (B ∘ fun y : Space3 => (a.1,a.2.1,y,a.2.2.2)) a.2.2.1 (axis i) = _
    rw [h.fderiv]
    simp
  apply contDiffOn_euclidean.mpr
  intro i
  apply (hD.clm_apply (contDiffOn_const (c := ((0 : Param),(0 : ℝ),(0 : Space3),axis i)))).congr
  intro a ha
  have hB := (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)
  have hInsert : HasFDerivAt (fun p : Space3 => (a.1,a.2.1,a.2.2.1,p))
      ((0 : Space3 →L[ℝ] Param).prod ((0 : Space3 →L[ℝ] ℝ).prod
        ((0 : Space3 →L[ℝ] Space3).prod (ContinuousLinearMap.id ℝ Space3)))) a.2.2.2 :=
    (hasFDerivAt_const a.1 a.2.2.2).prodMk
    ((hasFDerivAt_const a.2.1 a.2.2.2).prodMk ((hasFDerivAt_const a.2.2.1 a.2.2.2).prodMk
      (hasFDerivAt_id a.2.2.2)))
  have h := hB.hasFDerivAt.comp a.2.2.2 hInsert
  rw [fderivWithin_of_isOpen hU ha]
  change fderiv ℝ (B ∘ fun p : Space3 => (a.1,a.2.1,a.2.2.1,p)) a.2.2.2 (axis i) = _
  rw [h.fderiv]
  simp

private theorem pilotFlow_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} {ε : ℝ} (hε : 0 < ε)
    (hDeriv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt v 0 t) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    v t = v 0 :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected
    (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hDeriv s hs).deriv) ht ⟨neg_lt_zero.mpr hε,hε⟩

/-- A jointly smooth cone on an annulus admits one normalized flow time and
launch radius for every seed and disk in the compact set of rim germs. -/
theorem pilotParam_normalizedFlow {g : Param → Metric4} {X : Set Param}
    (hX : IsCompact X) (O : Fin 5 → Disk) {b lo hi T : ℝ} (hb : 0 < b)
    (hAnnulus : b ∈ Ioo lo hi) (hT : 0 < T) {U : Set PilotRayState}
    (hU : IsOpen U) (hRim : ∀ θ ∈ X, ∀ i, (θ,0,b • (O i).center,-(O i).center) ∈ U)
    (hSmooth : ContDiffOn ℝ 2 (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2) U) :
    ∃ T₁ > 0, T₁ ≤ T ∧ ∃ ρ > 0, ∀ θ ∈ X, ∀ i y₀ p₀,
      ((0 : ℝ),y₀,p₀) ∈ ball (0,b • (O i).center,-(O i).center) ρ →
      ∃ y p : ℝ → Space3, ScalarModel.Stations.ray (g θ) 0 T₁ y p ∧
        y 0 = y₀ ∧ p 0 = p₀ ∧
        ∀ t ∈ Icc 0 T₁, ‖y t‖ ∈ Ioo lo hi ∧ ‖p t‖ ∈ Ioo (1 / 2) 2 := by
  let start (i : Fin 5) (θ : Param) : PilotRayState := (θ,0,b • (O i).center,-(O i).center)
  let K := ⋃ i, start i '' X
  have hK : IsCompact K := isCompact_iUnion fun i => hX.image (by unfold start; fun_prop)
  let W : Set PilotRayState := {a | ‖a.2.2.1‖ ∈ Ioo lo hi ∧ ‖a.2.2.2‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hW : IsOpen W :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous (fun a : PilotRayState => ‖a.2.2.1‖))).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous (fun a : PilotRayState => ‖a.2.2.2‖)))
  have hKW : K ⊆ U ∩ W := by
    intro a ha
    obtain ⟨i,θ,hθ,rfl⟩ := mem_iUnion.mp ha
    refine ⟨hRim θ hθ i, ?_, ?_⟩
    · change ‖b • (O i).center‖ ∈ Ioo lo hi
      simpa only [norm_smul, Real.norm_of_nonneg hb.le, (O i).unit, mul_one] using hAnnulus
    · change ‖-(O i).center‖ ∈ Ioo (1 / 2 : ℝ) 2
      rw [norm_neg,(O i).unit]
      norm_num
  obtain ⟨ε,hε,hFlow⟩ := pilotCompact_localFlow (hU.inter hW) hK hKW
    ((pilotParamConeSpray_contDiffOn hU hSmooth).mono inter_subset_left)
  let T₁ := min T (ε / 2)
  refine ⟨T₁,lt_min hT (half_pos hε),min_le_left _ _,ε,hε,?_⟩
  intro θ hθ i y₀ p₀ hStart
  let a : PilotRayState := (θ,0,y₀,p₀)
  have ha : a ∈ ball (start i θ) ε := by
    simp only [mem_ball] at hStart ⊢
    change dist (θ,((0 : ℝ),y₀,p₀)) (θ,((0 : ℝ),b • (O i).center,-(O i).center)) < ε
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hStart
  obtain ⟨v,hv₀,hv⟩ := hFlow (start i θ) (mem_iUnion.mpr ⟨i,θ,hθ,rfl⟩) a ha
  let y (t : ℝ) := (v t).2.2.1
  let p (t : ℝ) := (v t).2.2.2
  have hDate (t : ℝ) (ht : t ∈ Icc 0 T₁) : t ∈ Ioo (-ε) ε :=
    ⟨(neg_lt_zero.mpr hε).trans_le ht.1, (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)⟩
  have hParam (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : (v t).1 = θ := by
    have hEq := pilotFlow_constant hε (fun s hs => (hv s hs).2.fst) ht
    exact hEq.trans (congrArg Prod.fst hv₀)
  have hClock (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : (v t).2.1 = t := by
    have hDeriv (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
        HasDerivAt (fun t => (v t).2.1 - t) 0 s := by
      have h : HasDerivAt (fun t => (v t).2.1) 1 s := (hv s hs).2.snd.fst
      have h' := h.fun_sub (hasDerivAt_id s)
      change HasDerivAt (fun t => (v t).2.1 - t) ((1 : ℝ) - 1) s at h'
      rwa [sub_self] at h'
    exact sub_eq_zero.mp ((pilotFlow_constant hε hDeriv ht).trans (by simp [hv₀,a]))
  have hW' (t : ℝ) (ht : t ∈ Icc 0 T₁) : ‖y t‖ ∈ Ioo lo hi ∧ ‖p t‖ ∈ Ioo (1 / 2) 2 :=
    (hv t (hDate t ht)).1.2
  refine ⟨y,p,?_,by simp [y,hv₀,a],by simp [p,hv₀,a],hW'⟩
  intro t ht
  have hd := (hv t (hDate t ht)).2.snd.snd
  change HasDerivAt (fun s => (v s).2.2)
    (pilotConeVector (g (v t).1) (v t).2.1 (y t) (p t)) t at hd
  rw [hParam t (hDate t ht),hClock t (hDate t ht)] at hd
  exact ⟨norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ) / 2).trans (hW' t ht).2.1),
    hd.fst,hd.snd⟩

end QG.Scalar.Measurements.Stations
