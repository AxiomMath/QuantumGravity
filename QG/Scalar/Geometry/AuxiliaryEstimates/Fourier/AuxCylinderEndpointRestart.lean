import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderContinuation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Connected.Clopen

/-! Restart a cutoff orbit at a finite endpoint that still lies in its open chart. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A strong endpoint limit in the open chart extends the same autonomous orbit.
Only the fixed-cutoff vector field needs to be continuously differentiable at the limit. -/
theorem exists_autonomousFlow_restart_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U)
    {a b : ℝ} (hab : a < b) (u : ℝ → E) {x : E} (hx : x ∈ U)
    (hF : ContDiffAt ℝ 1 F x)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (F (u t)) t ∧ u t ∈ U)
    (hLim : Tendsto u (𝓝[Ioo a b] b) (𝓝 x)) :
    ∃ b' > b, ∃ w : ℝ → E, EqOn w u (Ioo a b) ∧
      ∀ t ∈ Ioo a b', HasDerivAt w (F (w t)) t ∧ w t ∈ U := by
  obtain ⟨v, hv, ε, hε, hD⟩ := hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ b
  have hb : b ∈ Ioo (b - ε) (b + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hV⟩ := eventually_nhds_iff_ball.mp
    (((hD b hb).continuousAt.eventually_mem (hU.mem_nhds (hv.symm ▸ hx))).and
      (Ioo_mem_nhds hb.1 hb.2 : ∀ᶠ t : ℝ in 𝓝 b, t ∈ Ioo (b - ε) (b + ε)))
  rw [Real.ball_eq_Ioo] at hV
  let w (t : ℝ) := if t < b then u t else v t
  have hEqU : EqOn w u (Ioo a b) := fun _ ht => ite_eq_left ht.2
  have hwb : w b = x := by simp [w, hv]
  have hLimW : Tendsto w (𝓝[Ioo a b] b) (𝓝 x) := hLim.congr'
    ((show ∀ᶠ t in 𝓝[Ioo a b] b, t ∈ Ioo a b from self_mem_nhdsWithin).mono fun t ht => (hEqU ht).symm)
  have hLeft : ∀ t ∈ Ioo a b, HasDerivAt w (F (w t)) t ∧ w t ∈ U := by
    intro t ht
    have hEq : w =ᶠ[𝓝 t] u := (show ∀ᶠ y in 𝓝 t, y ∈ Iio b from Iio_mem_nhds ht.2).mono fun y hy => ite_eq_left hy
    rw [hEqU ht]
    exact ⟨(hu t ht).1.congr_of_eventuallyEq hEq, (hu t ht).2⟩
  have hLimF : Tendsto (fun t => deriv w t) (𝓝[<] b) (𝓝 (F x)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    exact (hF.continuousAt.tendsto.comp hLimW).congr'
      ((show ∀ᶠ t in 𝓝[Ioo a b] b, t ∈ Ioo a b from self_mem_nhdsWithin).mono fun t ht => (hLeft t ht).1.deriv.symm)
  have hWContinuous : ContinuousWithinAt w (Ioo a b) b := by
    rw [ContinuousWithinAt, hwb]
    exact hLimW
  have hDbLeft : HasDerivWithinAt w (F x) (Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hLeft t ht).1.differentiableAt.differentiableWithinAt)
      hWContinuous (nhdsWithin_Ioo_eq_nhdsLT hab ▸ self_mem_nhdsWithin) hLimF
  have hDbRight : HasDerivWithinAt w (F x) (Ici b) b := by
    rw [← hv]
    exact (hD b hb).hasDerivWithinAt.congr (fun _ ht => ite_eq_right (not_lt.mpr ht)) (by simp [w])
  have hDb : HasDerivAt w (F (w b)) b := by
    rw [hwb]
    exact (hDbLeft.union hDbRight).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  refine ⟨b + δ, by linarith, w, hEqU, fun t ht => ?_⟩
  rcases lt_trichotomy t b with h | rfl | h
  · exact hLeft t ⟨ht.1, h⟩
  · exact ⟨hDb, hwb.symm ▸ hx⟩
  · obtain ⟨hVU, htV⟩ := hV t ⟨by linarith, ht.2⟩
    have hEq : w =ᶠ[𝓝 t] v := (show ∀ᶠ y in 𝓝 t, y ∈ Ioi b from Ioi_mem_nhds h).mono fun y hy => ite_eq_right (not_lt.mpr hy.le)
    rw [hEq.self_of_nhds]
    exact ⟨(hD t htV).congr_of_eventuallyEq hEq, hVU⟩

private theorem hasDerivAt_autonomous_neg_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {u : ℝ → E} {t : ℝ}
    (h : HasDerivAt u (F (u (-t))) (-t)) :
    HasDerivAt (fun y => u (-y)) (-F (u (-t))) t := by
  simpa [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg t)

private theorem tendsto_neg_nhdsWithin_Ioo (a b t : ℝ) :
    Tendsto (fun y : ℝ => -y) (𝓝[Ioo a b] t) (𝓝[Ioo (-b) (-a)] (-t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  exact (show ∀ᶠ y in 𝓝[Ioo a b] t, y ∈ Ioo a b from self_mem_nhdsWithin).mono
    fun _ hy => ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩

/-- A cutoff orbit whose velocity is bounded and whose state stays in a closed
subset of its open smooth chart extends through both endpoints. The velocity
bound may depend on the fixed cutoff. -/
theorem exists_cylinderFlow_restart_signed {ι : Type*} [Fintype ι]
    {F : (ι → CylinderL2) → (ι → CylinderL2)} {U K : Set (ι → CylinderL2)}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hF : ∀ x ∈ U, ContDiffAt ℝ 1 F x) {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (u : ℝ → ι → CylinderL2)
    (hu : ∀ t ∈ Ioo (-T) T, HasDerivAt u (F (u t)) t ∧ u t ∈ K ∧ ‖F (u t)‖ ≤ C) :
    ∃ T' > T, ∃ w : ℝ → ι → CylinderL2, EqOn w u (Ioo (-T) T) ∧
      ∀ t ∈ Ioo (-T') T', HasDerivAt w (F (w t)) t ∧ w t ∈ U := by
  have hEnd (b : ℝ) (hb : b ∈ Icc (-T) T) : ∃ x ∈ K, Tendsto u (𝓝[Ioo (-T) T] b) (𝓝 x) := by
    have hneg : -T < T := by linarith
    have hcl : b ∈ closure (Ioo (-T) T) := by rwa [closure_Ioo (ne_of_lt hneg)]
    have : (𝓝[Ioo (-T) T] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    obtain ⟨x, hLim⟩ := exists_cylinderFlow_endpoint_limit u (F ∘ u) hT hC hb
      (fun t ht => (hu t ht).1) fun t ht => (hu t ht).2.2
    exact ⟨x, hK.mem_of_tendsto hLim
      ((show ∀ᶠ t in 𝓝[Ioo (-T) T] b, t ∈ Ioo (-T) T from self_mem_nhdsWithin).mono
        fun t ht => (hu t ht).2.1), hLim⟩
  have hneg : -T < T := by linarith
  obtain ⟨xR, hxR, hLimR⟩ := hEnd T ⟨hneg.le, le_rfl⟩
  obtain ⟨xL, hxL, hLimL⟩ := hEnd (-T) ⟨le_rfl, hneg.le⟩
  obtain ⟨T₁, hT₁, u₁, he₁, hu₁⟩ := exists_autonomousFlow_restart_right hU hneg u
    (hKU hxR) (hF _ (hKU hxR)) (fun t ht => ⟨(hu t ht).1, hKU (hu t ht).2.1⟩) hLimR
  let v₁ (t : ℝ) := u₁ (-t)
  let F' (z : ι → CylinderL2) := -F z
  have hneg₁ : -T₁ < T := by linarith
  have hLim₁ : Tendsto u₁ (𝓝[Ioo (-T) T₁] (-T)) (𝓝 xL) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT (show -T < T₁ by linarith), ← nhdsWithin_Ioo_eq_nhdsGT hneg]
    exact hLimL.congr' ((show ∀ᶠ t in 𝓝[Ioo (-T) T] (-T), t ∈ Ioo (-T) T from
      self_mem_nhdsWithin).mono fun t ht => (he₁ ht).symm)
  have hLimV : Tendsto v₁ (𝓝[Ioo (-T₁) T] T) (𝓝 xL) :=
    hLim₁.comp (by simpa using tendsto_neg_nhdsWithin_Ioo (-T₁) T T)
  have hv₁ : ∀ t ∈ Ioo (-T₁) T, HasDerivAt v₁ (F' (v₁ t)) t ∧ v₁ t ∈ U := by
    intro t ht
    have hv := hu₁ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨hasDerivAt_autonomous_neg_time hv.1, hv.2⟩
  obtain ⟨T₂, hT₂, v₂, he₂, hv₂⟩ := exists_autonomousFlow_restart_right hU hneg₁ v₁
    (hKU hxL) (show ContDiffAt ℝ 1 F' xL from (hF _ (hKU hxL)).neg) hv₁ hLimV
  let T' := min T₁ T₂
  let w (t : ℝ) := v₂ (-t)
  refine ⟨T', lt_min hT₁ hT₂, w, ?_, ?_⟩
  · intro t ht
    change v₂ (-t) = u t
    rw [he₂ (show -t ∈ Ioo (-T₁) T from ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
    simpa [v₁] using he₁ ht
  · intro t ht
    have hv := hv₂ (-t) ⟨by linarith [ht.2, min_le_left T₁ T₂],
      by linarith [ht.1, min_le_right T₁ T₂]⟩
    have hd := hasDerivAt_autonomous_neg_time hv.1
    exact ⟨by simpa [w, F'] using hd, hv.2⟩

/-- Locally smooth vector fields give unique orbits on a connected open time set. -/
private theorem eqOn_autonomousFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {U : Set E} (hF : ∀ x ∈ U, ContDiffAt ℝ 1 F x)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J) {u v : ℝ → E}
    (hu : ∀ t ∈ J, HasDerivAt u (F (u t)) t ∧ u t ∈ U)
    (hv : ∀ t ∈ J, HasDerivAt v (F (v t)) t ∧ v t ∈ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h₀ : u t₀ = v t₀) : EqOn u v J := by
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hConn
  let A : Set J := {t | u t = v t}
  have hClosed : IsClosed A := isClosed_eq
    ((HasDerivAt.continuousOn fun t ht => (hu t ht).1).domRestrict)
    ((HasDerivAt.continuousOn fun t ht => (hv t ht).1).domRestrict)
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have htJ : t.val ∈ J := t.property
    have he : u t = v t := ht
    obtain ⟨L,S,hS,hL⟩ := (hF (u t) (hu t htJ).2).exists_lipschitzOnWith
    have huS := (hu t htJ).1.continuousAt.eventually_mem hS
    have hvS := (hv t htJ).1.continuousAt.eventually_mem (he ▸ hS)
    have hJ' : ∀ᶠ y in 𝓝 t.val, y ∈ J := hJ.mem_nhds htJ
    have hu' := hJ'.mono fun y hy => (hu y hy).1
    have hv' := hJ'.mono fun y hy => (hv y hy).1
    have hEq := ODE_solution_unique_of_eventually (v := fun _ y => F y) (s := fun _ => S)
      (Eventually.of_forall fun _ => hL) (hu'.and huS) (hv'.and hvS) he
    exact continuous_subtype_val.continuousAt.eventually hEq
  have hAll := IsClopen.eq_univ ⟨hClosed,hOpen⟩ (show A.Nonempty from ⟨⟨t₀,ht₀⟩, h₀⟩)
  intro t ht
  exact show (⟨t,ht⟩ : J) ∈ A from hAll.symm ▸ mem_univ _

/-- A strict a priori improvement yields a common target interval. This theorem
is applied separately at each cutoff, so the auxiliary field bound `C` and
local existence radius may depend on that cutoff. -/
theorem exists_cylinderFlow_signed_of_bootstrap {ι : Type*} [Fintype ι]
    {F : (ι → CylinderL2) → (ι → CylinderL2)} {U K : Set (ι → CylinderL2)}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hF : ∀ x ∈ U, ContDiffAt ℝ 1 F x) {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {x₀ : ι → CylinderL2} (hx₀ : x₀ ∈ U)
    (hImprove : ∀ r ∈ Ioc 0 T, ∀ u : ℝ → ι → CylinderL2, u 0 = x₀ →
      (∀ t ∈ Ioo (-r) r, HasDerivAt u (F (u t)) t ∧ u t ∈ U) →
      ∀ t ∈ Ioo (-r) r, u t ∈ K ∧ ‖F (u t)‖ ≤ C) :
    ∃ u : ℝ → ι → CylinderL2, u 0 = x₀ ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt u (F (u t)) t ∧ u t ∈ K := by
  classical
  let S : Set ℝ := {r ∈ Ioc 0 T | ∃ u : ℝ → ι → CylinderL2, u 0 = x₀ ∧
    ∀ t ∈ Ioo (-r) r, HasDerivAt u (F (u t)) t ∧ u t ∈ U}
  have hB : BddAbove S := ⟨T, fun r hr => hr.1.2⟩
  have hN : S.Nonempty := by
    obtain ⟨v,hv,ε,hε,hvD⟩ := (hF x₀ hx₀).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    obtain ⟨δ,hδ,hnear⟩ := eventually_nhds_iff_ball.mp
      ((hvD 0 ⟨by linarith, by linarith⟩).continuousAt.eventually_mem (hU.mem_nhds (hv.symm ▸ hx₀)))
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hnear
    let r := min T (min ε δ)
    have hr : 0 < r := lt_min hT (lt_min hε hδ)
    refine ⟨r, ⟨hr, min_le_left _ _⟩, v, hv, fun t ht => ?_⟩
    have hRε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    have hRδ : r ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hvD t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hnear t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  let R := sSup S
  have hR : 0 < R := by
    obtain ⟨r,hr⟩ := hN
    exact (show 0 < r from hr.1.1).trans_le (le_csSup hB hr)
  have hRT : R ≤ T := csSup_le hN fun _ hr => hr.1.2
  have hChoice (r : S) : ∃ v : ℝ → ι → CylinderL2, v 0 = x₀ ∧
      ∀ t ∈ Ioo (-r.val) r.val, HasDerivAt v (F (v t)) t ∧ v t ∈ U := r.property.2
  choose v hv₀ hv using hChoice
  have hCover (t : ℝ) (ht : t ∈ Ioo (-R) R) : ∃ r : S, t ∈ Ioo (-r.val) r.val := by
    have htR : |t| < R := abs_lt.mpr ht
    obtain ⟨r,hr,htr⟩ := (lt_csSup_iff hB hN).mp htR
    exact ⟨⟨r,hr⟩, abs_lt.mp htr⟩
  let u (t : ℝ) := if ht : t ∈ Ioo (-R) R then v (hCover t ht).choose t else x₀
  have hAgree (r r' : S) : EqOn (v r) (v r') (Ioo (-(min r.val r'.val)) (min r.val r'.val)) := by
    have hr : 0 < r.val := r.property.1.1
    have hr' : 0 < r'.val := r'.property.1.1
    have hmin : 0 < min r.val r'.val := lt_min hr hr'
    refine eqOn_autonomousFlow hF isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun t ht => hv r t ⟨by linarith [ht.1, min_le_left r.val r'.val],
        ht.2.trans_le (min_le_left _ _)⟩)
      (fun t ht => hv r' t ⟨by linarith [ht.1, min_le_right r.val r'.val],
        ht.2.trans_le (min_le_right _ _)⟩) ⟨by linarith, hmin⟩ ((hv₀ r).trans (hv₀ r').symm)
  have hEq (r : S) : EqOn u (v r) (Ioo (-r.val) r.val) := by
    intro t ht
    have hr : r.val ≤ R := le_csSup hB r.property
    have htR : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], ht.2.trans_le hr⟩
    let r' := (hCover t htR).choose
    have ht' : t ∈ Ioo (-r'.val) r'.val := (hCover t htR).choose_spec
    have he : t ∈ Ioo (-(min r'.val r.val)) (min r'.val r.val) :=
      abs_lt.mp (lt_min (abs_lt.mpr ht') (abs_lt.mpr ht))
    exact (dite_eq_left htR).trans (hAgree r' r he)
  have hu₀ : u 0 = x₀ := by
    obtain ⟨r,hr⟩ := hN
    have hr₀ : 0 < r := hr.1.1
    exact (hEq ⟨r,hr⟩ (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr₀⟩)).trans (hv₀ ⟨r,hr⟩)
  have hu (t : ℝ) (ht : t ∈ Ioo (-R) R) : HasDerivAt u (F (u t)) t ∧ u t ∈ U := by
    obtain ⟨r,hr⟩ := hCover t ht
    have he : u =ᶠ[𝓝 t] v r := (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-r.val) r.val from
      Ioo_mem_nhds hr.1 hr.2).mono fun _ hs => hEq r hs
    rw [hEq r hr]
    exact ⟨(hv r t hr).1.congr_of_eventuallyEq he, (hv r t hr).2⟩
  have hBetter := hImprove R ⟨hR,hRT⟩ u hu₀ hu
  have hFinal : T = R := by
    by_contra! hf
    have hlt : R < T := lt_of_le_of_ne hRT (Ne.symm hf)
    obtain ⟨r,hr,w,he,hw⟩ := exists_cylinderFlow_restart_signed hU hK hKU hF hR hC u
      (fun t ht => ⟨(hu t ht).1,hBetter t ht⟩)
    let r' := min r T
    have hr' : R < r' := lt_min hr hlt
    have hmem : r' ∈ S := by
      refine ⟨⟨hR.trans hr', min_le_right _ _⟩, w, ?_, fun t ht => ?_⟩
      · exact (he (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith,hR⟩)).trans hu₀
      · have hle : r' ≤ r := min_le_left _ _
        exact hw t ⟨by linarith [ht.1], ht.2.trans_le hle⟩
    exact (not_lt_of_ge (le_csSup hB hmem)) hr'
  exact ⟨u,hu₀,fun t ht => ⟨(hu t (hFinal ▸ ht)).1,(hBetter t (hFinal ▸ ht)).1⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
