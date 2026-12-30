import QG.Geometry.Constraints.Inversion
import QG.Geometry.Constraints.SobProduct

/-! Analytic reciprocal and square-root corrections through zero in the
completed weighted Sobolev spaces. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry

theorem bilinear_deriv_at_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) :
    HasFDerivAt (fun z : E × F => B z.1 z.2) (0 : E × F →L[ℝ] G) 0 := by
  convert B.isBoundedBilinearMap.hasFDerivAt (0 : E × F) using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [IsBoundedBilinearMap.deriv_apply]

private theorem analytic_inverse_at_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : E → E} (hzero : P 0 = 0) (ha : AnalyticAt ℝ P 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0) :
    ∃ G : E → E, G 0 = 0 ∧ AnalyticAt ℝ G 0 ∧ ∀ᶠ y in 𝓝 (0 : E), P (G y) = y := by
  obtain ⟨G, hG, hG0, _, _, hr⟩ :=
    analytic_inverse (A := ContinuousLinearEquiv.refl ℝ E) ha hd
  rw [hzero] at hG hG0 hr
  exact ⟨G, hG0, hG, hr⟩

theorem sob_reciprocal (s : ℕ) :
    ∃ R : Sob (s + 1) 0 → Sob (s + 1) 0, R 0 = 0 ∧ AnalyticAt ℝ R 0 ∧
      ∀ᶠ u in 𝓝 (0 : Sob (s + 1) 0), u + R u + sobMul s 0 0 u (R u) = 0 := by
  let V := Sob (s + 1) 0
  let B : V →L[ℝ] V →L[ℝ] V := sobMul s 0 0
  let P : V × V → V × V := fun z => (z.1, z.2 + B z.1 z.2)
  have hP0 : P 0 = 0 := by simp [P]
  have ha : AnalyticAt ℝ P 0 :=
    analyticAt_fst.prod (analyticAt_snd.add (B.analyticAt_bilinear 0))
  have hd : HasFDerivAt P (ContinuousLinearMap.id ℝ (V × V)) 0 := by
    let L := ContinuousLinearMap.fst ℝ V V
    let M := ContinuousLinearMap.snd ℝ V V
    have he : L.prod (M + 0) = ContinuousLinearMap.id ℝ (V × V) := by
      ext z <;> simp [L, M]
    rw [← he]
    exact L.hasFDerivAt.prodMk (M.hasFDerivAt.add (bilinear_deriv_at_zero B))
  obtain ⟨H, hH0, hH, hright⟩ := analytic_inverse_at_zero hP0 ha hd
  let L : V →L[ℝ] V × V := (ContinuousLinearMap.id ℝ V).prod (-ContinuousLinearMap.id ℝ V)
  let R : V → V := fun u => (H (L u)).2
  have hR0 : R 0 = 0 := by simp [R, hH0]
  have hL : AnalyticAt ℝ (⇑L) 0 := L.analyticAt 0
  have hHL : AnalyticAt ℝ H (L 0) := by simpa only [map_zero] using hH
  have haR : AnalyticAt ℝ R 0 := analyticAt_snd.comp (hHL.comp hL)
  refine ⟨R, hR0, haR, ?_⟩
  have ht : Tendsto L (𝓝 (0 : V)) (𝓝 (0 : V × V)) := by
    have hc : ContinuousAt L (0 : V) := L.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  filter_upwards [ht.eventually hright] with u hu
  have hfirst : (H (L u)).1 = u := congrArg Prod.fst hu
  have hsecond : R u + B (H (L u)).1 (R u) = -u := congrArg Prod.snd hu
  rw [hfirst] at hsecond
  change u + R u + B u (R u) = 0
  rw [add_assoc, hsecond, add_neg_cancel]

theorem sob_square_root (s : ℕ) :
    ∃ S : Sob (s + 1) 0 → Sob (s + 1) 0, S 0 = 0 ∧ AnalyticAt ℝ S 0 ∧
      ∀ᶠ u in 𝓝 (0 : Sob (s + 1) 0), (2 : ℝ) • S u + sobMul s 0 0 (S u) (S u) = u := by
  let V := Sob (s + 1) 0
  let B : V →L[ℝ] V →L[ℝ] V := sobMul s 0 0
  let P : V → V := fun v => v + (1 / 2 : ℝ) • B v v
  let I := ContinuousLinearMap.id ℝ V
  let D : V →L[ℝ] V × V := I.prod I
  have hP0 : P 0 = 0 := by simp [P]
  have hQ : AnalyticAt ℝ (fun v : V => B v v) 0 :=
    (B.analyticAt_bilinear (D 0)).comp (D.analyticAt 0)
  have ha : AnalyticAt ℝ P 0 := analyticAt_id.add (hQ.const_smul (c := (1 / 2 : ℝ)))
  have hdQ : HasFDerivAt (fun v : V => B v v) (0 : V →L[ℝ] V) 0 := by
    have hD : HasFDerivAt (⇑D) D 0 := D.hasFDerivAt
    have hB : HasFDerivAt (fun z : V × V => B z.1 z.2) (0 : V × V →L[ℝ] V) (D 0) := by
      rw [map_zero]
      exact bilinear_deriv_at_zero B
    simpa only [Function.comp_def, D, I, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_comp] using hB.comp 0 hD
  have hd : HasFDerivAt P (ContinuousLinearMap.id ℝ V) 0 := by
    have h := I.hasFDerivAt.add (hdQ.const_smul (1 / 2 : ℝ))
    rw [smul_zero, add_zero] at h
    exact h
  obtain ⟨H, hH0, hH, hright⟩ := analytic_inverse_at_zero hP0 ha hd
  let L : V →L[ℝ] V := (1 / 2 : ℝ) • I
  let S : V → V := H ∘ L
  have hS0 : S 0 = 0 := by simp [S, hH0]
  have hHL : AnalyticAt ℝ H (L 0) := by simpa only [map_zero] using hH
  refine ⟨S, hS0, hHL.comp (L.analyticAt 0), ?_⟩
  have ht : Tendsto L (𝓝 (0 : V)) (𝓝 (0 : V)) := by
    have hc : ContinuousAt L (0 : V) := L.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  filter_upwards [ht.eventually hright] with u hu
  have he : S u + (1 / 2 : ℝ) • B (S u) (S u) = (1 / 2 : ℝ) • u := hu
  have he' := congrArg (fun v : V => (2 : ℝ) • v) he
  simpa only [smul_add, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using he'

end QG.Geometry
