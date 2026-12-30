import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLie

/-! The odd curl and the free scalar vanish on an actual neighbourhood
of the marked rim. Both differentiations in the curl use that neighbourhood. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex QuotientPoint angular oddHarmonic oddCurl radialMap
  movePoints readScalar)
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields Canonical.Null

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b : ℝ} {D : Diamond e b z}

private theorem oddK_zero {h : Metric4} {a : QuotientPoint}
    (ha : ∀ᶠ q in 𝓝 a, ∀ n : Angle, h (radialMap D.q q n.val) = 0)
    (H : Harmonics) (j : ModeIndex) (v : QuotientPoint) : oddK D H h j v a = 0 := by
  let f := fun y : QuotientPoint =>
    (∫ n : Angle, dot3 (tangentBlock D h y n.val)
      (oddHarmonic (H.atMode j) n.val) ∂solid) / (2*angular j*(angular j-2)) / y.2^2
  have hf : f =ᶠ[𝓝 a] 0 := by
    filter_upwards [ha] with y hy
    simp [f,tangentBlock,hy,dot3,ScalarModel.metricPair]
  have h₁ := ha.self_of_nhds
  have h₂ : fderiv ℝ f a = 0 := by rw [hf.fderiv_eq]; simp
  change _ - a.2^2 * fderiv ℝ f a v = 0
  simp [h₂,tangentMix,h₁,ScalarModel.metricPair]

/-- A metric zero germ at each angle yields one collar for all the odd reads,
including the transverse derivative of the radial component. -/
theorem oddProfile_zero_near_rim {h : Source}
    (hzero : ∀ n : Angle, ZeroPerturbationGerm h (0,b • n.val)) :
    ∀ᶠ r in 𝓝 D.rim, ∀ (H : Harmonics) (j : ModeIndex), oddProfile D H h.1 j r = 0 := by
  have hRim : (0,D.rim) ∈ D.patch := D.chart.2.1 ⟨D.regular.2.2.2.2.2.1,le_rfl⟩
  have hQ := ((D.chart.2.2.1 0).1.contDiffAt (D.chart.1.mem_nhds hRim)).continuousAt
  have hV := faceWard_matchedRimZero hQ D.ends.2.2.2 hzero
  have hLine : Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 D.rim) (𝓝 (0,D.rim)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hLine.eventually hV.eventually_nhds.eventually_nhds] with r hr H j
  let k := fun v a => oddK D H h.1 j v a / a.2^2
  have hk (v : QuotientPoint) : k v =ᶠ[𝓝 (0,r)] 0 := by
    filter_upwards [hr] with a ha
    exact show oddK D H h.1 j v a / a.2^2 = 0 by rw [oddK_zero ha,zero_div]
  have hR := ((hk (1,0)).comp_tendsto
    (show Tendsto (fun y : ℝ => ((0 : ℝ),y)) (𝓝 r) (𝓝 (0,r)) from
      (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq
  have hU := ((hk (0,1)).comp_tendsto
    (show Tendsto (fun u : ℝ => (u,r)) (𝓝 0) (𝓝 (0,r)) from
      (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq
  dsimp only [Function.comp_def,Pi.zero_apply,k] at hR hU
  simp [oddProfile,hR,hU]

/-- At zero strength a displacement changes no scalar read, including low modes. -/
theorem vacuum_scalar_zero_near_rim {D : Diamond e b 0} {J R A : Source}
    (hJ : completeIn D J) (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false) (hφ : D.field = 0) :
    ∀ᶠ r in 𝓝 D.rim, ∀ (ξ : Four → Four) (H : Harmonics) (j : ModeIndex),
      rawEven D H (movePoints D.g D.field (A-R) ξ) j r 1 = 0 := by
  obtain ⟨U,hU,hRim,hZero,_⟩ := faceWard_vacuumGreenDifference_rim hJ hR hA
  let f (p : ℝ × Angle) := radialMap D.q (0,p.1) p.2.val
  have h0 : (0,D.rim) ∈ D.patch := D.chart.2.1 ⟨D.regular.2.2.2.2.2.1,le_rfl⟩
  have hQ := ((D.chart.2.2.1 0).1.contDiffAt (D.chart.1.mem_nhds h0)).continuousAt
  have hSub : ({D.rim} : Set ℝ) ×ˢ (univ : Set Angle) ⊆ interior (f ⁻¹' U) := by
    rintro ⟨r,n⟩ ⟨hr,_⟩
    change r = D.rim at hr
    subst r
    have h : ContinuousAt (fun p : ℝ × Angle => D.q (0,p.1)) (D.rim,n) :=
      hQ.comp (f := fun p : ℝ × Angle => ((0 : ℝ),p.1)) (x := (D.rim,n))
        (continuous_const.prodMk continuous_fst).continuousAt
    have hf : ContinuousAt f (D.rim,n) :=
      h.fst.prodMk (h.snd.smul (continuous_subtype_val.comp continuous_snd).continuousAt)
    apply mem_interior_iff_mem_nhds.mpr
    apply hf.preimage_mem_nhds
    apply hU.mem_nhds
    apply hRim
    simp only [f,radialMap,D.ends.2.2.2]
    exact ⟨rfl,by rw [norm_smul,mem_sphere_zero_iff_norm.mp n.property,mul_one,
      Real.norm_eq_abs,abs_of_pos D.regular.2.2.2.2.1]⟩
  let : CompactSpace Angle :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  obtain ⟨V,W,hV,_,hVW,hW,hf⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hSub
  filter_upwards [hV.mem_nhds (hVW rfl)] with r hr ξ H j
  have hz (n : Angle) : (A-R).2 (radialMap D.q (0,r) n.val) = 0 :=
    (hZero (f (r,n)) (interior_subset (s := f ⁻¹' U) (a := (r,n))
      (hf ⟨hr,hW (mem_univ n)⟩))).2
  simp only [Prod.snd_sub, Pi.sub_apply] at hz
  simp [rawEven,movePoints,hφ,readScalar,hz]

end QG.Scalar.Measurements.Stations
