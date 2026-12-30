import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! Radial integrals anchored at the tilted graph, including the triangular orbit equation. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set
open QG.ScalarModel.Null (Duo QuotientPoint)
open scoped ContDiff Interval Matrix Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv radialSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The signed radial integral from the graph radius on the same date. -/
def seedMasterTiltedPrimitive (s R : ℝ) (F : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  ∫ t in (R-p.1/s)..p.2, F (p.1,t)

private theorem tiltedPrimitive_anchor {s : ℝ} (hs : 0 < s) (R r : ℝ) :
    R-s*(R-r)/s = r := by
  field_simp
  ring

private theorem tiltedPrimitive_rectangle {s R r : ℝ} (hs : 0 < s) {O : Set QuotientPoint}
    (hO : O ∈ 𝓝 (s*(R-r),r)) :
    ∃ U J : Set ℝ, IsOpen U ∧ IsOpen J ∧ OrdConnected J ∧
      (s*(R-r),r) ∈ U ×ˢ J ∧ U ×ˢ J ⊆ O ∧
      MapsTo (fun u => R-u/s) U J := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hO
  let J := ball r ε
  let k (u : ℝ) := R-u/s
  let U := ball (s*(R-r)) ε ∩ k ⁻¹' J
  have hk : Continuous k := continuous_const.sub (continuous_id.div_const s)
  have hr : r ∈ J := mem_ball_self hε
  have hOrd : OrdConnected J := by
    rw [show J = ball r ε from rfl, Real.ball_eq_Ioo]
    exact ordConnected_Ioo
  refine ⟨U,J,isOpen_ball.inter (isOpen_ball.preimage hk),isOpen_ball,hOrd,
    ⟨⟨mem_ball_self hε,?_⟩,hr⟩,?_,fun _ hu => hu.2⟩
  · change R-s*(R-r)/s ∈ J
    rwa [tiltedPrimitive_anchor hs R r]
  · intro p hp
    apply hBall
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp hp.1.1,mem_ball.mp hp.2⟩

/-- The primitive vanishes on the entire tilted graph. -/
theorem seedMasterTiltedPrimitive_graph {s : ℝ} (hs : 0 < s) (R r : ℝ)
    (F : QuotientPoint → ℝ) :
    seedMasterTiltedPrimitive s R F (s*(R-r),r) = 0 := by
  change (∫ t in (R-s*(R-r)/s)..r, F (s*(R-r),t)) = 0
  rw [tiltedPrimitive_anchor hs R r,intervalIntegral.integral_same]

/-- Local smoothness and the radial derivative at every point of an open
neighborhood of the tilted graph point. -/
theorem seedMasterTiltedPrimitive_local {s R r : ℝ} (hs : 0 < s)
    {O : Set QuotientPoint} (hO : IsOpen O) (hp : (s*(R-r),r) ∈ O)
    {F : QuotientPoint → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
    ∃ V : Set QuotientPoint, IsOpen V ∧ (s*(R-r),r) ∈ V ∧ V ⊆ O ∧
      ContDiffOn ℝ ∞ (seedMasterTiltedPrimitive s R F) V ∧
      ∀ p ∈ V, radialSliceDeriv (seedMasterTiltedPrimitive s R F) p = F p := by
  obtain ⟨U,J,hU,hJ,hOrd,h₀,hSub,hAnchor⟩ := tiltedPrimitive_rectangle hs (hO.mem_nhds hp)
  let V := U ×ˢ J
  have hV : IsOpen V := hU.prod hJ
  have hFV : ContDiffOn ℝ ∞ F V := hF.mono hSub
  refine ⟨V,hV,h₀,hSub,?_,?_⟩
  · apply contDiffOn_infty.mpr
    intro n
    have hArgs : MapsTo (fun q : QuotientPoint × ℝ => (q.1.1,q.2)) (V ×ˢ J) V :=
      fun _ hq => ⟨hq.1.1,hq.2⟩
    exact QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral hV hJ hOrd
      ((hFV.of_le (by simp)).comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) hArgs)
      (contDiffOn_const.sub (contDiffOn_fst.div_const s)) contDiffOn_snd
      (fun _ h => hAnchor h.1) (fun _ h => h.2)
  · intro p hp
    have hCont : ContinuousOn (fun t => F (p.1,t)) J :=
      hFV.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hp.1,ht⟩)
    exact (intervalIntegral.integral_hasDerivAt_right
      (hCont.mono (hOrd.uIcc_subset (hAnchor hp.1) hp.2)).intervalIntegrable
      (hCont.stronglyMeasurableAtFilter hJ p.2 hp.2)
      (hCont.continuousAt (hJ.mem_nhds hp.2))).deriv

/-- A zero germ of the integrand at a graph point gives a zero germ of the primitive. -/
theorem seedMasterTiltedPrimitive_zeroGerm {s R r : ℝ} (hs : 0 < s)
    {F : QuotientPoint → ℝ} (hF : F =ᶠ[𝓝 (s*(R-r),r)] 0) :
    seedMasterTiltedPrimitive s R F =ᶠ[𝓝 (s*(R-r),r)] 0 := by
  obtain ⟨U,J,hU,hJ,hOrd,h₀,hSub,hAnchor⟩ :=
    tiltedPrimitive_rectangle hs (O := {p | F p = 0}) hF
  filter_upwards [(hU.prod hJ).mem_nhds h₀] with p hp
  change (∫ t in (R-p.1/s)..p.2, F (p.1,t)) = 0
  calc
    _ = ∫ t in (R-p.1/s)..p.2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hSub ⟨hp.1,hOrd.uIcc_subset (hAnchor hp.1) hp.2 ht⟩
    _ = 0 := intervalIntegral.integral_zero

/-- The upper triangular radial solution with zero data at the tilted graph. -/
def seedMasterTiltedTriangular (s R : ℝ) (m : QuotientPoint → ℝ)
    (Q : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  let t₁ := seedMasterTiltedPrimitive s R (fun q => Q q 1)
  ![seedMasterTiltedPrimitive s R (fun q => m q*t₁ q + Q q 0) p,t₁ p]

/-- Both components satisfy their literal triangular radial equation near the
graph point, with smoothness on a common open neighborhood. -/
theorem seedMasterTiltedTriangular_local {s R r : ℝ} (hs : 0 < s)
    {O : Set QuotientPoint} (hO : IsOpen O) (hp : (s*(R-r),r) ∈ O)
    {m : QuotientPoint → ℝ} {Q : QuotientPoint → Duo}
    (hm : ContDiffOn ℝ ∞ m O) (hQ : ContDiffOn ℝ ∞ Q O) :
    ∃ V : Set QuotientPoint, IsOpen V ∧ (s*(R-r),r) ∈ V ∧ V ⊆ O ∧
      ContDiffOn ℝ ∞ (seedMasterTiltedTriangular s R m Q) V ∧
      ∀ p ∈ V, radialSliceDeriv (seedMasterTiltedTriangular s R m Q) p =
        !![0,m p;0,0] *ᵥ seedMasterTiltedTriangular s R m Q p + Q p := by
  let t₁ := seedMasterTiltedPrimitive s R (fun q => Q q 1)
  let F₀ (p : QuotientPoint) := m p*t₁ p + Q p 0
  let t₀ := seedMasterTiltedPrimitive s R F₀
  let t := seedMasterTiltedTriangular s R m Q
  obtain ⟨U,hU,hU₀,hUO,ht₁,ht₁'⟩ :=
    seedMasterTiltedPrimitive_local hs hO hp (contDiffOn_pi.mp hQ 1)
  have hF₀ : ContDiffOn ℝ ∞ F₀ U := ((hm.mono hUO).mul ht₁).add ((contDiffOn_pi.mp hQ 0).mono hUO)
  obtain ⟨V,hV,hV₀,hVU,ht₀,ht₀'⟩ := seedMasterTiltedPrimitive_local hs hU hU₀ hF₀
  have ht : ContDiffOn ℝ ∞ t V := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact ht₀
    · exact ht₁.mono hVU
  refine ⟨V,hV,hV₀,hVU.trans hUO,ht,?_⟩
  intro p hp
  have htD : DifferentiableAt ℝ t p := (ht.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hLine : HasDerivAt (fun z => t (p.1,z)) (radialSliceDeriv t p) p.2 := by
    rw [radialSliceDeriv_eq htD]
    exact htD.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hCoord (i : Fin 2) :
      radialSliceDeriv t p i = radialSliceDeriv (fun q => t q i) p :=
    (hasDerivAt_pi.mp hLine i).deriv.symm
  change radialSliceDeriv t p = !![0,m p;0,0] *ᵥ t p + Q p
  ext i
  rw [hCoord]
  fin_cases i
  · have h : radialSliceDeriv t₀ p = F₀ p := ht₀' p hp
    change radialSliceDeriv t₀ p = (!![0,m p;0,0] *ᵥ t p + Q p) 0
    simpa [t,seedMasterTiltedTriangular,t₁,F₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using h
  · have h : radialSliceDeriv t₁ p = Q p 1 := ht₁' p (hVU hp)
    change radialSliceDeriv t₁ p = (!![0,m p;0,0] *ᵥ t p + Q p) 1
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h

/-- The triangular solution has zero value at each point of the tilted graph. -/
theorem seedMasterTiltedTriangular_graph {s : ℝ} (hs : 0 < s) (R r : ℝ)
    (m : QuotientPoint → ℝ) (Q : QuotientPoint → Duo) :
    seedMasterTiltedTriangular s R m Q (s*(R-r),r) = 0 := by
  ext i
  fin_cases i
  · exact seedMasterTiltedPrimitive_graph hs R r
      (fun q => m q*seedMasterTiltedPrimitive s R (fun p => Q p 1) q + Q q 0)
  · exact seedMasterTiltedPrimitive_graph hs R r (fun q => Q q 1)

/-- The triangular construction preserves a zero forcing germ at a graph point. -/
theorem seedMasterTiltedTriangular_zeroGerm {s R r : ℝ} (hs : 0 < s)
    {m : QuotientPoint → ℝ} {Q : QuotientPoint → Duo}
    (hQ : Q =ᶠ[𝓝 (s*(R-r),r)] 0) :
    seedMasterTiltedTriangular s R m Q =ᶠ[𝓝 (s*(R-r),r)] 0 := by
  let t₁ := seedMasterTiltedPrimitive s R (fun q => Q q 1)
  have hQ₁ : (fun q => Q q 1) =ᶠ[𝓝 (s*(R-r),r)] 0 := hQ.mono fun _ h => congrFun h 1
  have ht₁ : t₁ =ᶠ[𝓝 (s*(R-r),r)] 0 := seedMasterTiltedPrimitive_zeroGerm hs hQ₁
  have hF₀ : (fun p => m p*t₁ p + Q p 0) =ᶠ[𝓝 (s*(R-r),r)] 0 := by
    filter_upwards [ht₁,hQ] with p h₁ h
    change m p*t₁ p + Q p 0 = 0
    rw [show t₁ p = 0 from h₁,h]
    simp
  have ht₀ := seedMasterTiltedPrimitive_zeroGerm hs hF₀
  filter_upwards [ht₀,ht₁] with p h₀ h₁
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

end QG.Scalar.Laboratory
