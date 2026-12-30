import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryRank

/-! The physical rank uses only positive strengths. The smooth Newton
extension supplies the derivatives in the interior of the physical half-plane. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open ScalarModel ScalarModel.Null QG.Canonical
open NativePilotAdmission (PilotRadialADM)
open private rimNewtonPotentials_contDiff_core from QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryRank

/-- The signed Newton continuation is used only as a local derivative
model at positive strengths, where it agrees with the physical pair
on an ordinary neighbourhood. -/
theorem rimSlopes_rank_of_positiveStrengthExpansion
    {A B : ℝ → ℝ} {R S : Param → ℝ} {X : Param → Param} {c : ℝ}
    (hA : ContDiffAt ℝ 1 A c) (hB : ContDiffAt ℝ 1 B c)
    (hR : ContDiffAt ℝ 1 R (0,c)) (hS : ContDiffAt ℝ 1 S (0,c))
    (hX : ∀ᶠ q in 𝓝[{q : Param | 0 < q.1}] ((0,c) : Param),
      X q = (1 + q.1*A q.2 - 7*q.1^2*B q.2 + q.1^3*R q,
        q.1*A q.2 - 14*q.1^2*B q.2 + q.1^3*(R q + S q)))
    (hDet : A c * deriv B c - 2 * B c * deriv A c ≠ 0) :
    ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      let F := rimSlopesFromMass ∘ X
      DifferentiableAt ℝ F p ∧ (fderiv ℝ F p).ker = ⊥ := by
  let X₀ (q : Param) : Param :=
    (1 + q.1*A q.2 - 7*q.1^2*B q.2 + q.1^3*R q,
      q.1*A q.2 - 14*q.1^2*B q.2 + q.1^3*(R q + S q))
  have hRank := rimSlopes_rank_of_strengthExpansion (X := X₀) hA hB hR hS
    (Eventually.of_forall fun _ => rfl) hDet
  have hAgree : ∀ᶠ q in 𝓝 ((0,c) : Param), 0 < q.1 → X q = X₀ q :=
    eventually_nhdsWithin_iff.mp hX
  filter_upwards [hRank.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hAgree).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with p hRankP hAgreeP hp
  have hPositive : ∀ᶠ q in 𝓝 p, 0 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hp)
  have hEq : rimSlopesFromMass ∘ X =ᶠ[𝓝 p] rimSlopesFromMass ∘ X₀ := by
    filter_upwards [hAgreeP,hPositive] with q hq hqPos
    exact congrArg rimSlopesFromMass (hq hqPos)
  obtain ⟨hd,hker⟩ := hRankP hp
  have h := hd.hasFDerivAt.congr_of_eventuallyEq hEq
  exact ⟨h.differentiableAt, by rw [h.fderiv]; exact hker⟩

/-- The actual stationary face readings have full rank at the positive
interior points determined by the Newton coefficients. -/
theorem pilotRadialADM_faceSlopes_rank_of_positiveNewton {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : shape ≤ s) (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (z : ℝ → Param → Label) (D : ∀ b p, QG.Canonical.Null.Diamond e b (z b p))
    (F : ∀ b p, PilotRadialADM (D b p))
    (hExpansion : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ R S : Param → ℝ,
      ContDiffAt ℝ 1 R (0,shape) ∧ ContDiffAt ℝ 1 S (0,shape) ∧
      ∀ᶠ q in 𝓝[{q : Param | 0 < q.1}] ((0,shape) : Param),
        let ψ := (F b q).ψ (0,b)
        let n := (F b q).lapse (0,b)
        let a := radialNewton χ q.2 b
        let d := secondRadialNewton χ q.2 b
        (ψ, (1 - n)*ψ/8) = (1 + q.1*a - 7*q.1^2*d + q.1^3*R q,
          q.1*a - 14*q.1^2*d + q.1^3*(R q + S q))) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
      let f := fun q => ScalarModel.Stations.faceSlopes (D b q).g b
      DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ := by
  obtain ⟨r,hr,hCore⟩ := completionProfile_core hχ
  have hbI : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioo 0 r := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
      with b hp hlt
    exact ⟨hp,hlt⟩
  filter_upwards [hbI, rimStrengthShapeCoefficient_eventually_ne_zero hχ hShape hSmall,
    hExpansion] with b hb hDet ⟨R,S,hR,hS,hX⟩
  let X (q : Param) : Param :=
    let ψ := (F b q).ψ (0,b)
    (ψ, (1 - (F b q).lapse (0,b))*ψ/8)
  obtain ⟨hA,hB⟩ := rimNewtonPotentials_contDiff_core hχ hb.1
    (fun y hy => hCore y ⟨(neg_lt_zero.mpr hr).trans_le hy.1, hy.2.trans_lt hb.2⟩)
  have hRank := rimSlopes_rank_of_positiveStrengthExpansion (X := X)
    ((hA.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
    ((hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt) hR hS hX hDet
  have hF : (fun q => ScalarModel.Stations.faceSlopes (D b q).g b) = rimSlopesFromMass ∘ X :=
    funext fun q => pilotRadialADM_faceSlopes (F b q) hb.1
  simpa only [hF] using hRank

/-- Extract the positive closed parameter box required by the canonical
prior from any finite collection of local properties, combined as one
predicate on the positive-strength neighbourhood. -/
theorem exists_positive_closedBall_of_eventually {shape : ℝ} (hShape : 0 < shape)
    {P : Param → Prop}
    (hP : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), P p) :
    ∃ center : Param, ∃ radius : ℝ,
      0 < radius ∧ radius < center.1 ∧ radius < center.2 ∧
        ∀ p ∈ Metric.closedBall center radius, P p := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP)
  let d := min (δ/4) (shape/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdδ : d ≤ δ/4 := min_le_left _ _
  have hdShape : d ≤ shape/2 := min_le_right _ _
  let center : Param := (d,shape)
  have hCenter : dist center (0,shape) = d := by
    simp [center, Prod.dist_eq, abs_of_pos hd, max_eq_left hd.le]
  refine ⟨center,d/2,half_pos hd,half_lt_self hd,?_,?_⟩
  · change d/2 < shape
    linarith
  intro p hp
  have hDist := Metric.mem_closedBall.mp hp
  have hNearP : dist p (0,shape) < δ := by
    calc
      _ ≤ dist p center + dist center (0,shape) := dist_triangle _ _ _
      _ ≤ d/2 + d := add_le_add hDist hCenter.le
      _ < δ := by linarith
  apply hNear hNearP
  change 0 < p.1
  have hFirst : |p.1-d| ≤ d/2 := by
    exact (le_max_left _ _).trans (by simpa [center, Prod.dist_eq, Real.dist_eq] using hDist)
  have := (abs_le.mp hFirst).1
  linarith

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
