import QG.Scalar.Measurements.Survey.Apparatus.PilotRimTimeSensitivity
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

/-! One positive parameter box for the stationary and chronological
rim rank tests of the original registered singleton. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical NativePilotAdmission PilotGrazingSelectedRimJet
open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingChronologicalRank (rowDet rim_speed_jet_margin)
open private completionProfile_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

/-- For every sufficiently small marked radius, the original stationary
and incoming rank estimates hold on a positive parameter neighbourhood.
One open joint speed domain contains its rim section. -/
theorem rimSpherical_registered_eventually_commonRank {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
        (A : ∀ p, PilotRadialADM (D p)),
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed κ χ p (z p)) →
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
          ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S) →
        let S := fun (θ q : Param) => (A θ).lightSpeed q + (A θ).shift q
        ∃ O : Set (Param × Param), IsOpen O ∧
          ContDiffOn ℝ 2 (fun q => S q.1 q.2) O ∧
            ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
              let f := fun θ => ScalarModel.Stations.faceSlopes (D θ).g b
              let q := (p,(0,b))
              q ∈ O ∧ Seed κ χ p (z p) ∧ DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ ∧
              DifferentiableAt ℝ (fixedSensitivity S) q ∧
              80 * p.1 * (completionMoment χ 3 * b / 6) ≤
                rowDet (fixedSensitivity S q)
                  (fixedSensitivityTime S q - S p (0,b) • fixedSensitivityRadius S q) := by
  obtain ⟨R₀,hR₀⟩ := (completionProfile_compact hχ).bddAbove
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hSupp (t : ℝ) (ht : R < t) : completionProfile χ t = 0 := by
    by_contra ht'
    exact (not_le_of_gt ((le_max_left _ _).trans_lt ht))
      (hR₀ (subset_tsupport (f := completionProfile χ) ht'))
  obtain ⟨δ,hδ,hCore,hNewton⟩ := completionNewtonMargin_on_shapes hχ hSmall
  have hUpper : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < min R δ :=
    (eventually_lt_nhds (lt_min hR hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hUpper,
    rimDiamond_seed_eventually_fullRank (e := e) hχ hRange.le hSmall] with b hb hUp hRank
  have hbR : b ∈ Ioo (0 : ℝ) R := ⟨hb,(lt_min_iff.mp hUp).1⟩
  have hbδ : b ∈ Ioo (0 : ℝ) δ := ⟨hb,(lt_min_iff.mp hUp).2⟩
  intro z D A hSeed hSphere
  obtain ⟨O,hO,hSmooth,hMem⟩ := rimSpherical_seed_cone_jointGerm G hFlow hLift A hSeed hSphere
  obtain ⟨hg,M,hM,hNewtonAt⟩ := hNewton hbδ
  obtain ⟨E,hE,hRows⟩ := rimSpherical_registered_rimSensitivity hχ hbR hbδ hSupp hCore
    G hFlow hLift hSize A hSeed hSphere hO hSmooth hMem
  let g := completionMoment χ 3 * b / 6
  let C := E + (1 + E) * E + 10 * E * M
  let K := 4 * (16 * M) * C + 2 * C^2
  let a := min (1 : ℝ) (80 * g / (K+1))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have hNear : ∀ᶠ p in 𝓝 ((0,shape) : Param), p.1 < a ∧ p.2 ∈ Ioo 0 s := by
    have h₁ : ∀ᶠ p : Param in 𝓝 ((0,shape) : Param), p.1 < a :=
      (continuous_fst.continuousAt : ContinuousAt (fun p : Param => p.1) (0,shape)).tendsto.eventually
        (Iio_mem_nhds ha)
    have h₂ : ∀ᶠ p : Param in 𝓝 ((0,shape) : Param), p.2 ∈ Ioo 0 s :=
      (continuous_snd.continuousAt : ContinuousAt (fun p : Param => p.2) (0,shape)).tendsto.eventually
        (Ioo_mem_nhds hShape hRange)
    exact h₁.and h₂
  refine ⟨O,hO,hSmooth,?_⟩
  filter_upwards [hMem,hRank z D hSeed,hRows,hNear.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with p hpO hRankP hRowsP hNearP hp
  have hp₀ : 0 < p.1 := hp
  have hp₁ : p.1 ≤ 1 := hNearP.1.le.trans (min_le_left _ _)
  obtain ⟨hSeedP,hdF,hKer⟩ := hRankP
  obtain ⟨hd,hs,e₀,et,er,he₀,het,her,hValue,hDate,hRadius⟩ := hRowsP
  obtain ⟨hSign,hG,hU,hW⟩ := hNewtonAt p.2 ⟨hNearP.2.1.le,hNearP.2.2.le⟩
  refine ⟨hpO,hSeedP,hdF,hKer,hd,?_⟩
  have hErr := selectedRimDet_remainder hp₀.le hp₁ hM hE hU hW hs he₀ het her hValue hDate hRadius
  have hSigned := rim_speed_jet_margin (by norm_num : |(1 : ℝ)| = 1) hSign hErr
  simp only [one_mul] at hSigned
  have hBudget : K * p.1 ≤ 80 * g := by
    have h := hNearP.1.le.trans (min_le_right (1 : ℝ) (80 * g / (K+1)))
    have h' := (le_div_iff₀ (by positivity : 0 < K+1)).mp h
    linarith only [h',hp₀.le]
  have hRemainder : K * p.1^2 ≤ 80 * p.1 * g := by
    calc
      _ = (K * p.1) * p.1 := by ring
      _ ≤ (80 * g) * p.1 := mul_le_mul_of_nonneg_right hBudget hp₀.le
      _ = _ := by ring
  have hLeading := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 160 * p.1)
  change 160 * p.1 * g ≤ _ at hLeading
  change 160 * p.1 * _ - K * p.1^2 ≤ _ at hSigned
  change 80 * p.1 * g ≤ _
  linarith only [hRemainder,hLeading,hSigned]

/-- First choose a small positive isotropic radius, then a single closed
parameter box with the stationary rank and signed chronological margin.
The radius works for every matching spherical family on the registered
Einstein flow. The signed speed has the joint C² chart from that flow. -/
theorem rimSpherical_registered_commonRankBox {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
        (A : ∀ p, PilotRadialADM (D p)),
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed κ χ p (z p)) →
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
          ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S) →
        ∃ center : Param, ∃ radius : ℝ,
          0 < radius ∧ radius < center.1 ∧ radius < center.2 ∧
            ∀ p ∈ Metric.closedBall center radius,
              let S := fun (θ q : Param) => (A θ).lightSpeed q + (A θ).shift q
              let f := fun θ => ScalarModel.Stations.faceSlopes (D θ).g b
              let q := (p,(0,b))
              Seed κ χ p (z p) ∧ DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ ∧
              DifferentiableAt ℝ (fixedSensitivity S) q ∧
              80 * p.1 * (completionMoment χ 3 * b / 6) ≤
                rowDet (fixedSensitivity S q)
                  (fixedSensitivityTime S q - S p (0,b) • fixedSensitivityRadius S q) := by
  filter_upwards [rimSpherical_registered_eventually_commonRank (e := e) hχ hShape hRange
    hSmall G hFlow hLift hSize] with b hRank
  intro z D A hSeed hSphere
  obtain ⟨O,_,_,hEvent⟩ := hRank z D A hSeed hSphere
  exact exists_positive_closedBall_of_eventually hShape (hEvent.mono fun _ hp => hp.2)

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
