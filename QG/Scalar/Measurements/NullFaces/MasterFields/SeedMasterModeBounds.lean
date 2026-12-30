import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAffineModes
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentAxis
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphModes
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphSum

/-! Compare the physical spacelike graph energy to the marked affine cut
for a finite family, with constants independent of the angular modes. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterGraph_map_mem from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {z : Label} {χ : Test} {θ : Param}

private def seedMasterGraphRate (K s : ℝ) : ℝ :=
  (3*K+2) / min (1/(2*K)) s

def seedMasterGraphLower (K s R : ℝ) : ℝ :=
  Real.exp (-(seedMasterGraphRate K s * s * R)) / (2*K+3*s)

def seedMasterGraphUpper (K s R B : ℝ) : ℝ :=
  (Real.exp (seedMasterGraphRate K s * s * R) / min (1/(2*K)) s) * (K^2+4*B^2)

theorem seedMasterGraphLower_pos {K s R : ℝ} (hK : 1 ≤ K) (hs : 0 < s) :
    0 < seedMasterGraphLower K s R := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  unfold seedMasterGraphLower
  positivity

theorem seedMasterGraphUpper_pos {K s R B : ℝ} (hK : 1 ≤ K) (hs : 0 < s) :
    0 < seedMasterGraphUpper K s R B := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hl : 0 < min (1/(2*K)) s := lt_min (by positivity) hs
  unfold seedMasterGraphUpper
  positivity

/-- For the physical fields on the whole areal triangle, each spacelike
graph density is integrable up to the axis. The summed norm has the stated
lower and upper bounds in the exact canonical affine energy. -/
theorem seedMaster_modeBounds (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (d : QuotientPoint → ℝ) (hd : ContDiffOn ℝ ∞ d (P.U ×ˢ P.S))
    (hV : ∀ p ∈ P.U ×ˢ P.S, P.fields.V p = p.2*d p)
    {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hChart : U ×ˢ I ⊆ P.U ×ˢ P.S)
    {K s : ℝ} (hK : 1 ≤ K) (hs : 0 < s) (hsK : s*K ≤ 1/2)
    (hTriangle : seedMasterGraphTriangle s P.rim ⊆ U ×ˢ I)
    (hBounds : ∀ p ∈ seedMasterGraphTriangle s P.rim, 0 < p.2 →
      (K⁻¹ ≤ d p ∧ d p ≤ K) ∧ (K⁻¹ ≤ P.fields.k p ∧ P.fields.k p ≤ K) ∧
      |angularSliceDeriv d p| ≤ K ∧ |angularSliceDeriv P.fields.k p| ≤ K)
    {ι : Type*} [Fintype ι] (j : ι → ModeIndex) (Y : ι → QuotientPoint → ℝ)
    {positive : Bool} {F : Profile} (hF : energyDomain positive (P.realize hχ hz).B F)
    (hRead : ∀ i r, r ∈ Ioc 0 (P.realize hχ hz).rim →
      F (j i) ((P.realize hχ hz).affine r) = Y i (0,r))
    (hY : ∀ i p, p ∈ U ×ˢ I → 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (hVertex : ∀ i, ∃ Y₀ : QuotientPoint → ℝ,
      (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
      ∀ p ∈ U ×ˢ I, 0 < p.2 → Y i p = p.2*Y₀ p)
    (hResidual : ∀ p ∈ seedMasterGraphTriangle s P.rim, 0 < p.2 →
      ∑ i, (seedMasterResidual d P.fields.k (seedMasterAngular positive (j i)) (Y i) p)^2 ≤
      K * ∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) :
    let D := P.realize hχ hz
    let a (i : ι) := seedMasterAngular positive (j i)
    let cut := ∑ i, seedMasterModeEnergy positive D.B F (j i)
    let graph := ∑ i, seedMasterGraphMode s P.rim (a i) (Y i)
    (∀ i, IntervalIntegrable (seedMasterGraphDensity s P.rim (a i) (Y i)) volume 0 P.rim) ∧
      (∀ i, 0 ≤ seedMasterGraphMode s P.rim (a i) (Y i)) ∧
      seedMasterGraphLower K s P.rim * cut ≤ graph ∧
      graph ≤ seedMasterGraphUpper K s P.rim D.B * cut := by
  classical
  intro D a cut graph
  let A := seedMasterGraphTriangle s P.rim
  have hOpen := P.open_u.prod P.open_s
  have hDOn (p : QuotientPoint) (hp : p ∈ U ×ˢ I) : ContDiffAt ℝ 1 d p :=
    (hd.of_le (by simp)).contDiffAt (hOpen.mem_nhds (hChart hp))
  have hkOn (p : QuotientPoint) (hp : p ∈ U ×ˢ I) : ContDiffAt ℝ 1 P.fields.k p :=
    (P.fields.smooth.1.of_le (by simp)).contDiffAt
      (hOpen.mem_nhds (hChart hp))
  choose Y₀ hY₀ hEq using hVertex
  have hAxisY (i : ι) (p : QuotientPoint) (hp : p ∈ U ×ˢ I) (hr : p.2 = 0) :
      ContDiffAt ℝ 1 (Y₀ i) p := by
    rcases p with ⟨u,r⟩
    change r = 0 at hr
    subst r
    exact hY₀ i u hp.1
  obtain ⟨E₀,F₀,hE₀,hF₀,hVertexFlux,hMatch⟩ :=
    seedMasterCurrent_axis_modes (U ×ˢ I) A (hU.prod hI) hTriangle
      (fun p hp => hp.1.1) d P.fields.k a Y Y₀ hDOn hkOn
      (fun i p hp hr => (hY i p hp hr).of_le (by decide)) hAxisY hEq
  have hAxis : ∀ u ∈ Icc 0 (s*P.rim), F₀ (u,0) = 0 := by
    intro u hu
    have hPoint : (u,0) ∈ A := ⟨⟨le_rfl,P.rim_pos.le⟩,by simpa only [sub_zero] using hu⟩
    exact (hVertexFlux (u,0) hPoint rfl).2
  have ha (i : ι) : 0 ≤ a i := seedMasterAngular_nonneg positive (j i)
  have hReg (p : QuotientPoint) (hp : p ∈ A) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 d p ∧ ContDiffAt ℝ 1 P.fields.k p ∧ ∀ i, ContDiffAt ℝ 2 (Y i) p :=
    ⟨hDOn p (hTriangle hp),hkOn p (hTriangle hp),fun i => hY i p (hTriangle hp) hr⟩
  obtain ⟨hGraphInt,hGraphLo,hGraphHi⟩ :=
    seedMaster_graphEnergyModes d P.fields.k a K s P.rim Y E₀ F₀ hs P.rim_pos hK hsK
      ha hBounds hReg hResidual hE₀ hF₀ hAxis hMatch
  have hkCut (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.k (0,r) ≤ K := by
    have hr' : r ∈ Ioc 0 P.rim := hr
    have hp : (0,r) ∈ A := ⟨⟨hr'.1.le,hr'.2⟩,le_rfl,mul_nonneg hs.le (sub_nonneg.mpr hr'.2)⟩
    exact (hBounds (0,r) hp hr'.1).2.1.2
  obtain ⟨hCutLo,hCutHi⟩ :=
    seedMaster_affineModes P hχ hz d hd.continuousOn hV hkCut j Y hF hRead
  have hYGraph (i : ι) (r : ℝ) (hr : r ∈ Ioc 0 P.rim) :
      ContDiffAt ℝ 2 (Y i) (s*(P.rim-r),r) := by
    have hp : (s*(P.rim-r),r) ∈ A := by
      simpa only [one_mul] using
        seedMasterGraph_map_mem hs.le ⟨zero_le_one,le_rfl⟩ (Ioc_subset_Icc_self hr)
    exact hY i _ (hTriangle hp) hr.1
  obtain ⟨hInt,hPos,hSum⟩ :=
    seedMaster_graphModes_integral s P.rim a Y hs P.rim_pos ha hYGraph hGraphInt
  let N := ∫ r in (0 : ℝ)..P.rim, ∑ i, seedMasterEnergy d P.fields.k (a i) (Y i) (0,r)
  let C := seedMasterGraphRate K s
  let l := min (1/(2*K)) s
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hl : 0 < l := lt_min (by positivity) hs
  have hu : 0 < 2*K+3*s := by positivity
  change cut ≤ N at hCutLo
  change N ≤ (K^2+4*D.B^2)*cut at hCutHi
  change Real.exp (-(C*s*P.rim)) * N ≤
    (2*K+3*s) * (∫ r in (0 : ℝ)..P.rim, ∑ i, seedMasterGraphDensity s P.rim (a i) (Y i) r)
    at hGraphLo
  change l * (∫ r in (0 : ℝ)..P.rim, ∑ i, seedMasterGraphDensity s P.rim (a i) (Y i) r) ≤
    Real.exp (C*s*P.rim) * N at hGraphHi
  rw [hSum] at hGraphLo hGraphHi
  refine ⟨hInt,hPos,?_,?_⟩
  · unfold seedMasterGraphLower
    rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_comm graph]
    exact (mul_le_mul_of_nonneg_left hCutLo (Real.exp_pos _).le).trans hGraphLo
  · have hGraph : graph ≤ (Real.exp (C*s*P.rim)/l)*N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm graph]
      exact hGraphHi
    exact hGraph.trans <| by
      change (Real.exp (C*s*P.rim)/l)*N ≤
        ((Real.exp (C*s*P.rim)/l)*(K^2+4*D.B^2))*cut
      rw [mul_assoc (Real.exp (C*s*P.rim)/l)]
      exact mul_le_mul_of_nonneg_left hCutHi (div_nonneg (Real.exp_pos _).le hl.le)

end QG.Scalar.Measurements.Stations
