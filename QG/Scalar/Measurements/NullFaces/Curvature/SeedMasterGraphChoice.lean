import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphBounds
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential

/-! One spacelike graph for the physical high, low and odd equations. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The speed, slope and common bounds used in the energy identity.
The graph is fixed from the background before choosing any solution. -/
structure SeedMasterGraph (P : SeedDiamondRawInputs e z τ b) (U I : Set ℝ) where
  d : QuotientPoint → ℝ
  M : ℝ
  s : ℝ
  smooth : ContDiffOn ℝ ∞ d (P.U ×ˢ P.S)
  speed : ∀ p ∈ P.U ×ˢ P.S, P.fields.V p = p.2*d p
  open_u : IsOpen U
  open_i : IsOpen I
  sub : U ×ˢ I ⊆ P.U ×ˢ P.S
  bound : 1 ≤ M
  slope : 0 < s
  small : s*(32*M^2) ≤ 1/2
  inside : seedMasterGraphTriangle s P.rim ⊆ U ×ˢ I
  base : ∀ p ∈ seedMasterGraphTriangle s P.rim,
    ((32*M^2)⁻¹ ≤ d p ∧ d p ≤ 32*M^2) ∧
    ((32*M^2)⁻¹ ≤ P.fields.k p ∧ P.fields.k p ≤ 32*M^2) ∧
    |angularSliceDeriv d p| ≤ 32*M^2 ∧ |angularSliceDeriv P.fields.k p| ≤ 32*M^2
  odd : ∀ p ∈ seedMasterGraphTriangle s P.rim, 0 < p.2 →
    |3 * (P.fields.k p - monopoleD P p) / p.2^2| ≤ M
  even : ∀ a ≥ (6:ℝ), ∀ p ∈ seedMasterGraphTriangle s P.rim, 0 < p.2 →
    ∀ i j, |seedMasterPolarConnection P a p i j| ≤ M ∧
      |(seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2)) i j| ≤ M

variable {U I : Set ℝ} {P : SeedDiamondRawInputs e z τ b}

theorem SeedMasterGraph.one_le (G : SeedMasterGraph P U I) : 1 ≤ 32*G.M^2 := by
  nlinarith [G.bound]

theorem SeedMasterGraph.germ (G : SeedMasterGraph P U I) {p : QuotientPoint}
    (hp : p ∈ seedMasterGraphTriangle G.s P.rim) (hr : 0 < p.2) :
    G.d =ᶠ[𝓝 p] monopoleD P := by
  filter_upwards [(P.open_u.prod P.open_s).mem_nhds (G.sub (G.inside hp)),
    (continuous_snd.tendsto p) (Ioi_mem_nhds hr)] with q hq hqr
  change G.d q = P.fields.V q/q.2
  rw [G.speed q hq,mul_div_cancel_left₀ _ (ne_of_gt hqr)]

/-- The scalar remainders are those of the two low modes on the curved
chart, or identically zero on the incoming vacuum strip. -/
theorem SeedDiamondRawInputs.seedMaster_graphChoice
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hU : IsOpen U) (hI : IsOpen I) (hu : 0 ∈ U) (hi : Icc 0 P.rim ⊆ I)
    (hSub : U ×ˢ I ⊆ P.U ×ˢ P.S)
    (R₀ R₁ : QuotientPoint → ℝ) (h₀ : ContinuousOn R₀ (U ×ˢ I))
    (h₁ : ContinuousOn R₁ (U ×ˢ I)) :
    ∃ G : SeedMasterGraph P U I,
      ∀ p ∈ seedMasterGraphTriangle G.s P.rim, |R₀ p| ≤ G.M ∧ |R₁ p| ≤ G.M := by
  obtain ⟨d,hd,hV,_,hPos⟩ := P.seedMaster_scaledSpeed hχ hz
  obtain ⟨Ω,_,hΩ,A,Z,hA,hZ,hEq⟩ := P.seedMaster_highPotentials hχ hz
  obtain ⟨R₂,h₂,hOdd⟩ := P.seedMaster_speedRemainder hχ hz
  have hPart : Icc 0 (1/6 : ℝ) ×ˢ (U ×ˢ (I ∩ Ici 0)) ⊆ Ω := by
    intro v hv
    have h := hSub (show v.2 ∈ U ×ˢ I from ⟨hv.2.1,hv.2.2.1⟩)
    exact hΩ ⟨hv.1,h.1,h.2,hv.2.2.2⟩
  have hPositive (p : QuotientPoint) (hp : p ∈ U ×ˢ (I ∩ Ici 0)) :
      0 < d p ∧ 0 < P.fields.k p := by
    have h := hSub (show p ∈ U ×ˢ I from ⟨hp.1,hp.2.1⟩)
    exact ⟨(hPos p h hp.2.2).1,P.fields.k_pos p h⟩
  obtain ⟨M,hM,s,hs,hsM,hT,hB⟩ := seedMaster_graphBounds hU hI hu P.rim_pos hi d P.fields.k
    R₀ R₁ R₂ A Z (hd.mono hSub) (P.fields.smooth.1.mono hSub) hPositive h₀ h₁
    (h₂.continuousOn.mono hSub) (hA.continuousOn.mono hPart) (hZ.continuousOn.mono hPart)
  have hPatch (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle s P.rim) (hr : 0 < p.2) :
      p ∈ (P.realize hχ hz).patch := ⟨(hSub (hT hp)).1,(hSub (hT hp)).2,hr⟩
  refine ⟨⟨d,M,s,hd,hV,hU,hI,hSub,hM,hs,hsM,hT,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨hD,hk,hd',hk',_⟩ := hB p hp
    have hK : M ≤ 32*M^2 := by nlinarith
    have hInv := (inv_le_inv₀ (by linarith : 0 < 32*M^2) (by linarith : 0 < M)).mpr hK
    exact ⟨⟨hInv.trans hD.1,hD.2.trans hK⟩,⟨hInv.trans hk.1,hk.2.trans hK⟩,
      hd'.trans hK,hk'.trans hK⟩
  · intro p hp hr
    rw [hOdd p (hPatch p hp hr)]
    exact (hB p hp).2.2.2.2.2.2.1
  · intro a ha p hp hr i j
    have ha₀ : 0 < a := by linarith
    have hq : a⁻¹ ∈ Icc 0 (1/6 : ℝ) := by
      refine ⟨inv_nonneg.mpr ha₀.le,?_⟩
      simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha
    obtain ⟨hC,hP⟩ := hEq a ha p (hPatch p hp hr)
    obtain ⟨hA,hZ⟩ := (hB p hp).2.2.2.2.2.2.2 a⁻¹ hq i j
    rw [hC,hP,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hq.1]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (hq.2.trans (by norm_num))).trans hA,hZ⟩
  · intro p hp
    obtain ⟨_,_,_,_,h₀,h₁,_⟩ := hB p hp
    exact ⟨h₀,h₁⟩

end QG.Scalar.Laboratory
