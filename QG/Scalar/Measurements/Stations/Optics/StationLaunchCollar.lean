import QG.Scalar.Measurements.Stations.Optics.StationLaunchDomain
import QG.Scalar.Measurements.Stations.Optics.StationLaunchDual
import QG.Scalar.Measurements.Stations.Optics.StationLaunchRows

/-! Launches near the prescribed physical tile on the original diamond. -/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.StationPlacement
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

private theorem launchRadial_dist (q Q : QuotientPoint → QuotientPoint)
    (a v : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) :
    dist (radialMap q a n) (radialMap Q v n) = dist (q a) (Q v) := by
  simp only [radialMap,Prod.dist_eq]
  rw [dist_eq_norm ((q a).2 • n),← sub_smul,norm_smul,hn,mul_one,← dist_eq_norm]

/-- The collar is open across the null face. Only its strict interior
part is used for the smooth physical tests. Their angular factors may
be differentiated as long as they keep the original angular support. -/
theorem StationOpticalPair.launchCollar (A : StationOpticalPair B d ε cap O F)
    (hτ : 0 < τ) (hc : cap ≤ stationSphericalCap e hτ)
    {θ : Param} (hθ : θ ∈ closedBall p B.r) {Z : StationCellCore} {I : Band}
    (hMatch : Z.optical B I F) {u v : QuotientPoint → ℝ}
    {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ d (-b) (fun a => F (θ,a)) u v W)
    {N : ℕ} (hN : 0 < N) {J : Cell} (hJ : J.range ⊆ I.range) :
    let X := Z.conformal c.G b θ
    ContinuousOn X J.range →
    ∃ l ∈ Ioo (0:ℝ) b, ∃ Ω : Set QuotientPoint, IsOpen Ω ∧
      (∀ r ∈ Icc (X J.lower) (X J.upper), (b-r,r) ∈ Ω) ∧
      (∀ a ∈ Ω, 0 < a.1 ∧ a.1 < l ∧ 0 < a.2) ∧
      ∀ {Y Y₀ : Function3}, ContDiff ℝ ∞ Y → tsupport Y ⊆ tsupport Y₀ →
      ∀ {f : QuotientPoint → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
      (∀ a ∈ tsupport f, a.1+a.2 < b) →
      ∃ g : Amp, StationLaunchOrigin (B.D θ) J Y₀ N g ∧ Fields.FlightZeroMean g ∧
        ∀ w : Label, 2 * (pairAmp (amplitude c.hbar w) g).im =
          ∫ a, f a * ∑' m, stationOddColumn modes Y m * W w m a := by
  intro X hX
  let D := B.D θ
  let G := fun a => F (θ,a)
  have hθ' := B.covers hθ
  obtain ⟨S⟩ := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ hθ'] at S
  have hb := B.spans.1
  have hbε : 2*b < ε := by linarith only [A.lengths.1,A.lengths.2]
  have hSmall : b < ε := by linarith
  obtain ⟨P,hz,hD⟩ := B.raw θ hθ'
  have hRaw := B.stationOpticalArc hθ'
  dsimp only at hRaw
  rw [← hD] at hRaw
  have hDomain := S.launchDomain hχ hz P hbε hRaw
  dsimp only at hDomain
  rw [hD] at hDomain
  have hIn (s : ℝ) (hs : s ∈ J.range) :
      X s ∈ Ioo 0 b ∧ D.affine (stationOpticalRadius e (B.z θ) G (b-X s,X s)) = s :=
    (hMatch θ hθ).1 s (Ioo_subset_Icc_self (hJ hs))
  have hEnds := (J.ordered.1.trans J.ordered.2).le
  have hLo := (hIn J.lower (left_mem_Icc.mpr hEnds)).1
  obtain ⟨l,hL,hl⟩ := exists_between (sub_lt_self b hLo.1)
  let Ω : Set QuotientPoint := {a | a ∈ stationOpticalSquare ε ∧
    0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧
    ∃ r ∈ hits D J, dist (G a) (D.q (0,r)) < b/N}
  have hSq : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have ho : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    obtain ⟨hq,h₁,h₂,h₃,r,hr,hclose⟩ := ha
    have hg : ContinuousAt G a := (S.smooth.contDiffAt (hSq.mem_nhds hq)).continuousAt
    filter_upwards [hSq.mem_nhds hq, continuous_fst.continuousAt.eventually
      (Ioo_mem_nhds h₁ h₂), continuous_snd.continuousAt.eventually (lt_mem_nhds h₃),
      (hg.dist continuousAt_const).eventually (gt_mem_nhds hclose)] with q hq' ht hx hNear
    exact ⟨hq',ht.1,ht.2,hx,r,hr,hNear⟩
  refine ⟨l,⟨(sub_pos.mpr hLo.2).trans hL,hl⟩,Ω,ho,?_,fun _ h => ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,?_⟩
  · intro r hr
    have hDate := sub_le_sub_left hr.1 b
    obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc hEnds hX hr
    obtain ⟨hx,hA⟩ := hIn s hs
    obtain ⟨hm,he⟩ := hDomain.1 (X s) hx
    have ht := sub_pos.mpr hx.2
    have hLow := neg_lt_zero.mpr A.patch.width
    refine ⟨⟨⟨hLow.trans ht,(hDate.trans_lt hL).trans (hl.trans hSmall)⟩,
      ⟨hLow.trans hx.1,hx.2.trans hSmall⟩⟩,ht,hDate.trans_lt hL,hx.1,
      stationOpticalRadius e (B.z θ) G (b-X s,X s),⟨hm,hA.symm ▸ hs⟩,?_⟩
    rw [show D.q (0,stationOpticalRadius e (B.z θ) G (b-X s,X s)) = G (b-X s,X s) from he,
      dist_self]
    positivity
  intro Y Y₀ hY hY₀ f hf hk hs hStrict
  have hCone : tsupport f ⊆ stationLaunchCone b :=
    fun a ha => ⟨(hs ha).2.1,(hs ha).2.2.2.1,hStrict a ha⟩
  obtain ⟨H,g,hH,hLoc,hg,hDual,hZero,hRead⟩ :=
    stationLaunchDual S D (B.slab θ) hSmall A.lengths.1.le hτ ((A.small.size θ hθ).trans_le hc)
      (A.incoming θ hθ) hWard hY hf hk hCone
  refine ⟨g,⟨hg,(H,0),⟨hH,?_⟩,hDual,?_⟩,hZero,hRead⟩
  · intro q hq
    obtain ⟨a,ha,n,_,hn,rfl⟩ := hLoc hq
    obtain ⟨h₁,h₂,h₃⟩ := hCone ha
    exact hDomain.2 a h₁ h₂ h₃ n hn
  · intro q hq
    obtain ⟨a,ha,n,hn,hu,rfl⟩ := hLoc hq
    obtain ⟨r,hr,hNear⟩ := (hs ha).2.2.2.2
    exact ⟨r,hr,n,hY₀ hn,hu,(launchRadial_dist G D.q a (0,r) hu).le.trans hNear.le⟩

end QG.Scalar.Measurements.Stations
