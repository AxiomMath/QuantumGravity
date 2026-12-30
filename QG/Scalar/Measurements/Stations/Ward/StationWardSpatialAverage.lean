import QG.Scalar.Measurements.Stations.Ward.StationWardSpatial
import QG.Scalar.Measurements.Stations.Ward.StationWardIndexPair

/-! A single choice of accuracy and energy order for the signed average. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- The ordinary index estimate handles all small scales and all
large indices. The spatial bound can lose a fixed power l. -/
theorem stationWardSpatialAverage (N l J : ℕ) {A M S L : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hs : 2 ≤ S) (hl : 1 ≤ L) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {T : ℝ} {ψ : QuotientPoint → ℝ}
      {W : FrameOp} {Q R : ℝ} {m j : ℕ}, m ≤ J → j ≤ J → ‖W‖ ≤ R →
    C.WardIndex ψ T (N+1) m A →
    C.WardSpatial T ψ W Q S M l j J (2*((J+1)*(l+N))) (Real.sqrt c.hbar * (1+R)+L) →
    C.WardAverage T ψ W Q K N J L := by
  have hL := zero_le_one.trans hl
  obtain ⟨K,hK,scale⟩ := stationWardScale N l J (show 0 ≤ 2*A*L by positivity) hm hs
  refine ⟨K,hK,?_⟩
  intro c x e χ hχ a τ b p θ D B H u v C T ψ W Q R m j horder hj hW index spatial
    i k s hs₀ n q off a hDir z hz hn supp y ε hε
  have hq : 1 ≤ q := by
    dsimp only [q]
    linarith only [Nat.cast_nonneg (α := ℝ) i.degree,abs_nonneg (k:ℝ)]
  have hq₀ := zero_lt_one.trans_le hq
  by_cases h : S ≤ s ∧ q ≤ (1+s^2)^(J+1)
  · obtain ⟨η,hη,price⟩ := spatial i k s h.1 h.2 off a hDir z hz hn supp (ε/q^l)
      (div_pos hε (pow_pos hq₀ _))
    refine ⟨min 1 η,lt_min zero_lt_one hη,?_⟩
    intro w u hw hu ew eu cw cu Z Y hZ hY
    have hy : ‖y‖ = 1 := (ampLp_norm hz.1).trans hn
    have hy' : ‖Complex.I • y‖ = 1 := by rw [norm_smul,Complex.norm_I,hy,one_mul]
    have hS : 1 ≤ 1+s^2 := le_add_of_nonneg_right (sq_nonneg s)
    have lw := stationWardLabelPrice c hj hS hW hy (ew.trans (min_le_left ..)) cw
    have lu := stationWardLabelPrice c hj hS hW hy' (eu.trans (min_le_left ..)) cu
    filter_upwards [price w u hw hu (ew.trans (min_le_right ..)) (eu.trans (min_le_right ..))
      lw lu Z Y hZ hY] with r hr
    intro inside
    exact scale hs₀ hq (norm_nonneg _) hε.le (index.pair ha horder hw hu cw cu hZ hY i k
      inside.1) (fun _ _ => hr inside)
  refine ⟨1,zero_lt_one,?_⟩
  intro w u hw hu _ _ cw cu Z Y hZ hY
  exact .of_forall fun r hr => scale hs₀ hq (norm_nonneg _) hε.le
    (index.pair ha horder hw hu cw cu hZ hY i k hr.1) (fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim)

end QG.Scalar.Measurements.Stations
