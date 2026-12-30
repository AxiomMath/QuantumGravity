import QG.Scalar.Measurements.Stations.Ward.StationWardRadial
import QG.Scalar.Measurements.Stations.Ward.StationWardRadialPair
import QG.Scalar.Measurements.Stations.Ward.StationWardRadius

/-! Passage from the signed test with a radial weight to the master
columns at every positive radius outside one null set per test. -/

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

/-- Fix the total energy order J before selecting corrections. At the
axis use the two ordinary bounds. Away from it spend the extra decay
order and decrease the tolerance before choosing the labels. -/
theorem stationWardClearPole (c : Constants) {T h : ℝ} (ht : 0 < T)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (l P J d : ℕ) (hJ : 17 ≤ J) {A B₀ L : ℝ} (ha : 0 ≤ A)
    (hB : 0 ≤ B₀) (hl : 1 ≤ L) :
    ∃ M ≥ (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {W : FrameOp} {Q S R : ℝ} {n m : ℕ},
    h < b → 2 ≤ S → m ≤ J → ‖W‖ ≤ R →
    C.WardRadial ψ n m A →
    C.WardCleared T ψ W Q S B₀ l P J (d+(d+2*(J+1))*P) (Real.sqrt c.hbar * (1+R) + L) →
    C.WardSpatial T ψ W Q S M l J J d L := by
  obtain ⟨K,hK,pair⟩ := stationWardRadialPair ht cut
  have hL := zero_le_one.trans hl
  obtain ⟨M,hM,price⟩ := stationWardRadius d J P (show 0 ≤ K*A*L by positivity) hB
  refine ⟨M,hM,?_⟩
  intro x e χ hχ a τ b p θ D B H u v C W Q S R n m hb hS hm hW regular cleared
    i k s hs t q hq off dir unit z hz norm supp y ε hε
  have hs₂ := hS.trans hs
  have hs₀ : 0 < s := zero_lt_two.trans_le hs₂
  have hq₁ : 1 ≤ q := by
    dsimp only [q]
    linarith only [Nat.cast_nonneg (α := ℝ) i.degree,abs_nonneg (k:ℝ)]
  obtain ⟨η,hη,test⟩ := cleared i k s hs hq off dir unit z hz norm supp
    (ε * (s⁻¹)^((d+2*(J+1))*P)) (by positivity)
  refine ⟨min 1 η,lt_min zero_lt_one hη,?_⟩
  intro w f hw hf ew ef cw cf Z Y hZ hY
  have hy : ‖y‖ = 1 := (ampLp_norm hz.1).trans norm
  have hy' : ‖Complex.I • y‖ = 1 := by rw [norm_smul,Complex.norm_I,hy,one_mul]
  have scale : 1 ≤ 1+s^2 := le_add_of_nonneg_right (sq_nonneg s)
  have lw := stationWardLabelPrice c hJ scale hW hy (ew.trans (min_le_left ..)) cw
  have lf := stationWardLabelPrice c hJ scale hW hy' (ef.trans (min_le_left ..)) cf
  filter_upwards [test w f hw hf (ew.trans (min_le_right ..)) (ef.trans (min_le_right ..))
    lw lf] with r bound
  intro inside
  rw [(hZ.window cut hb i inside.1).2 k,(hY.window cut hb i inside.1).2 k]
  refine price hs₂ inside.1 (one_le_pow₀ hq₁) (norm_nonneg _) hε.le ?_ (bound inside)
  have ordinary := pair inside.1 (show 0 ≤ A * (L * (1+s^2)^(J+1)) by positivity)
    (regular.value ha hm hw cw i inside.1) (regular.value ha hm hf cf i inside.1) k
  exact ordinary.trans_eq (by ring)

end QG.Scalar.Measurements.Stations
