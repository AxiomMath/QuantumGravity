import QG.Scalar.Measurements.Stations.Ward.StationWardCutEnergy
import QG.Scalar.Measurements.Stations.Ward.StationWardSpacetime
import QG.Scalar.Measurements.Stations.Ward.StationWardSupported
import QG.Scalar.Measurements.Stations.Ward.StationWardSmaller
import QG.Scalar.Measurements.Stations.Ward.StationWardStripLists

/-! From a pair of spacetime prices to the equatorial tests on a smaller cone. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- The new price is chosen before the mark, angular list, test and Ward
representative, with no dependence on the distance of the support from the rim. -/
theorem StationWardStrip.transfer {s l t r d b N M A : ℝ}
    (U : StationWardStrip s l t r d b) (hN : 1 ≤ N) (hNM : N ≤ M) (hA : 0 < A) :
    ∃ P₀ ≥ (1:ℝ),
    ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p} {Z : SeedBox e hχ t τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {H₀ : Amp → FaceAffineL2 (Z.D θ).B}
      (R : StationRankBox D B), θ ∈ closedBall p B.r →
    ∀ (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      C.Bounds M → StationWaveControl b 0 N 0 (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) →
      ∀ {K : ℝ}, 1 ≤ K → C.CanonicalBound K → C.StripTests s l r d A →
      ∀ (R₀ : StationRankBox D Z), θ ∈ closedBall p Z.r →
      ∀ (C₀ : StationRankCone D Z θ (fun q => R₀.u (θ,q)) (fun q => R₀.v (θ,q)) H₀),
        C₀.WardTests P₀ := by
  obtain ⟨_,htr,hrd,hdb,_⟩ := U.geometry
  have htb := htr.le.trans (hrd.le.trans hdb)
  obtain ⟨J,hJ,cut⟩ := stationWardCutEnergy hN hNM
  obtain ⟨E,hE,L,hL,lists⟩ := U.lists hN hNM
  have hJ₀ := zero_lt_one.trans_le hJ
  let P₀ := max 1 (max (Real.sqrt (J*E*A)) (Real.sqrt (L*J*5*A)))
  have small : Real.sqrt (J*E*A) ≤ P₀ := (le_max_left _ _).trans (le_max_right _ _)
  have large : Real.sqrt (L*J*5*A) ≤ P₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P₀,le_max_left _ _,?_⟩
  intro c x e χ hχ a τ p θ D B Z H H₀ R hθ C bound control K hK canon prices R₀ hθ₀ C₀
    S P ho f hf z hz
  obtain ⟨⟨_,Y,hY,ordinary⟩,⟨_,X,hX,raised⟩⟩ := prices S P ho f hf
  have ht := C₀.P.radius_pos
  constructor
  · obtain ⟨read,q,u,hqu,big,little⟩ := R.wardSmaller hθ C hK canon R₀ hθ₀ C₀ htb
      S P ho _ (stationAnnularEnergy c hf) X hX
    obtain ⟨_,T,hT,pair,low,high⟩ := R.wardSupported hθ C ht htb ho hz
    have form : (X.wardCut S P t).form z = X.form T S P := by
      rw [little,← pair q u hqu,← big,R.cut_form hθ C X T S P ho]
    have cost := cut R hθ C bound control T S P ho b ⟨C.P.radius_pos,le_rfl⟩
    have hpos : 0 ≤ T.wardInitial S P b :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans cost.2) hJ₀
    have upper : T.wardInitial S P b ≤ J * (5 * ‖z‖^2) :=
      cost.1.trans (mul_le_mul_of_nonneg_left hT hJ₀.le)
    have hnorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
    refine ⟨_,read,?_⟩
    rw [form]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right large hnorm) (norm_nonneg z))
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ L * T.wardInitial S P b * X.wardValueNormSq S P s l r :=
        (lists C bound control X S P ho).2 T low high
      _ ≤ L * T.wardInitial S P b * (A * normAmp f ^ 2) :=
        mul_le_mul_of_nonneg_left raised (mul_nonneg hL.le hpos)
      _ ≤ L * (J * (5 * ‖z‖^2)) * (A * normAmp f ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper hL.le) (by positivity)
      _ = _ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
  · intro D₀ hD₀ hdual
    have read := (R.wardSmaller hθ C hK canon R₀ hθ₀ C₀ htb S P ho f hf Y hY).1
    have mem : Y.wardCut S P t ∈ stationCutProduct ht true S P := by
      obtain ⟨_,_,_,_,_,_,_,_,_,T,eq,_⟩ := read
      rw [eq]
      exact R₀.cut_mem hθ₀ C₀ S P ho T
    have hnorm : 0 ≤ normAmp (toEnergy c f) := Real.sqrt_nonneg _
    have size : ‖Y.wardCut S P t‖ ≤ P₀ * normAmp (toEnergy c f) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right small hnorm)
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      calc
        _ ≤ J * Y.wardInitial S P t := (cut R hθ C bound control Y S P ho t ⟨ht,htb⟩).2
        _ ≤ J * (E * Y.wardTimeNormSq S P s l d) :=
          mul_le_mul_of_nonneg_left (lists C bound control Y S P ho).1 hJ₀.le
        _ ≤ J * (E * (A * normAmp (toEnergy c f)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ordinary hE.le) hJ₀.le
        _ = _ := by
          rw [mul_pow,Real.sq_sqrt (by positivity)]
          ring
    refine ⟨_,read,(hdual ⟨_,mem⟩).trans ?_⟩
    rw [mul_comm _ D₀]
    exact mul_le_mul_of_nonneg_left size hD₀

end QG.Scalar.Measurements.Stations
