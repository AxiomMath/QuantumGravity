import QG.Scalar.Measurements.Stations.Rays.StationCapClock
import QG.Scalar.Measurements.Stations.Rays.StationCapRadius
import QG.Scalar.Measurements.Stations.Rays.StationCapScalarEstimate
import QG.Scalar.Measurements.Stations.Rays.StationCapPolarEstimate
import QG.Scalar.Measurements.Stations.Rays.StationCapSolve
import QG.Scalar.Fields.Flight.Optics.FlightLowOrders

/-! The two energy comparisons on the common signed cone, uniform in the modal list. -/

noncomputable section

open Metric Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}


variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G : Profile}

/-- Initial energy of the scalar modes and the full polar pairs in the given list. -/
def StationCapField.cutEnergy (T : StationCapField C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  (∑ j ∈ S, ∫ x in (0:ℝ)..b,
      stationWaveDensity (stationCapMass u (order true j)) (T.scalar j) (0,x)) +
    ∑ m ∈ P, ∑ i, ∫ x in (0:ℝ)..b,
      stationWaveDensity (stationCapMass u m.1.val) (fun q => T.polar m q i) (0,x)

/-- Energy of the corresponding traces. The modal comparison allows arbitrary rim values. -/
def stationCapEnergy (d : ℝ) (G : Profile)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  (∑ j ∈ S, stationCapMode d (order true j) (G j)) +
    ∑ m ∈ P, ∑ i, stationCapMode d m.1.val (G (seedMasterHighPair m.1.property m.2 i))

private theorem capEnergy_sum {ι : Type} (s : Finset ι) (f g : ι → ℝ) {M K : ℝ}
    (hM : M ≤ K) (h : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i ∧ f i ≤ M*g i ∧ g i ≤ M*f i) :
    let F := ∑ i ∈ s, f i
    let G := ∑ i ∈ s, g i
    0 ≤ F ∧ 0 ≤ G ∧ F ≤ K*G ∧ G ≤ K*F := by
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).1,
    Finset.sum_nonneg fun i hi => (h i hi).2.1,?_,?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      (h i hi).2.2.1.trans (mul_le_mul_of_nonneg_right hM (h i hi).2.1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      (h i hi).2.2.2.trans (mul_le_mul_of_nonneg_right hM (h i hi).1)

theorem StationRankCone.Bounds.mono {M N : ℝ} (hBound : C.Bounds M) (hM : M ≤ N) :
    C.Bounds N := by
  refine ⟨fun q ht hd hx j hj => (hBound.low q ht hd hx j hj).trans hM,?_⟩
  intro q ht hd hx l hl
  obtain ⟨h₁,h₂⟩ := hBound.high q ht hd hx l hl
  exact ⟨h₁.trans (div_le_div_of_nonneg_right hM (by linarith only [hl])),h₂.trans hM⟩

/-- One angular and time bound, uniform over all marks, also controls the
two changes of radius along the cap. -/
private theorem capEnergy_rates (R : StationRankBox D B) (hb : 0 < b) :
    ∃ N ≥ (1:ℝ), b ≤ N ∧ ∀ θ ∈ closedBall p B.r,
      StationWaveControl b 0 N 0 (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) ∧
      ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
        (∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
          C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ 2) →
        ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, N⁻¹ ≤ deriv C.X s ∧ deriv C.X s ≤ N := by
  obtain ⟨M,hM,hControl⟩ := R.control hb 0
  obtain ⟨L,hL,hRadius⟩ := R.capRadius hb
  let A := max L 2
  have hLA : L ≤ A := le_max_left _ _
  have hA := hL.trans hLA
  let N := max (max M b) (A^2)
  have hMN : M ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hAN : A^2 ≤ N := le_max_right _ _
  refine ⟨N,hM.trans hMN,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro θ hθ
  refine ⟨hControl N hMN θ hθ 0 le_rfl,?_⟩
  intro H C hk s hs
  obtain ⟨hl,hu⟩ := C.capRate hA (fun x hx => by
    obtain ⟨h₁,h₂,h₃⟩ := hRadius θ hθ x hx
    exact ⟨h₁,(inv_anti₀ (zero_lt_one.trans_le hL) hLA).trans h₂,h₃.trans hLA⟩)
      (fun x hx => (hk x hx).trans (le_max_right _ _)) s hs
  have hAA : A ≤ A^2 := by nlinarith only [hA]
  exact ⟨(inv_anti₀ (zero_lt_one.trans_le (hA.trans hAA)) hAN).trans hl,
    hu.trans (hAA.trans hAN)⟩

/-- The same comparison holds for each solution in the prescribed ball, before imposing
the zero-rim condition or choosing any angular cutoff. -/
theorem StationRankBox.capEnergy (R : StationRankBox D B) (hb : 0 < b) {M : ℝ}
    (hBounds : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      C.Bounds M ∧ ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ 2) :
    ∃ K ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
      {G : Profile} (T : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      let I := T.cutEnergy S P
      let J := stationCapEnergy (C.P.realize hχ C.hz).B G S P
      0 ≤ I ∧ 0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I := by
  obtain ⟨N,hN,hbN,rates⟩ := capEnergy_rates R hb
  obtain ⟨L,hL,hLow⟩ := stationCapScalarEstimate hN (le_max_left N M) hb hbN
  obtain ⟨A,_,hHigh⟩ := stationCapPolarEstimate hN (le_max_left N M) hb hbN
  refine ⟨max L A,hL.trans (le_max_left _ _),?_⟩
  intro θ hθ H C G T S P ho I J
  obtain ⟨hBound,hk⟩ := hBounds θ hθ C
  have hC := hBound.mono (le_max_right N M)
  obtain ⟨control,rate⟩ := rates θ hθ
  have hRate := rate C hk
  let W := stationCapMass (fun q => R.u (θ,q))
  have low := capEnergy_sum S
    (fun j => ∫ x in (0:ℝ)..b, stationWaveDensity (W (order true j)) (T.scalar j) (0,x))
    (fun j => stationCapMode (C.P.realize hχ C.hz).B (order true j) (G j))
    (le_max_left L A) (fun j hj =>
      (hLow C hC control hRate j (ho j hj) (T.scalar j) (G j)
        (T.ordinary j (ho j hj)).1 (T.ordinary j (ho j hj)).2).2)
  have high := capEnergy_sum P
    (fun m => ∑ i, ∫ x in (0:ℝ)..b,
      stationWaveDensity (W m.1.val) (fun q => T.polar m q i) (0,x))
    (fun m => ∑ i, stationCapMode (C.P.realize hχ C.hz).B m.1.val
      (G (seedMasterHighPair m.1.property m.2 i)))
    (le_max_right L A) (fun m _ =>
      (hHigh C hC control hRate m (T.polar m) _ (T.coupled m).1 (T.coupled m).2).2)
  refine ⟨add_nonneg low.1 high.1,add_nonneg low.2.1 high.2.1,?_,?_⟩
  · unfold J stationCapEnergy
    rw [mul_add]
    exact add_le_add low.2.2.1 high.2.2.1
  · unfold I StationCapField.cutEnergy
    rw [mul_add]
    exact add_le_add low.2.2.2 high.2.2.2

end QG.Scalar.Measurements.Stations
