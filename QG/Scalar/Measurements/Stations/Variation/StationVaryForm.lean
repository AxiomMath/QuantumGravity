import QG.Scalar.Measurements.Stations.Variation.StationVaryBase
import QG.Scalar.Measurements.Stations.Variation.StationVaryRead
import QG.Scalar.Measurements.Stations.Variation.StationVaryDual

/-! Common-ball data, with radial Lebesgue measure and the flat angular form. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The configuration and its time derivative belong to the radial
form domain after extension by zero. Keep their interior representatives
and both endpoint values for integration by parts. -/
def StationVarySlice (b : ℝ) (J : ModeIndex → ℝ × ℝ → ℝ) : Prop :=
  ∀ m, ∀ j ≤ 1, let Y := stationWaveTime (J m) j
    (∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 Y (0,x)) ∧ Y (0,0) = 0 ∧ Y (0,b) = 0

/-- Squared norm of the two slots, at angular denominator power q. -/
def StationVaryForm (b : ℝ) (J : ModeIndex → ℝ × ℝ → ℝ) (j q : ℕ) (L : ℝ) : Prop :=
  (∀ m, IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 m)
    (stationWaveTime (J m) j) (0,x)) (Ioc 0 b) ∧ 0 ≤ stationWaveCut b 0 0 m (J m) j) ∧
  let f := fun m : ModeIndex => stationWaveCut b 0 0 m (J m) j / (1+(m.degree:ℝ))^q
  Summable f ∧ (∑' m, f m) ≤ L

/-- Ordinary symplectic pairing at the initial slice in the odd sector. -/
def stationVaryPair (b : ℝ) (W : Label → ModeIndex → ℝ × ℝ → ℝ)
    (J : ModeIndex → ℝ × ℝ → ℝ) (w : Label) (m : ModeIndex) : ℝ :=
  if m.type = .odd then
    ∫ r in (0:ℝ)..b, W w m (0,r) * stationWaveTime (J m) 1 (0,r) -
      stationWaveTime (W w m) 1 (0,r) * J m (0,r)
  else 0

/-- A single real synthesis at all programs, retaining each ordinary
amplitude and the two Cauchy slots of the same physical master solution. -/
structure StationVarySynthesis (c : Constants) (b : ℝ) {D : Set Param}
    (W : D → Label → ModeIndex → ℝ × ℝ → ℝ)
    (N : ℕ) (L Q : ℝ) (a : D → Amp) (J : D → ModeIndex → ℝ × ℝ → ℝ) : Prop where
  slice : ∀ θ, StationVarySlice b (J θ)
  valid : ∀ θ, Amplitude (a θ)
  read : ∀ θ w, HasSum (stationVaryPair b (W θ) (J θ) w)
    (2*(pairAmp (amplitude c.hbar w) (a θ)).im)
  reference : ∀ θ, ∀ j ≤ 1, ∀ q ≤ 2*j,
    StationVaryForm b (J θ) j q (L*(N:ℝ)^(2*j+1-q)*Q)
  difference : ∀ θ φ, ∀ q ≤ 2,
    StationVaryForm b (J θ-J φ) 0 q (L*(N:ℝ)^(3-q)*‖θ.val-φ.val‖^2*Q)

theorem StationVarySynthesis.dual {c : Constants} {b L Q : ℝ} {D : Set Param}
    {W : D → Label → ModeIndex → ℝ × ℝ → ℝ}
    {N : ℕ} {a : D → Amp} {J : D → ModeIndex → ℝ × ℝ → ℝ}
    (h : StationVarySynthesis c b W N L Q a J) (θ φ : D) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ w, ∀ S : Finset ModeIndex, |∑ m ∈ S,
      (stationVaryPair b (W θ) (J θ) w m - stationVaryPair b (W φ) (J φ) w m)| ≤
        K * normAmp (amplitude c.hbar w)) : 2 * normAmp (a θ-a φ) ≤ K :=
  stationVary_dual c (h.valid θ) (h.valid φ) hK _ _ (h.read θ) (h.read φ) he

theorem stationVary_slice {b t : ℝ} (ht : t < 0) (hb : 0 < b)
    {u v : ℝ × ℝ → ℝ} {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    (hJ : ∀ m, StationWaveField b t 9 (stationWavePotential id u v m) (J m) (fun i => F i m))
    (hF : ∀ m, ∀ j ≤ 1, F j m b = 0) : StationVarySlice b J := by
  intro m j hj Y
  obtain ⟨hReg,hAxis⟩ := (hJ m).axis 0 ⟨ht.le,hb.le⟩ j (by omega)
  refine ⟨?_,hAxis,?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · exact hReg
    · have h := (hJ m).regular (0,x) ht.le (by simpa using hx.2) hx'
      exact stationWaveTime_regular j 1 (h.of_le (by exact_mod_cast (show 1+j ≤ 9+2 by omega)))
  · have h := (hJ m).trace b ⟨hb,by linarith⟩ j (by omega)
    rw [sub_self] at h
    exact h.trans (hF m j hj)

theorem stationVary_form {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
    {N : ℕ} {H B : ℝ} {A : Fin (9+1) → ℕ → ℝ} {Y : Profile} {F : ℕ → Profile}
    {mass : ModeIndex → ℝ} (h : StationTraceJets I X Z p 9 N H A mass Y F)
    (hB : 1 ≤ B) (hX : B⁻¹ ≤ X I.A)
    {a b : ℝ} {u v : ℝ × ℝ → ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hBox : StationWaveControl b a B 9 u v)
    (U : ModeIndex → ℝ × ℝ → ℝ)
    (hU : ∀ m, StationWaveField b a 9 (stationWavePotential id u v m) (U m) (fun i => F i m))
    {j : ℕ} (hj : j ≤ 1) (q : ℕ) {C L : ℝ}
    (hSum : let f := fun m : ModeIndex => stationWaveCut b 0 u m (U m) j / (1+(m.degree:ℝ))^q
      Summable f ∧ (∑' m, f m) ≤ C) (hL : B*C ≤ L) :
    StationVaryForm b U j q L := by
  have hBase := stationVary_base h hB hX ha hb hBox U hU (j := j) (by omega)
  refine ⟨fun m => ⟨(hBase m).1,(hBase m).2.1⟩,?_⟩
  let g (m : ModeIndex) := stationWaveCut b 0 u m (U m) j / (1+(m.degree:ℝ))^q
  let f (m : ModeIndex) := stationWaveCut b 0 0 m (U m) j / (1+(m.degree:ℝ))^q
  have hg : Summable (fun m => B * g m) := hSum.1.mul_left _
  have he (m) : f m ≤ B * g m := by
    rw [show B*g m = B*stationWaveCut b 0 u m (U m) j / (1+(m.degree:ℝ))^q from
      (mul_div_assoc _ _ _).symm]
    exact div_le_div_of_nonneg_right (hBase m).2.2 (by positivity)
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun m => div_nonneg (hBase m).2.1 (by positivity)) he hg
  refine ⟨hf,(hf.tsum_le_tsum he hg).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hSum.2 (zero_le_one.trans hB)).trans hL

end QG.Scalar.Measurements.Stations
