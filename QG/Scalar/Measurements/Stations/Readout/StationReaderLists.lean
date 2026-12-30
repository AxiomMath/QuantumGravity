import QG.Scalar.Measurements.Stations.Writing.StationWriterAlignment
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalSynthesis
import QG.Scalar.Measurements.Stations.Readout.StationReaderError

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

/-- On a good record, compare the full installed writer and reader arrays
against their bounds and the two ideal reader arrays. -/
theorem stationReaderLists {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    {b γ G R M : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hG : 0 ≤ G) (hR : 0 ≤ R) (hM : G+1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ {χ : Test} {H : Harmonics} {P : Prior e χ b H}
      {w : Field x} {k : Scale N} {A : Slots P k} {L C : ℝ} {T : PilotPlan w P N L C}
      {C₅ : Encoder} {E : Code k C₅} (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C),
    0 < L → (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) < e.small) →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    let f := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) →
    StationVaryArray S P N R h → StationVaryArray S P N R f →
    (∀ θ, (W θ).approximationError ≤ pilotDecay N 6) → D.approximationError ≤ pilotDecay N 6 →
    ∀ r ∈ T.records, ∀ β : P.box, ‖(T.estimate r).val-β.val‖ ≤ pilotDecay N (31/8) →
    let u := stationRowWriterAxes (W β)
    let v := stationRowWriterAxes (W (T.estimate r))
    let a := fun j : AxisIndex A.layout.Ports => h β j.1 j.2
    let a' := fun j : AxisIndex A.layout.Ports => h (T.estimate r) j.1 j.2
    let g := stationRowReaderAxes D β r
    let g' := stationRowReaderAxes D (T.estimate r) r
    let δ := pilotDecay N (11/4)
    let ν := pilotDecay N (3/2)
    Shift (fun j => u (j,false)) (fun j => u (j,true)) ∧
    Shift (fun j => v (j,false)) (fun j => v (j,true)) ∧
    Shift (fun j => a (j,false)) (fun j => a (j,true)) ∧
    Shift (fun j => a' (j,false)) (fun j => a' (j,true)) ∧
    (∀ j, Amplitude (g j)) ∧ (∀ j, Amplitude (g' j)) ∧
    (stationSynthesisBound u M ∧ stationSynthesisBound v M ∧ stationSynthesisBound (u-v) (M*ν)) ∧
    (stationSynthesisBound a M ∧ stationSynthesisBound g M ∧ stationSynthesisBound a' M ∧
      stationSynthesisBound g' M ∧ stationSynthesisBound (a-a') (M*ν)) ∧
    stationSynthesisBound (g-a) δ ∧ stationSynthesisBound (g'-a') δ := by
  classical
  obtain ⟨Kᵣ, hKᵣ, hReader⟩ := stationReaderAlignment hF
  obtain ⟨K𝓌, hK𝓌, hWriter⟩ := stationWriterAlignment hF hS
  let K := max Kᵣ K𝓌
  let Γ := 10*γ^2
  have hK : 1 ≤ K := hKᵣ.trans (le_max_left _ _)
  have hΓ : 0 < Γ := by dsimp only [Γ]; positivity
  have hM₁ : 1 ≤ M := by linarith only [hM, hG]
  filter_upwards [eventually_gt_atTop (0:ℕ),
    stationReaderError (K := K) (R := R) (H := 0) (Γ := Γ) hb hK hR le_rfl hΓ hM₁]
    with N hN hArithmetic
  intro χ H P w k A L C T C₅ E D W hL hRows hCols hSmall h f
    hh hVaryH hVaryF hErrW hErrR r hr β hGood u v a a' g g' δ ν
  let fitted := T.estimate r
  let dist := ‖fitted.val-β.val‖
  let err := Γ*(N:ℝ)^3*(K*pilotDecay N 6)
  let writerLoss (θ : P.box) := (Fintype.card (AxisIndex k.Ports):ℝ)*(K𝓌*(W θ).approximationError)
  let readerLoss := (Fintype.card (AxisIndex A.layout.Ports):ℝ)*(Kᵣ*D.approximationError)
  have hCount {m : ℕ} (hm : (m:ℝ) ≤ γ*N) :
      10*(m:ℝ)*((k.cols:ℝ)*k.s) ≤ Γ*(N:ℝ)^3 := calc
    _ ≤ 10*(γ*N)*(γ*(N:ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hCols (by positivity) (by positivity)
    _ = _ := by dsimp only [Γ]; ring
  have hWriterCount : (Fintype.card (AxisIndex k.Ports):ℝ) ≤ Γ*(N:ℝ)^3 := by
    simp only [AxisIndex, Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 10*(k.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ _ := hCount ((Nat.cast_le.mpr A.layout.larger.le).trans hRows)
  have hReaderCount : (Fintype.card (AxisIndex A.layout.Ports):ℝ) ≤ Γ*(N:ℝ)^3 := by
    simp only [AxisIndex, StationRows.Layout.Ports, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 10*(A.layout.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ _ := hCount hRows
  have hLoss {q K' z : ℝ} (hq : 0 ≤ q) (hCap : q ≤ Γ*(N:ℝ)^3) (hK' : 1 ≤ K')
      (hKcap : K' ≤ K) (hz : z ≤ pilotDecay N 6) : q*(K'*z) ≤ err := calc
    _ ≤ q*(K'*pilotDecay N 6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hK')) hq
    _ ≤ q*(K*pilotDecay N 6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKcap (pilotDecay_pos hN 6).le) hq
    _ ≤ err := mul_le_mul_of_nonneg_right hCap (mul_nonneg (zero_le_one.trans hK) (pilotDecay_pos hN 6).le)
  have hWLoss (θ : P.box) : writerLoss θ ≤ err :=
    hLoss (Nat.cast_nonneg _) hWriterCount hK𝓌 (le_max_right _ _) (hErrW θ)
  have hRLoss : readerLoss ≤ err :=
    hLoss (Nat.cast_nonneg _) hReaderCount hKᵣ (le_max_left _ _) hErrR
  have hDist₀ : 0 ≤ dist := norm_nonneg _
  have hReverse : ‖β.val-fitted.val‖ = dist := norm_sub_rev _ _
  obtain ⟨hSingle, hDouble, _, _⟩ := hArithmetic hDist₀ hGood
  have hDistCost : 0 ≤ R*N*dist := mul_nonneg (mul_nonneg hR (Nat.cast_nonneg _)) hDist₀
  have hErrδ : err ≤ δ := (le_add_of_nonneg_right hDistCost).trans hSingle
  have hErr₀ : 0 ≤ err := by
    dsimp only [err]
    positivity [zero_le_one.trans hK, pilotDecay_pos hN 6]
  have hδ₁ : δ ≤ 1 := by
    change pilotDecay N (11/4) ≤ 1
    simpa [pilotDecay] using (pilotDecay_antitone hN (α := 0) (β := 11/4) (by norm_num))
  have hSize {q : ℝ} (hq : q ≤ δ) : G+q ≤ M :=
    (add_le_add le_rfl (hq.trans hδ₁)).trans hM
  have hIdealW (θ : P.box) : stationBoundedAxesOn N b G (f θ) :=
    stationArray_boundedAxes A θ (hh θ)
  obtain ⟨hu, huSize, huv⟩ := hWriter W hL hSmall hIdealW hVaryF β fitted
  obtain ⟨hv, hvSize, _⟩ := hWriter W hL hSmall hIdealW hVaryF fitted β
  obtain ⟨ha, hg, haSize, hgDiff, hgSize⟩ := hReader D hL hh hVaryH r hr β
  obtain ⟨ha', hg', ha'Size, hg'Diff, hg'Size⟩ := hReader D hL hh hVaryH r hr fitted
  have hGap : readerLoss + R*N*dist ≤ δ := (add_le_add hRLoss le_rfl).trans hSingle
  have hFittedGap : readerLoss + R*N*‖fitted.val-fitted.val‖ ≤ δ := by
    rw [sub_self, norm_zero, mul_zero, add_zero]
    exact hRLoss.trans hErrδ
  have hUV : writerLoss β + R*N*‖β.val-fitted.val‖ + writerLoss fitted ≤ M*ν := by
    rw [hReverse]
    exact (add_le_add (add_le_add (hWLoss β) le_rfl) (hWLoss fitted)).trans hDouble
  have hIdealGap : stationSynthesisBound (a-a') (R*N*dist) := by
    have hBetween := stationIdealAlignment hS hSmall hh hVaryH β fitted
    rw [hReverse] at hBetween
    exact hBetween
  have hIdealCost : R*N*dist ≤ M*ν := by linarith only [hDouble, hErr₀]
  have hGMax : G ≤ M := by linarith only [hM]
  exact ⟨hu, hv, ha, ha', hg, hg',
    ⟨huSize.enlarge (hSize ((hWLoss β).trans hErrδ)),
      hvSize.enlarge (hSize ((hWLoss fitted).trans hErrδ)), huv.enlarge hUV⟩,
    ⟨haSize.enlarge hGMax, hgSize.enlarge (hSize hGap), ha'Size.enlarge hGMax,
      hg'Size.enlarge (hSize hFittedGap), hIdealGap.enlarge hIdealCost⟩,
    hgDiff.enlarge hGap, hg'Diff.enlarge hFittedGap⟩

end QG.Scalar.Measurements.Stations
