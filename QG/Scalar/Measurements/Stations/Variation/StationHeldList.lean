import QG.Scalar.Measurements.Stations.Variation.StationHeldEnergy
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles
import QG.Scalar.Measurements.Stations.Recovery.StationFrameCorrect

/-! Uniform bounds for held station lists and a common correction tolerance. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical.Null QG.Canonical.StationFlags QG.Canonical.StationRows QG.Canonical.StationSources
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 750000

private theorem stationHeldList_axis {ι : Type} [Fintype ι] {N : ℕ} {b G : ℝ}
    {f : ι → Bool → Amp} (hf : stationBoundedAxesOn N b G f) (i : ι) (s : Bool) :
    let v := weightedAmp (f i s) (fun q => Real.sqrt (b*‖q‖))
    N/G ≤ normAmp v^2 ∧ normAmp v^2 ≤ G*N ∧
      normAmp (f i s) ≤ G ∧ Amplitude (weightedAmp (f i s) (fun q => 1+b*‖q‖)) := by
  intro v
  let z (j : ι) (a : Bool) : ℝ := if j = i ∧ a = s then 1 else 0
  have hInner (j : ι) : (∑ a, (z j a)^2) = if j = i then 1 else 0 := by
    by_cases hj : j = i <;> cases s <;> simp [z,hj]
  have hz : (∑ j, ∑ a, (z j a)^2) = 1 := by
    simp only [hInner,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hSum : (∑ j, ∑ a, z j a • f j a) = f i s := by
    cases s <;> simp [z,ite_smul,Finset.sum_ite_eq']
  have h := hf.2 z
  dsimp only at h
  rw [hz,hSum,mul_one,mul_one] at h
  have hw : weightedAmp (f i s) (fun _ => 1) = f i s := by
    funext q
    exact one_smul ℝ _
  refine ⟨h.2.1,h.2.2.1,?_,?_⟩
  · simpa only [pow_zero,hw,Real.sqrt_one,mul_one] using (h.2.2.2 0 (by decide)).2
  · simpa only [pow_one] using (h.2.2.2 1 (by decide)).1

/-- The held frame and both energy bounds use the same constants for
every injectively selected sublist. -/
theorem stationHeldList {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ G > (0:ℝ), ∃ κ > (0:ℝ), ∀ N : ℕ, ∃ M > (0:ℝ),
    ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Set.Icc 0 (τ/2), ∀ L > 0,
    ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : ι → Bool → Amp), stationBoundedAxesOn N b G f →
    ∀ (a : ι' → ι), Function.Injective a →
    let ideal := fun j : AxisIndex ι' => dilate L ((S [(B.z θ,t)]).direct (f (a j.1) j.2))
    Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)) ∧
      (∀ i, normAmp (ideal i) ≤ M) ∧
      ∀ i, let u := weightedAmp (ideal i) (fun q => Real.sqrt (b*L*‖q‖))
        Amplitude u ∧ normAmp u ≤ M ∧ 4*κ*N ≤ normAmp u^2 := by
  obtain ⟨d,hd,K,hK,hHeld⟩ := stationHeldEnergy hF hτ
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨d,hd,fun G hG => ?_⟩
  let κ := 1/(4*G*K^2)
  refine ⟨κ,by dsimp only [κ]; positivity,fun N => ?_⟩
  let M := K*(G+Real.sqrt (G*N))
  refine ⟨M,by dsimp only [M]; positivity,?_⟩
  intro χ hχ b p B hSize θ hθ t ht L hL ι ι' _ _ f hf a ha ideal
  let T := S [(B.z θ,t)]
  have hAmp (i : ι) (s : Bool) : Amplitude (f i s) := by
    cases s
    · exact (hf.1.1 i).1
    · exact (hf.1.1 i).2
  have hAxis (j : AxisIndex ι') :
      let u := weightedAmp (ideal j) (fun q => Real.sqrt (b*L*‖q‖))
      Amplitude (ideal j) ∧ normAmp (ideal j) ≤ M ∧
        Amplitude u ∧ normAmp u ≤ M ∧ 4*κ*N ≤ normAmp u^2 := by
    intro u
    let v := weightedAmp (f (a j.1) j.2) (fun q => Real.sqrt (b*‖q‖))
    obtain ⟨hLower,hUpper,hOrd,hGraph⟩ := stationHeldList_axis hf (a j.1) j.2
    obtain ⟨hi,hNorm,hu,hLo,hHi⟩ :=
      hHeld B hSize θ hθ t ht L hL (f (a j.1) j.2) (hAmp _ _) hGraph
    change N/G ≤ normAmp v^2 at hLower
    change normAmp v^2 ≤ G*N at hUpper
    change normAmp (ideal j) ≤ K*normAmp (f (a j.1) j.2) at hNorm
    change normAmp v ≤ K*normAmp u at hLo
    change normAmp u ≤ K*normAmp v at hHi
    refine ⟨hi,hNorm.trans (mul_le_mul_of_nonneg_left ?_ hK₀.le),hu,
      hHi.trans (mul_le_mul_of_nonneg_left ?_ hK₀.le),?_⟩
    · exact hOrd.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · exact (Real.le_sqrt_of_sq_le hUpper).trans (le_add_of_nonneg_left hG.le)
    · have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hLo 2
      rw [mul_pow] at hs
      have hScale : 4*κ*N = (N/G)/K^2 := by
        dsimp only [κ]
        field_simp
      rw [hScale,div_le_iff₀ (pow_pos hK₀ _),mul_comm]
      exact hLower.trans hs
  have hPair (i j : ι') (s u : Bool) :
      (pairAmp (ideal (i,s)) (ideal (j,u))).im = (pairAmp (f (a i) s) (f (a j) u)).im := by
    change (pairAmp (dilate L (T.direct (f (a i) s))) (dilate L (T.direct (f (a j) u)))).im = _
    rw [dilate_pair hL,T.symplectic _ _ (hAmp _ _) (hAmp _ _)]
  refine ⟨⟨fun i => ⟨(hAxis (i,false)).1,(hAxis (i,true)).1⟩,?_⟩,
    fun i => (hAxis i).2.1,fun i => (hAxis i).2.2⟩
  intro i j
  rw [hPair i j false false,hPair i j true true,hPair i j false true]
  simpa only [ha.eq_iff] using hf.1.2 (a i) (a j)

private theorem stationHeldList_eventual (ι : Type) [Fintype ι] (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ η : ℝ in 𝓝 0, StationFrameCorrectionBounds ι M η ε := by
  let P := 1 + ‖canonicalSkew ι‖
  let n : ℝ := Fintype.card (AxisIndex ι)
  let d (η : ℝ) := n * stationPrefixPerturbedSkew M η
  let ρ (η : ℝ) := P*d η
  have hd : Continuous d := by unfold d stationPrefixPerturbedSkew; fun_prop
  have hρ : Continuous ρ := continuous_const.mul hd
  have hd₀ : d 0 = 0 := by simp [d,stationPrefixPerturbedSkew]
  have hρ₀ : ρ 0 = 0 := by simp [ρ,hd₀]
  have hSmall : ∀ᶠ η : ℝ in 𝓝 0, 8*P^3*d η < 1 :=
    (continuous_const.mul hd).continuousAt.eventually_lt_const (by simp [hd₀])
  have hRadius : ∀ᶠ η : ℝ in 𝓝 0, ρ η < ε :=
    hρ.continuousAt.eventually_lt_const (by simpa only [hρ₀] using hε)
  have hError : Continuous (fun η : ℝ => η + n*(M+η)*ρ η) :=
    continuous_id.add ((continuous_const.mul (continuous_const.add continuous_id)).mul hρ)
  have hFinal : ∀ᶠ η : ℝ in 𝓝 0, η + n*(M+η)*ρ η < ε :=
    hError.continuousAt.eventually_lt_const (by simpa only [hρ₀,mul_zero,add_zero] using hε)
  filter_upwards [hSmall,hRadius,hFinal] with η h1 h2 h3
  exact ⟨h1.le,h2.le,h3.le⟩

/-- A single positive tolerance works for the writer and all reader groups. -/
theorem stationHeldList_tolerance {N : ℕ} {k : Scale N} (A : Layout k)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ η > (0:ℝ), η ≤ ε ∧ StationFrameCorrectionBounds k.Ports M η ε ∧
      ∀ i : QG.Canonical.StationRows.Group k A.rows, StationFrameCorrectionBounds ↥(A.group i) M η ε := by
  have hWriter := stationHeldList_eventual k.Ports M hε
  have hGroups := eventually_all.mpr fun i : QG.Canonical.StationRows.Group k A.rows =>
    stationHeldList_eventual ↥(A.group i) M hε
  have hSize : ∀ᶠ η : ℝ in 𝓝 0, η < min M ε :=
    Iio_mem_nhds (lt_min hM hε)
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have hAll := hPos.and ((hSize.and (hWriter.and hGroups)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨η,hη,hSmall,hW,hG⟩ := hAll.exists
  exact ⟨η,hη,hSmall.le.trans (min_le_right _ _),hW,hG⟩

end QG.Scalar.Measurements.Stations
