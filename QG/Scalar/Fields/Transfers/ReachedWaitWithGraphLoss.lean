import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitIdentification

/-! The exact low interval lets extra comoving moments pay a loss on the signed wait. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private boundedAdd from QG.Spectral.Continuous
open private incident_wait_high_projection
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitIdentification

/-- If the trial wait loses `d` joint powers, only the incoming high
tail pays that loss. Another `k` input powers give an arbitrary
inverse-power gain at the scaled lower shell edge. -/
theorem rareReturn_incident_wait_difference_graph_loss {H : Hilbert} (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    {X : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds (S.fock h).energy A a ζ) (hX : X.operator = D.operator)
    (m d k : ℕ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hWait : ∀ v z, Graph ((S.jointEnergy (L*h) 1).power ((m+d : ℕ) : ℝ)) v z →
      (S.jointEnergy (L*h) 1).graphBound m ((movingOrderedFreeGroup X).U t v) (B*‖z‖))
    {v z : H.E} (hv : Graph ((S.jointEnergy (L*h) 1).power ((m+d+k : ℕ) : ℝ)) v z) :
    let J := S.jointEnergy (L*h) 1
    let V := (movingOrderedFreeGroup (S.fock h).energy).U t
    let U := (movingOrderedFreeGroup X).U t
    J.graphBound m (U v-V v) ((B+1)*(((1+L*(a/2))^k)⁻¹*‖z‖)) ∧
      J.graphBound m (U v) ((1+(B+1)*((1+L*(a/2))^k)⁻¹)*‖z‖) := by
  intro J V U
  let E := (S.fock h).energy
  let P := E.P (Iio (a/2))
  let Q := E.P (Ici (a/2))
  have hJP := S.joint_nonnegative (mul_pos hL hh) (zero_le_one : (0 : ℝ) ≤ 1)
  have hPV : P v+Q v = v := by
    have he : ind (Iio (a/2)) + ind (Ici (a/2)) = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e < a/2
      · have he' : ¬ a/2 ≤ e := not_le.mpr he
        simp [ind,he,he']
      · simp [ind,he,le_of_not_gt he]
    rw [show P = E.bounded (ind (Iio (a/2))) from (boundedInd _ measurableSet_Iio).symm,
      show Q = E.bounded (ind (Ici (a/2))) from (boundedInd _ measurableSet_Ici).symm,
      ← boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ici),
      he,boundedOne]
  have hFree : U (P v) = V (P v) := movingOrderedWait_free_below D hX t v
  have hDiff : U v-V v = U (Q v)-V (Q v) := by
    conv_lhs => rw [← hPV, map_add, map_add, hFree, add_sub_add_left_eq_sub]
  have hV (s y : H.E) (hyGraph : Graph (J.power m) s y) : Graph (J.power m) (V s) (V y) := by
    let A := shellEnergy (L*h) 1
    apply (A.spectral_graph S (powerMeas m) _ _).mpr
    intro n
    filter_upwards [(A.spectral_graph S (powerMeas m) _ _).mp hyGraph n,
      Sectors.energy_bounded_wave S (h := h) (waveBB t) n s,
      Sectors.energy_bounded_wave S (h := h) (waveBB t) n y] with j hy hs hw
    change S.wave n (V s) j = _ at hs
    change S.wave n (V y) j = _ at hw
    rw [hw,hs,hy,smul_comm]
  obtain ⟨y,hy,hyN⟩ := incident_wait_high_projection S hh hL
    (show 0 ≤ a/2 by positivity [D.scale_pos]) (m+d) k hv
  obtain ⟨y₀,hy₀,hy₀N⟩ := powerMono hJP
    (show (m : ℝ) ≤ ((m+d : ℕ) : ℝ) by norm_cast; omega) hy
  obtain ⟨w,hw,hwN⟩ := hWait _ _ hy
  have hPrice : ‖w-V y₀‖ ≤ (B+1)*(((1+L*(a/2))^k)⁻¹*‖z‖) := by
    calc
      _ ≤ ‖w‖+‖V y₀‖ := norm_sub_le _ _
      _ ≤ (B+1)*‖y‖ := by rw [V.norm_map,add_mul,one_mul]; exact add_le_add hwN hy₀N
      _ ≤ _ := mul_le_mul_of_nonneg_left hyN (by positivity)
  have hWG : Graph (J.power m) (U v-V v) (w-V y₀) := by
    rw [hDiff]
    exact graphSub hw (hV _ _ hy₀)
  refine ⟨⟨_,hWG,hPrice⟩,?_⟩
  obtain ⟨z₀,hz₀,hz₀N⟩ := powerMono hJP
    (show (m : ℝ) ≤ ((m+d+k : ℕ) : ℝ) by norm_cast; omega) hv
  refine ⟨(w-V y₀)+V z₀, ?_, ?_⟩
  · have h := graphMem.mpr ((J.power m).graph.add_mem (graphMem.mp hWG)
      (graphMem.mp (hV _ _ hz₀)))
    simpa only [sub_add_cancel] using h
  · calc
      _ ≤ ‖w-V y₀‖+‖V z₀‖ := norm_add_le _ _
      _ ≤ (B+1)*(((1+L*(a/2))^k)⁻¹*‖z‖)+‖z‖ := by
        rw [V.norm_map]
        exact add_le_add hPrice hz₀N
      _ = _ := by ring

end QG.Scalar.Fields
