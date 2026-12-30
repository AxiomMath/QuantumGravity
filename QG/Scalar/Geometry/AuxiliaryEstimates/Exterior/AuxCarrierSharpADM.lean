import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierNearFlatADM

/-! Linear near-flat margins for the physical carrier cone. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel QG.Canonical
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Canonical.Energy QG.Scalar.Fields

open private reducedMetric_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
open private space3_dot_self from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierNearFlatADM

private theorem carrier_flat_timePair (v : Space3) :
    metricPair flat4 (1,v) (1,v) = ‖v‖ ^ 2 - 1 := by
  change metricPair (assemble (1 : Mat3) 1 0) (1,v) (1,v) = _
  rw [adm_metricPair _ _ _ Matrix.isSymm_one]
  simp [admSpatialPair, one_mulVec, space3_dot_self]
  ring

private theorem reducedMetric_timePair_error (z : ReducedConfiguration) (v : Space3) :
    |metricPair (reducedMetric z) (1,v) (1,v) - (‖v‖ ^ 2 - 1)| ≤
      16 * ‖z‖ * (1 + ‖v‖ ^ 2) := by
  let w : Form4 := at4 (1,v)
  have hw (i : Index) : |w i| ≤ max 1 ‖v‖ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (abs_one (α := ℝ)).trans_le (le_max_left _ _)
    · exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v j)).trans (le_max_right _ _)
  rw [← carrier_flat_timePair v, metricPair, metricPair, ← Finset.sum_sub_distrib]
  have hsum : (∑ i : Index, ((∑ j : Index, (reducedMetric z) i j * w i * w j) -
      (∑ j : Index, flat4 i j * w i * w j))) =
      ∑ i : Index, ∑ j : Index, z (.inl (i,j)) * w i * w j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    change (flat4 i j + z (.inl (i,j))) * w i * w j - flat4 i j * w i * w j = _
    ring
  change |(∑ i : Index, ((∑ j : Index, (reducedMetric z) i j * w i * w j) -
      (∑ j : Index, flat4 i j * w i * w j)))| ≤ _
  rw [hsum]
  have hm : 0 ≤ max 1 ‖v‖ := zero_le_one.trans (le_max_left _ _)
  have hprod (i j : Index) : |z (.inl (i,j)) * w i * w j| ≤ ‖z‖ * (1 + ‖v‖ ^ 2) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ‖z‖ * max 1 ‖v‖ * max 1 ‖v‖ :=
        mul_le_mul (mul_le_mul ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm z _))
          (hw i) (abs_nonneg _) (norm_nonneg _)) (hw j) (abs_nonneg _ )
          (mul_nonneg (norm_nonneg _) hm)
      _ = ‖z‖ * (max 1 ‖v‖) ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rcases le_total 1 ‖v‖ with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          nlinarith [sq_nonneg ‖v‖]
  calc
    _ ≤ ∑ i : Index, |∑ j : Index, z (.inl (i,j)) * w i * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Index, ∑ _ : Index, ‖z‖ * (1 + ‖v‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hprod i j)
    _ = _ := by simp [Fintype.card_fin]; ring

theorem reducedMetric_sharp_cones {z : ReducedConfiguration} {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hz : ‖z‖ ≤ ε / 100) (v : Space3) :
    let q := metricPair (reducedMetric z) (1,v) (1,v)
    (‖v‖ ≤ 1 - ε → q ≤ 0) ∧ (q ≤ 0 → ‖v‖ ≤ 1 + ε) := by
  intro q
  let r := ‖v‖
  have hr : 0 ≤ r := norm_nonneg _
  have hd : |q - (r ^ 2 - 1)| ≤ ε / 4 * (1 + r ^ 2) :=
    (reducedMetric_timePair_error z v).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hh := abs_le.mp hd
  constructor
  · intro hv
    have hr₁ : r ≤ 1 := hv.trans (by linarith)
    have hgap : r ^ 2 ≤ 1 - ε := by
      calc
        r ^ 2 ≤ r * 1 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hr₁ hr
        _ ≤ _ := by simpa using hv
    have hmul : ε / 4 * (1 + r ^ 2) ≤ ε / 2 := by
      have h₁ : 1 + r ^ 2 ≤ 2 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ε / 4 by positivity)]
    linarith [hh.2]
  · intro hq
    by_contra! hv
    have hx : 0 < r ^ 2 - (1 + ε) ^ 2 :=
      sub_pos.mpr ((sq_lt_sq₀ (by positivity) hr).2 hv)
    have h₁ : 0 ≤ (1 - ε / 4) * (r ^ 2 - (1 + ε) ^ 2) :=
      mul_nonneg (by linarith) hx.le
    have he : 0 < (1 - ε / 4) * (1 + ε) ^ 2 - (1 + ε / 4) := by
      nlinarith only [hε, mul_pos hε (sub_pos.mpr hε₁),
        mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hε₁)]
    nlinarith only [hh.1, hq, h₁, he]

open QG.Scalar.Geometry.ADM

private theorem carrier_abs_matrix_entry {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i j : n) :
    |A i j| ≤ ‖A‖ := by
  let rows := WithLp.toLp 2 (fun k : n => WithLp.toLp 2 (A k))
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (rows i) j).trans (PiLp.norm_apply_le rows i)

/-- Each near-flat lapse and shift deviation is linear in the actual
configuration cap. The inverse metric stays bounded on the same ball. -/
theorem exists_carrierLinearADM :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : ReducedConfiguration, ‖z‖ < r →
      (∀ i j : Index, z (.inl (i,j)) = z (.inl (j,i))) →
      let g := reducedMetric z
      |lapseOf g - 1| ≤ C * ‖z‖ ∧
      (∀ i, |shiftOf g i| ≤ C * ‖z‖) ∧
      (∀ i j, |g i j - flat4 i j| ≤ ‖z‖) ∧
      (∀ i j, |g i j| ≤ C ∧ |g⁻¹ i j| ≤ C) := by
  let g : ReducedConfiguration → Tensor := reducedMetric
  let h (z : ReducedConfiguration) := spatialBlock (g z)
  have hg : Continuous g := continuous_matrix fun i j =>
    continuous_const.add (continuous_apply (Sum.inl (i,j) : ReducedComponent))
  have hh : Continuous h := continuous_matrix fun i j =>
    (continuous_apply j.succ).comp ((continuous_apply i.succ).comp hg)
  have hdet : (g 0).det ≠ 0 := by
    change (reducedMetric (0 : ReducedConfiguration)).det ≠ 0
    rw [reducedMetric_zero]
    rw [det_assemble _ _ _ Matrix.isSymm_one]
    norm_num
  have hhdet : (h 0).det ≠ 0 := by
    simp [h,g,reducedMetric_zero,spatialBlock_assemble]
  have hgInv : ContinuousAt (fun z => (g z)⁻¹) 0 :=
    (continuousAt_matrix_inv (g 0) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp
      hg.continuousAt
  have hhInv : ContinuousAt (fun z => (h z)⁻¹) 0 :=
    (continuousAt_matrix_inv (h 0) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hhdet)).comp
      hh.continuousAt
  let C₀ := ‖g 0‖ + ‖(g 0)⁻¹‖ + ‖(h 0)⁻¹‖ + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hg₀ : ‖g 0‖ < C₀ := by dsimp [C₀]; linarith [norm_nonneg ((g 0)⁻¹),norm_nonneg ((h 0)⁻¹)]
  have hgI₀ : ‖(g 0)⁻¹‖ < C₀ := by dsimp [C₀]; linarith [norm_nonneg (g 0),norm_nonneg ((h 0)⁻¹)]
  have hhI₀ : ‖(h 0)⁻¹‖ < C₀ := by dsimp [C₀]; linarith [norm_nonneg (g 0),norm_nonneg ((g 0)⁻¹)]
  have hEv := (hg.continuousAt.norm.eventually (gt_mem_nhds hg₀)).and
    ((hgInv.norm.eventually (gt_mem_nhds hgI₀)).and (hhInv.norm.eventually (gt_mem_nhds hhI₀)))
  obtain ⟨r₀,hr₀,hBall⟩ := Metric.mem_nhds_iff.mp hEv
  obtain ⟨r₁,hr₁,hADM⟩ := exists_carrierNearFlat_adm
  let r := min 1 (min r₀ r₁)
  let C := 1 + 9 * C₀
  refine ⟨r,C,lt_min zero_lt_one (lt_min hr₀ hr₁),by positivity,?_⟩
  intro z hz hSym
  have hBounds := hBall (mem_ball_zero_iff.mpr (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hG,hGI,hHI⟩ := hBounds
  have hz₁ : ‖z‖ ≤ 1 := hz.le.trans (min_le_left _ _)
  obtain ⟨hPos,hN,_,he,_,_⟩ := hADM z
    (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hSym
  have hN₀ : 0 < blockLapse (g z) := by change 1/2 < blockLapse (g z) at hN; linarith
  have hzEntry (i j : Index) : |g z i j - flat4 i j| ≤ ‖z‖ := by
    change |flat4 i j + z (.inl (i,j)) - flat4 i j| ≤ ‖z‖
    rw [add_sub_cancel_left, ← Real.norm_eq_abs]
    exact norm_le_pi_norm z _
  have hzTime (i : Axis) : |g z 0 i.succ| ≤ ‖z‖ := by
    simpa only [show flat4 0 i.succ = 0 by
      change (∑ j, (1 : Mat3) i j * (0 : Axis → ℝ) j) = 0
      simp, sub_zero] using hzEntry 0 i.succ
  have hShift (i : Axis) : |shiftOf (g z) i| ≤ 3 * C₀ * ‖z‖ := by
    unfold shiftOf
    calc
      _ ≤ ∑ j : Axis, |(h z)⁻¹ i j * g z 0 j.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Axis, C₀ * ‖z‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul ((carrier_abs_matrix_entry _ _ _).trans hHI.le) (hzTime j)
          (abs_nonneg _) hC₀.le
      _ = _ := by norm_num [mul_assoc]
  have hN₂ : |blockLapseSq (g z) - 1| ≤ C * ‖z‖ := by
    have hTime : |g z 0 0 + 1| ≤ ‖z‖ := by
      simpa only [show flat4 0 0 = -1 by norm_num [flat4,assemble], sub_neg_eq_add]
        using hzEntry 0 0
    rw [blockLapseSq, dotProduct, sub_sub]
    calc
      _ ≤ |∑ i : Axis, g z 0 i.succ * shiftOf (g z) i| + |g z 0 0 + 1| := abs_sub _ _
      _ ≤ (∑ _ : Axis, 3 * C₀ * ‖z‖) + ‖z‖ := by
        refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hTime
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul ((hzTime i).trans hz₁) (hShift i)
          (abs_nonneg _) zero_le_one
      _ = _ := by norm_num [C]; ring
  have hLapse : lapseOf (g z) = blockLapse (g z) := by
    calc
      _ = lapseOf (assemble (h z) (blockLapse (g z)) (shiftOf (g z))) := congrArg lapseOf he
      _ = _ := lapseOf_assemble _ _ _ hPos hN₀
  have hNN : (blockLapse (g z))^2 = blockLapseSq (g z) := Real.sq_sqrt (Real.sqrt_pos.mp hN₀).le
  have hFactor : (blockLapse (g z))^2 - 1 = (blockLapse (g z) - 1) * (blockLapse (g z) + 1) := by ring
  rw [← hNN, hFactor, abs_mul, abs_of_nonneg (by linarith : 0 ≤ blockLapse (g z) + 1)] at hN₂
  refine ⟨?_,fun i => (hShift i).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)),
    hzEntry,fun i j => ⟨(carrier_abs_matrix_entry _ _ _).trans (hG.le.trans ?_),
      (carrier_abs_matrix_entry _ _ _).trans (hGI.le.trans ?_)⟩⟩
  · rw [hLapse]
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans hN₂
  all_goals dsimp [C]; linarith

/-- A bounded inverse metric and scalar first jet bound the actual
Einstein–scalar stress, including the Lorentzian trace term. -/
theorem carrier_stress_le {g : Metric4} {φ : Function4} {p : Four} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hg : ∀ i j, |g p i j| ≤ C ∧ |(g p)⁻¹ i j| ≤ C)
    (hφ : ∀ i, |d4 φ i p| ≤ D) (i j : Index) :
    |stress g φ p i j| ≤ (1 + 8 * C ^ 2) * D ^ 2 := by
  let A : Tensor := Matrix.of fun i j => d4 φ i p * d4 φ j p
  have hA (i j : Index) : |A i j| ≤ D ^ 2 := by
    change |d4 φ i p * d4 φ j p| ≤ _
    rw [abs_mul, pow_two]
    exact mul_le_mul (hφ i) (hφ j) (abs_nonneg _) hD
  have hTr : |contract (g p)⁻¹ A| ≤ 16 * C * D ^ 2 := by
    unfold contract
    calc
      _ ≤ ∑ i : Index, |∑ j : Index, (g p)⁻¹ i j * A i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Index, ∑ _ : Index, C * D ^ 2 := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hg i j).2 (hA i j) (abs_nonneg _) hC
      _ = _ := by norm_num; ring
  change |A i j - (contract (g p)⁻¹ A / 2) * g p i j| ≤ _
  calc
    _ ≤ |A i j| + |(contract (g p)⁻¹ A / 2) * g p i j| := abs_sub _ _
    _ ≤ D ^ 2 + (16 * C * D ^ 2 / 2) * C := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (hA i j) (mul_le_mul (div_le_div_of_nonneg_right hTr (by norm_num))
        (hg i j).1 (abs_nonneg _) (by positivity))
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
