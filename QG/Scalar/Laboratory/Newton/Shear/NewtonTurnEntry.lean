import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! The fitted turn about its second centre enters any joint-energy
cutoff paid by the actual propagated graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

private theorem turn_graph_tail {H : Hilbert} {E : Spectrum H} {p R D ε : ℝ}
    (hp : 0 ≤ p) (hR : 0 ≤ R) (hD : D ≤ ε * (1 + R)^p)
    {v : H.E} (hv : E.graphBound p v D) :
    ‖E.P (Ioi R) v‖ ≤ ε := by
  let A := (1+R)^p
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith only [hR]) _
  have hDom (e : ℝ) : ‖ind (Ioi R) e‖ ≤ A⁻¹ * ‖powerSymbol p e‖ := by
    by_cases h : e ∈ Ioi R
    · have he : R < e := h
      have hBase : 0 ≤ 1 + e := by linarith only [hR,he]
      rw [show ind (Ioi R) e = 1 by simp [ind,h], norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hBase _)]
      calc
        1 = A⁻¹ * A := (inv_mul_cancel₀ hA.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith only [hR]) (by linarith only [he]) hp)
          (inv_nonneg.mpr hA.le)
    · rw [show ind (Ioi R) e = 0 by simp [ind,h], norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hA.le) (norm_nonneg _)
  obtain ⟨z,hz,hzN⟩ := hv
  have hBB := indBB (measurableSet_Ioi (a := R))
  obtain ⟨y,hy,hyN⟩ := graphOfDomination hBB.1 (powerMeas p) hz (inv_nonneg.mpr hA.le)
    (Eventually.of_forall hDom)
  rw [graphUnique hy (graphBounded E hBB v), boundedInd E measurableSet_Ioi] at hyN
  calc
    _ ≤ A⁻¹ * ‖z‖ := hyN
    _ ≤ A⁻¹ * (ε * A) := mul_le_mul_of_nonneg_left (hzN.trans hD) (inv_nonneg.mpr hA.le)
    _ = ε := by rw [mul_comm ε A, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (raw : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    {b : ℝ} (hb : 0 < b)

include installed pos hC hB raw hb

/-- A paid joint-energy graph bounds the turn's fitted output at the
chosen cutoff, including the perturbation before the two colours. -/
theorem newton_turn_entry {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ D R : ℝ} {x y : Amp},
      17 ≤ p → 0 ≤ R → D ≤ L^(1/4:ℝ) → D ≤ (η/2)*(1+R)^p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (f : Amp) := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K H near false b L p ((1+L^θ)^p) D x y →
      ∀ (Z : Unitary completedHilbert completedHilbert) (v : completedHilbert.E),
        E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 → ‖Z (U x v) - U x v‖ ≤ L^(-15/16:ℝ) →
        let u := (U y).symm (V (Z (U x v)))
        ‖u - E.P (Iic R) u‖ ≤ η := by
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hRate : ∀ᶠ L : ℝ in atTop, L^(-15/16:ℝ) ≤ η/6 := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 15/16)).eventually_le_const
        (show 0 < η/6 by positivity)
  filter_upwards [newton_colour_ordered installed pos hC hB raw hb, eventually_ge_atTop (1:ℝ),
    hRate] with L move hL hRate
  intro p θ D R x y hp hR hD hPaid E U pair Z v hv hvN localStep u
  have hL₀ := zero_lt_one.trans_le hL
  have hp₀ : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 17).trans hp
  have hθ : 0 ≤ L^θ := Real.rpow_nonneg hL₀.le _
  have hA : 0 < (1 + L^θ)^p := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hθ) _
  obtain ⟨z,hz,hzN⟩ := newton_projected_power hE hp₀ hθ v
  rw [hv] at hz
  have hvG : E.graphBound p v ((1 + L^θ)^p) :=
    ⟨z,hz,hzN.trans (mul_le_of_le_one_right hA.le hvN)⟩
  obtain ⟨w,_,hw,globalStep⟩ := move hp hA hD pair hvG
  have hCompare : ‖u - w‖ ≤ L^(-15/16:ℝ) + 2 * L^(-15/16:ℝ) := by
    rw [← (U y).norm_map, map_sub, show U y u = V (Z (U x v)) from
      LinearIsometryEquiv.apply_symm_apply _ _]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (U x v)) _).trans (add_le_add ?_ globalStep)
    rw [← map_sub, V.norm_map]
    exact localStep
  let Q := E.P (Ioi R)
  have hComp : u - E.P (Iic R) u = Q u := by
    simpa only [compl_Iic, Q] using
      (eq_sub_of_add_eq' (outer_projection_compl E (measurableSet_Iic (a := R)) u)).symm
  have hQ : ‖Q (u-w)‖ ≤ ‖u-w‖ := (fromSpectral E).contract measurableSet_Ioi _
  have hTail : ‖Q w‖ ≤ η/2 := turn_graph_tail hp₀ hR hPaid hw
  calc
    ‖u - E.P (Iic R) u‖ = ‖Q (u-w) + Q w‖ := by rw [hComp, ← map_add Q, sub_add_cancel]
    _ ≤ ‖Q (u-w)‖ + ‖Q w‖ := norm_add_le _ _
    _ ≤ ‖u-w‖ + η/2 := add_le_add hQ hTail
    _ ≤ η := by linarith only [hCompare,hRate]

end QG.Scalar.Laboratory
