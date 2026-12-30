import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand

/-! Subpower propagation on graph-controlled reached columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private graphBound_add_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softReached_tail {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {L R B η j : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hB : 0 ≤ B)
    {p k : ℕ} (hpk : p ≤ k) (hGap : j ≤ η*((k:ℝ)-(p:ℝ))) {v : H.E}
    (hTop : E.graphBound k v (B*R^k)) :
    E.graphBound p (E.P (Icc 0 (R*L^η))ᶜ v) (L^(-j)*B*R^p) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  have hpk' : (p:ℝ) ≤ k := Nat.cast_le.mpr hpk
  let a := (p:ℝ)-(k:ℝ)
  have ha : a ≤ 0 := sub_nonpos.mpr hpk'
  have hBase : 0 < R*L^η := by positivity
  obtain ⟨z,hz,hzN⟩ := rareReturn_complement_power E hE hBase.le hpk' hTop
  refine ⟨z,hz,hzN.trans ?_⟩
  change (1+R*L^η)^a*(B*R^k) ≤ _
  calc
    _ ≤ (R*L^η)^a*(B*R^k) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hBase (by linarith) ha) (by positivity)
    _ = L^(η*a)*B*R^p := by
      rw [Real.mul_rpow hR₀.le (by positivity), ← Real.rpow_mul hL₀.le,
        ← Real.rpow_natCast R k, ← Real.rpow_natCast R p]
      calc
        _ = L^(η*a)*B*(R^a*R^(k:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hR₀, show a+(k:ℝ) = p from sub_add_cancel ..]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hL (by
        dsimp only [a]
        calc
          η*((p:ℝ)-(k:ℝ)) = -(η*((k:ℝ)-(p:ℝ))) := by ring
          _ ≤ -j := neg_le_neg hGap)) hB) (by positivity)

/-- A sufficiently high fixed incident order supplies the same moving-clock
bound on reached columns with a norm and graph price at radius `R`. -/
theorem softReached_moving_clock (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ n : ℕ, AppliedLowerGain R₀ S (1/2) 0 n)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ (m : ℕ) {ξ : ℝ}, 0 < ξ → ∃ k : ℕ, m ≤ k ∧
      ∀ (M : ℕ → ℝ), (∀ n, 0 ≤ M n) → ∀ D : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ n, xNorm n y ≤ M n) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10 : ℝ) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound k v (B*R^k) →
      ∀ {T : ℝ}, |T| ≤ D →
        x.F.energy.graphBound m (softMovingClock f S L T (L • toAmp c y) v)
          (L^ξ*B*R^m) := by
  obtain ⟨ε,hε,hBand⟩ := softBand_moving_clock R₀ S hF hLower hUpper hd₀ hRadial hRadialInv
  refine ⟨ε,hε,?_⟩
  intro m ξ hξ
  let η := min (1/100) (ξ/(4*((m:ℝ)+1)))
  let j := 4*(m:ℝ)+1
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/100 := min_le_left ..
  have hηm : η*(m:ℝ) ≤ ξ/4 := by
    have hLimit : η ≤ ξ/(4*((m:ℝ)+1)) := min_le_right ..
    have h := (le_div_iff₀ (by positivity : 0 < 4*((m:ℝ)+1))).mp hLimit
    linarith
  obtain ⟨k,hk⟩ := exists_nat_ge ((m:ℝ)+j/η)
  have hmk' : (m:ℝ) ≤ k := (le_add_of_nonneg_right (by dsimp only [j]; positivity)).trans hk
  have hmk : m ≤ k := Nat.cast_le.mp hmk'
  have hGap : j ≤ η*((k:ℝ)-(m:ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (by linarith)
  have hGap₀ : j ≤ η*((k:ℝ)-(0:ℕ)) := by
    rw [Nat.cast_zero]
    exact hGap.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_nonneg m) _) hη.le)
  refine ⟨k,hmk,?_⟩
  intro M hM D
  obtain ⟨C,hC,hBall⟩ := softBall_moving_clock S hF hd₀ m hRadial hRadialInv (hOrders m)
  have hξ₄ : 0 < ξ/4 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop C,
    (tendsto_rpow_atTop (by positivity : 0 < ξ/2)).eventually_ge_atTop 2,
    hBand M hM m (hOrders m) (hOrders (2*m)) hξ₄ D, softLabel_maximum M,
    softLabel_radius c M hM (m+2) (by norm_num : (0:ℝ) < 1)]
    with L hL hCL hAbsorb hBand hMax hLabel
  intro y hy hY ha hStage R hR hRTop v B hv hTop T hT
  let E := x.F.energy
  let g := L • toAmp c y
  let d := 1+L^2*normAmp y^2
  let r := R*L^η
  let I := Icc (0:ℝ) r
  let w := E.P I v
  let u := E.P Iᶜ v
  let U := softMovingClock f S L T g
  have hE := (freeOrbit x.F c.quantum).positive
  have hB := (norm_nonneg v).trans hv
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow hL hη.le)
  have hrTop : r ≤ L^(91/100 : ℝ) := by
    calc
      _ ≤ L^(9/10 : ℝ)*L^η := mul_le_mul_of_nonneg_right hRTop (by positivity)
      _ = L^(9/10+η) := (Real.rpow_add hL₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hw : boundedEnergy x r w := by
    change (E.P (Iic r) * E.P I) v = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
      inter_eq_right.mpr (fun _ h => h.2)]
  obtain ⟨a,haGraph,haN⟩ := hBand hy hY ha hStage hr hrTop hw hT
  have haPrice : ‖a‖ ≤ L^(ξ/2)*B*R^m := by
    have hwNorm : ‖w‖ ≤ B := (response_projection_contract E measurableSet_Icc v).trans hv
    calc
      _ ≤ L^(ξ/4)*r^m*B := haN.trans (mul_le_mul_of_nonneg_left hwNorm (by positivity))
      _ = L^(ξ/4+η*(m:ℝ))*B*R^m := by
        dsimp only [r]
        rw [mul_pow, ← Real.rpow_natCast (L^η) m, ← Real.rpow_mul hL₀.le,
          Real.rpow_add hL₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hB) (by positivity)
  have hu : ‖u‖ ≤ L^(-j)*B := by
    obtain ⟨z,hz,hzN⟩ := softReached_tail E hE hL hR hB (Nat.zero_le k) hGap₀ hTop
    rw [Nat.cast_zero] at hz
    have hzEq := (powerZero E _ _).mp hz
    simpa only [u, I, r, hzEq, pow_zero, mul_one] using hzN
  have hR₄ : R ≤ L^4 := by
    rw [← Real.rpow_natCast L 4]
    exact hRTop.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have huGraph : E.graphBound m u ((L^(-j)*B)*(L^4)^m) := by
    obtain ⟨z,hz,hzN⟩ := softReached_tail E hE hL hR hB hmk hGap hTop
    exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hR) hR₄ m) (by positivity))⟩
  obtain ⟨hg,hdPair,hwLabel,hwLabelN⟩ := hLabel hy hY ha
  have hd₃ : d ≤ L^3 := by rw [← Real.rpow_natCast L 3]; exact hMax hY
  have hd₄ : d*L ≤ L^4 := (mul_le_mul_of_nonneg_right hd₃ hL₀.le).trans_eq (by ring)
  have hd₄' : d ≤ L^4 := (le_mul_of_one_le_right (by dsimp only [d]; positivity) hL).trans hd₄
  have hw₄ : normAmp (weightAmp (softConcentrationWeight c (m+2)) g) ≤ Real.sqrt (L^4) := by
    refine hwLabelN.trans (Real.sqrt_le_sqrt ?_)
    rwa [Real.rpow_one]
  obtain ⟨b,hbGraph,hbN⟩ := hBall hL₀ T (one_le_pow₀ hL) hg
    (hdPair.trans_le hd₄') hwLabel hw₄ hu huGraph
  have hbPrice : ‖b‖ ≤ B := by
    have hCancel : L^(-j)*(L^4)^m = L^(-1 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hL₀]
      congr 1
      dsimp only [j]
      push_cast
      ring
    calc
      _ ≤ C*(L^(-j)*B)*(L^4)^m := hbN
      _ = C*(L^(-j)*(L^4)^m)*B := by ring
      _ ≤ _ := by
        rw [hCancel, Real.rpow_neg_one]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (by positivity)) hB)
          |>.trans_eq (by rw [mul_inv_cancel₀ hL₀.ne', one_mul])
  have hSplit : w+u = v := response_projection_complement I measurableSet_Icc v
  have hAdd : U w+U u = U v := by
    rw [← hSplit]
    simp only [U, softMovingClock, show ∀ z, x.F.free (L*T) z =
      lowerClock_freeUnitary x (L*T) z from fun _ => rfl, map_add]
  have hOut := graphBound_add_rare ⟨a,haGraph,haPrice⟩ ⟨b,hbGraph,hbPrice⟩
  change E.graphBound m (U w+U u) _ at hOut
  rw [hAdd] at hOut
  obtain ⟨z,hz,hzN⟩ := hOut
  refine ⟨z,hz,hzN.trans ?_⟩
  have hOne : 1 ≤ L^(ξ/2)*R^m := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hL (by positivity)) (one_le_pow₀ hR)
  calc
    _ ≤ L^(ξ/2)*B*R^m + L^(ξ/2)*B*R^m := add_le_add_right
      ((le_mul_of_one_le_right hB hOne).trans_eq (by ring)) _
    _ = (2*L^(ξ/2))*B*R^m := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hB
      have hLossPow : L^(ξ/2)*L^(ξ/2) = L^ξ := by
        rw [← Real.rpow_add hL₀, show ξ/2+ξ/2 = ξ by ring]
      rw [← hLossPow]
      exact mul_le_mul_of_nonneg_right hAbsorb (by positivity)

end QG.Scalar.Dynamics.Radiation
