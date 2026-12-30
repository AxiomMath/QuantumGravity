import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare

/-! Laboratory graph and square-tail bounds for the power-small centres. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private softLabel_unscaled softLabel_size
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private pulse_square_cut pulse_square_incident from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- Uniform smooth label bounds with a fixed power of smallness in the first norm. -/
structure MovingPowerCentre (c : Constants) (L : ℝ) (M : ℕ → ℝ) (δ : ℝ) (y : Amp) : Prop where
  smooth : SmoothEnergy y
  amplitude : Amplitude (toAmp c y)
  bound : ∀ i, xNorm i y ≤ M i
  small : xNorm 1 y ≤ L^(-δ)

private theorem movingPowerCentre_weight {L δ : ℝ} {M : ℕ → ℝ} {y : Amp}
    (hy : MovingPowerCentre c L M δ y) (m : ℕ) :
    Amplitude (weightAmp (softConcentrationWeight c m) (toAmp c y)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (toAmp c y)) ≤ 2^m * M m := by
  obtain ⟨hw,hn⟩ := softLabel_unscaled c hy.smooth m
  exact ⟨hw,hn.trans (mul_le_mul_of_nonneg_left (hy.bound m) (by positivity))⟩

private theorem movingPowerCentre_lab (S : Sectors x.H) (M : ℕ → ℝ) (p : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {δ : ℝ} {y}, MovingPowerCentre c L M δ y →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
        (S.fock c.hbar).energy.graphBound p v (B*L^p) →
        (S.fock c.hbar).energy.graphBound p (S.scaling L (S.displacement (L • toAmp c y) v))
          (C*L^p*B) := by
  let m := p+2
  let K := 1 + (M 0)^2 + ((2:ℝ)^m * M m)^2
  have hK : 1 ≤ K := by dsimp only [K]; linarith [sq_nonneg (M 0), sq_nonneg ((2:ℝ)^m*M m)]
  obtain ⟨A,hA,hMove⟩ := softBall_displacement (c := c) S p
  refine ⟨2^p*(1+A*K^p), one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro L hL δ y hy v B hv hTop
  have hL₀ := zero_lt_one.trans_le hL
  have hB := (norm_nonneg _).trans hv
  let g := L • toAmp c y
  let R := K*L^2
  have hLR : L ≤ R := calc
    L = L*1 := (mul_one L).symm
    _ ≤ L*L := mul_le_mul_of_nonneg_left hL hL₀.le
    _ = L^2 := (sq L).symm
    _ ≤ R := le_mul_of_one_le_left (sq_nonneg _) hK
  have hd : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R := by
    refine (softLabel_size c hy.smooth hL₀.le).le.trans ?_
    have hNorm := hy.bound 0
    rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hNorm
    calc
      _ ≤ L^2 + L^2*(M 0)^2 :=
        add_le_add (one_le_pow₀ hL)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (sq_nonneg _))
      _ = (1+(M 0)^2)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨hw,hwN⟩ := movingPowerCentre_weight hy m
  have hgW : Amplitude (weightAmp (softConcentrationWeight c m) g) := by
    dsimp only [g]
    rw [weightAmp_real_smul]
    exact line_valid hw L
  have hgN : normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt R := by
    dsimp only [g]
    rw [weightAmp_real_smul, amp_real_smul, normAmp_smul_eq hw, Complex.norm_real,
      Real.norm_of_nonneg hL₀.le]
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ (L*(2^m*M m))^2 :=
        pow_le_pow_left₀ (mul_nonneg hL₀.le (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hwN hL₀.le) 2
      _ = ((2:ℝ)^m*M m)^2*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 1+(M 0)^2)) (sq_nonneg _)
  obtain ⟨z,hz,hzN⟩ := hTop
  obtain ⟨a,ha,haN⟩ := (hMove (hL.trans hLR) (line_valid hy.amplitude L) hd hgW hgN hv
    ⟨z,hz,hzN.trans (by gcongr)⟩).1
  obtain ⟨u,hu,huN⟩ := outgoing_scaling_absorbs_moment S hL₀ p ha
  refine ⟨u,hu,huN.trans ?_⟩
  simp only [LinearIsometryEquiv.norm_map, Real.rpow_natCast]
  have hScale : L⁻¹^p * (A*B*R^p) = A*K^p*(L^p)*B := by
    dsimp only [R]
    have hinv : L⁻¹*L^2 = L := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hL₀.ne', one_mul]
    rw [mul_left_comm (L⁻¹^p), ← mul_pow, mul_left_comm L⁻¹ K, hinv,
      mul_pow]
    ring
  calc
    _ ≤ (2:ℝ)^p*(B + L⁻¹^p*(A*B*R^p)) := by gcongr
    _ ≤ _ := by
      rw [hScale]
      have hB' : B ≤ L^p*B := le_mul_of_one_le_left hB (one_le_pow₀ hL)
      linarith only [mul_le_mul_of_nonneg_left hB' (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p)]

private theorem movingPower_square_margin (c : Constants) (M : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    ∀ᶠ L : ℝ in atTop, L^(-3/20 : ℝ) ≤ L^(-δ)/c.hbar^2 ∧
      ∀ {y}, MovingPowerCentre c L M δ y →
        responseCoherentSquareCenter (toAmp c y) ≤ (L^(-δ)/c.hbar^2)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).eventually_ge_atTop (c.hbar^2),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2*c.hbar)] with L hL h₁ h₂
  have hL₀ := zero_lt_one.trans_le hL
  have hQuantum := sq_pos_of_pos c.quantum
  constructor
  · rw [le_div_iff₀ hQuantum]
    calc
      _ ≤ L^(-3/20:ℝ)*L^(1/40:ℝ) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = L^(-1/8:ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  intro y hy
  refine (softLabel_squareCenter c (hy.smooth 1)).trans ?_
  calc
    _ ≤ (L^(-δ))^2/c.hbar :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.small 2) c.quantum.le
    _ ≤ _ := by
      rw [Real.rpow_neg hL₀.le, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
        div_mul_eq_mul_div, div_le_div_iff₀ c.quantum hQuantum]
      have hd := Real.rpow_pos_of_pos hL₀ δ
      have hm : (L^δ)⁻¹*(2*c.hbar) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hd.le)).trans_eq (inv_mul_cancel₀ hd.ne')
      calc
        _ = ((L^δ)⁻¹*(2*c.hbar))*((L^δ)⁻¹*c.hbar) := by ring
        _ ≤ 1*((L^δ)⁻¹*c.hbar) := mul_le_mul_of_nonneg_right hm (mul_nonneg (inv_nonneg.mpr hd.le) c.quantum.le)
        _ = _ := one_mul _


private theorem movingPowerCentre_square (S : Sectors H) (c : Constants) (M : ℕ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y}, MovingPowerCentre c L M δ y →
      ∀ {N : ℕ}, 200*(j+1) ≤ N → ∀ {v : H.E} {B : ℝ}, ‖v‖ ≤ B →
      (S.fock c.hbar).energy.graphBound N v (B*(L^(181/200:ℝ))^N) →
        ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-δ)))
          (S.scaling L (S.displacement (L • toAmp c y) v))‖ ≤ L^(-(j:ℝ))*B := by
  let A (m : ℕ) (_ : ℝ) := (2:ℝ)^m * M m
  filter_upwards [movingPower_square_margin c M hδ hδ', eventually_ge_atTop (2:ℝ),
    softSquare_rapidTail_variable (c := c) S A (fun _ => radialSubpower_const _) (j+1)]
    with L hMargin hL hCut
  intro y hy N hN v B hv hTop
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hB := (norm_nonneg _).trans hv
  let E := (S.fock c.hbar).energy
  let D := L^(91/100:ℝ)
  let U := (S.displacement (L • toAmp c y)).trans (S.scaling L)
  let J := L^(-δ)/c.hbar^2
  let P := responseSquareCut S J
  let w := E.P (Iic D) v
  let u := E.P (Ioi D) v
  have hw : E.P (Iic D) w = w := by
    change (E.P (Iic D) * E.P (Iic D)) v = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSmall : ‖P (U w)‖ ≤ L^(-((j:ℝ)+1))*B := by
    have h := hCut hMargin.1 hy.amplitude (hMargin.2 hy) (movingPowerCentre_weight hy) hw
    rw [Nat.cast_add, Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract _ measurableSet_Iic v).trans hv) (by positivity))
  have hLarge : ‖P (U u)‖ ≤ L^(-((j:ℝ)+1))*B :=
    (reached_projection_contract (responseSquareObservable.spectral S) measurableSet_Ici (U u)).trans
      ((U.norm_map u).le.trans (pulse_square_incident hN E hL₁ hTop))
  rw [pulse_square_cut]
  change ‖P (U v)‖ ≤ _
  rw [← show w + u = v from idealColourCut_energy_split E D v, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add hSmall hLarge).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ L*(L^(-((j:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀, show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
