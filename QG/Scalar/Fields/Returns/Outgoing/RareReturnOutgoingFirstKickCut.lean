import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickGraph
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

/-! Truncate the actual centered first kick in its original comoving energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

variable {c : Constants} {x : Realized c}

private theorem outgoing_centered_tail {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    {v z : x.H.E} (hz : Graph (x.F.energy.power p) v z) :
    ‖x.F.energy.P (Ioi a) v‖ ≤ (1+a)^(-p)*‖z‖ := by
  let E := x.F.energy
  let Q := E.P (Ioi a)
  have h := projectionGraph (measurableSet_Ioi (a := a)) (powerMeas p) hz
  have hSupport : ∀ᵐ t ∂E.law (Q v), t ∈ Ioi a := by
    change ∀ᵐ t ∂E.law (E.P (Ioi a) v), t ∈ Ioi a
    rw [projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  have hb : 0 < 1+a := by positivity
  have hWeight : ∀ᵐ t ∂E.law (Q v),
      ‖(1 : ℝ → ℂ) t‖ ≤ (1+a)^(-p)*‖powerSymbol p t‖ := by
    filter_upwards [hSupport] with t ht
    have hta : a ≤ t := (mem_Ioi.mp ht).le
    have ht' : 0 < 1+t := by linarith
    simp only [Pi.one_apply, norm_one,powerSymbol,Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
    rw [Real.rpow_neg hb.le]
    have hpos : 0 < (1+a)^p := Real.rpow_pos_of_pos hb _
    exact (le_inv_mul_iff₀ hpos).mpr
      (by simpa only [mul_one] using Real.rpow_le_rpow hb.le (by linarith) hp)
  obtain ⟨y,hy,hyN⟩ := graphOfDomination measurable_const (powerMeas p) h
    (Real.rpow_nonneg hb.le _) hWeight
  rw [graphUnique hy (graphOne E _)] at hyN
  exact hyN.trans (mul_le_mul_of_nonneg_left (response_projection_contract E measurableSet_Ioi z)
    (Real.rpow_nonneg hb.le _))

set_option maxHeartbeats 1200000 in
/-- A fixed positive energy allowance in the comoving input cap gives
a rapid Hilbert replacement for every retained incident dyad of the
actual closing pulse. Subpower entry prices are used only at the
single ordinary graph order needed to pay the chosen error. -/
theorem rareReturn_outgoing_first_kick_cut_error (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {η : ℝ} (hη : 0 < η)
    (hEntry : ∀ m : ℕ, ∃ J : ℕ → ℝ, subpower atTop L J 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
          (|J n| * ((2 : ℝ)^j)^m * ‖v‖)) :
    ∀ l : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      let E := x.F.energy
      let R : ℝ := 2^j
      let frame := rareReturnOutgoingFirstKickFrame A S f (L n) (b n)
      let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
      let w := E.P (Iic (R*(L n)^η)) (frame.symm input)
      let cut := frame w
      E.P (Iic (R*(L n)^η)) w = w ∧ ‖w‖ ≤ ‖v‖ ∧
        ‖input-cut‖ ≤ Real.exp 1/(L n)^l*‖v‖ ∧
        ∀ T : ℝ, let wait := rareReturnOutgoingClosingWait (x := x) S T (L n)
          ‖(wait input - x.F.free (L n*T) input) -
            (wait cut - x.F.free (L n*T) cut)‖ ≤ 2*(Real.exp 1/(L n)^l*‖v‖) := by
  intro l
  obtain ⟨p,hp⟩ := exists_nat_ge (((l : ℝ)+1)/η)
  have hPower : (l : ℝ)+1 ≤ η*p := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hp
  obtain ⟨J,hJ,hEntry⟩ := hEntry p
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)), hJ 1 zero_lt_one,
    rareReturn_outgoing_first_kick_centered_dyad A S hF B hf L b hL hb p hEntry]
    with n hLn hJ hGraph
  intro j hj v hv E R frame input w cut
  let cap := R*(L n)^η
  let a := frame.symm input
  let tail := E.P (Ioi cap) a
  have hL₀ := zero_lt_one.trans_le hLn
  have hR : 0 < R := by dsimp only [R]; positivity
  have hCap : 0 < cap := by dsimp only [cap]; positivity
  have hw : E.P (Iic cap) w = w :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E le_rfl).1 a
  have haNorm : ‖a‖ = ‖v‖ := by
    simp only [a, input, rareReturnOutgoingClosingInput, LinearIsometryEquiv.norm_map]
  have hNorm : ‖w‖ ≤ ‖v‖ := (response_projection_contract E measurableSet_Iic a).trans_eq haNorm
  have hSum : w + tail = a := by
    simpa only [w,tail,cap,a,E,compl_Iic] using
      response_projection_complement (x := x) (Iic cap) measurableSet_Iic a
  have hDiff : input-cut = frame tail := by
    have h := congrArg frame hSum
    simp only [map_add,a,LinearIsometryEquiv.apply_symm_apply] at h
    rw [← h]
    change frame w + frame tail - frame w = frame tail
    abel
  obtain ⟨z,hz,hzN⟩ := hGraph j hj v hv
  have hTail : ‖tail‖ ≤ Real.exp 1/(L n)^l*‖v‖ := by
    have hJ' : |J n| ≤ L n := by simpa only [zero_add,Real.rpow_one] using hJ
    calc
      ‖tail‖ ≤ (1+cap)^(-(p : ℝ))*‖z‖ := outgoing_centered_tail hCap.le (Nat.cast_nonneg p) hz
      _ ≤ cap^(-(p : ℝ))*(Real.exp 1*L n*R^p*‖v‖) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hCap (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg p)))
          (hzN.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = Real.exp 1*(L n)^(1-η*p)*‖v‖ := by
        rw [Real.rpow_neg hCap.le, Real.rpow_natCast, show cap^p = R^p * (L n)^(η*(p : ℝ)) from by
          dsimp only [cap]
          rw [mul_pow,← Real.rpow_natCast ((L n)^η),← Real.rpow_mul hL₀.le]]
        rw [Real.rpow_sub hL₀, Real.rpow_one]
        field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg hL₀.le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLn (by linarith))
            (Real.exp_nonneg _)) (norm_nonneg _)
  have hError : ‖input-cut‖ ≤ Real.exp 1/(L n)^l*‖v‖ := by
    rw [hDiff,frame.norm_map]
    exact hTail
  refine ⟨hw,hNorm,hError,?_⟩
  intro T wait
  let W : Unitary x.H x.H := ((x.J.trans x.energyMap).trans
    (translations (S.fock c.hbar).charge c.hbar (-(L n*T), 0))).trans
      (x.J.trans x.energyMap).symm
  have hW (u : x.H.E) : wait u = W u := by
    dsimp only [wait,rareReturnOutgoingClosingWait,W,LinearIsometryEquiv.trans_apply]
    rw [translations_time]
  have hGap : (wait input - x.F.free (L n*T) input) -
      (wait cut - x.F.free (L n*T) cut) =
      W (input-cut) - x.F.free (L n*T) (input-cut) := by
    simp only [hW,map_sub]
    abel
  rw [hGap]
  exact (norm_sub_le _ _).trans (by
    rw [W.norm_map,QG.Scalar.Scattering.free_norm,← two_mul]
    exact mul_le_mul_of_nonneg_left hError (by norm_num))

set_option maxHeartbeats 950000 in
/-- The discarded first-kick input in the comoving moving frame has
rapid error in each maximal ordinary graph, with the same incident
dyad power as its retained part. -/
theorem rareReturn_outgoing_first_kick_cut_graph_error (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {η : ℝ} (hη : 0 < η)
    (hEntry : ∀ m : ℕ, ∃ J : ℕ → ℝ, subpower atTop L J 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
          (|J n| * ((2 : ℝ)^j)^m * ‖v‖)) (m l : ℕ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      let E := x.F.energy
      let R : ℝ := 2^j
      let frame := rareReturnOutgoingFirstKickFrame A S f (L n) (b n)
      let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
      E.graphBound m (E.P (Ioi (R*(L n)^η)) (frame.symm input))
        (Real.exp 1/(L n)^l*R^m*‖v‖) := by
  obtain ⟨p,hp⟩ := exists_nat_ge (((l : ℝ)+1)/η)
  have hPower : (l : ℝ)+1 ≤ η*p := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hp
  obtain ⟨J,hJ,hEntry⟩ := hEntry (m+p)
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)), hJ 1 zero_lt_one,
    rareReturn_outgoing_first_kick_centered_dyad A S hF B hf L b hL hb (m+p) hEntry]
    with n hLn hJ hGraph
  intro j hj v hv E R frame input
  let cap := R*(L n)^η
  have hL₀ := zero_lt_one.trans_le hLn
  have hR : 0 < R := by dsimp only [R]; positivity
  have hCap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨z,hz,hzN⟩ := hGraph j hj v hv
  have hz' : Graph (E.power ((m : ℝ)+p)) (frame.symm input) z := by
    simpa only [Nat.cast_add] using hz
  obtain ⟨y,hy,hyN⟩ := reached_wait_tail_power E (freeOrbit x.F c.quantum).positive
    hCap.le (Nat.cast_nonneg p) hz'
  refine ⟨y,hy,hyN.trans ?_⟩
  have hJ' : |J n| ≤ L n := by simpa only [zero_add,Real.rpow_one] using hJ
  calc
    _ ≤ cap^(-(p : ℝ))*(Real.exp 1*L n*R^(m+p)*‖v‖) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos hCap (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg p)))
        (hzN.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = Real.exp 1*(L n)^(1-η*p)*R^m*‖v‖ := by
      rw [Real.rpow_neg hCap.le,Real.rpow_natCast,pow_add,
        show cap^p = R^p * (L n)^(η*(p : ℝ)) from by
          dsimp only [cap]
          rw [mul_pow,← Real.rpow_natCast ((L n)^η),← Real.rpow_mul hL₀.le]]
      rw [Real.rpow_sub hL₀,Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [div_eq_mul_inv,← Real.rpow_natCast (L n) l,← Real.rpow_neg hL₀.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLn (by linarith))
          (Real.exp_nonneg _)) (by positivity)) (norm_nonneg _)

end QG.Scalar.Fields
