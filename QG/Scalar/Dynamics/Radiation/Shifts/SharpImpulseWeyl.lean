import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShift

/-! An additive energy shift absorbs the energy scale of a Weyl label. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private moving_displaced_power_one from QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial

variable {H : Hilbert} {c : Constants}

private theorem impulse_linear_shift_step (S : Sectors H) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ}, 0 ≤ s →
      ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight m) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∀ {v z : H.E},
        Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power (↑m+1)) v z →
        ∃ l, Graph X.operator v l ∧
          (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound m l
            (C * (normAmp (weightAmp (labelWeight m) g) / Real.sqrt (1+s)) * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  let hE := (S.energyScale c.quantum).nonnegative
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨D,hD,hLinear⟩ := response_ordinary_half_energy_lift (c := c) S m
  refine ⟨2^m*(2*D), by positivity, fun {s} hs {g} hg hw {X} hX {v z} hz => ?_⟩
  let a := 1+s
  let N := normAmp (weightAmp (labelWeight m) g)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  have hhalf (p : ℝ) (hp : 0 ≤ p) (hpm : p ≤ m) :
      ∃ l, Graph X.operator v l ∧ E.graphBound p l
        (D*N*(a^(-((m : ℝ)+1-(p+1/2)))*‖z‖)) := by
    obtain ⟨u,hu,huN⟩ := impulse_power_from_shift hE hs
      (show 0 ≤ p+1/2 by positivity) (show p+1/2 ≤ ↑m+1 by linarith) hz
    obtain ⟨l,hl,w,hw',hwN⟩ := hLinear p hp hpm hg hw hX hu
    exact ⟨l,hl,w,hw',hwN.trans (mul_le_mul_of_nonneg_left huN (mul_nonneg hD.le hN))⟩
  obtain ⟨l,hl,w,hw',hwN⟩ := hhalf m hm le_rfl
  obtain ⟨l₀,hl₀,w₀,hw₀,hw₀N⟩ := hhalf 0 le_rfl hm
  have hEq : l₀ = w₀ := (powerZero E _ _).mp hw₀
  rw [← hEq, graphUnique hl₀ hl, zero_add] at hw₀N
  obtain ⟨y,hy,hyN⟩ := impulse_shift_from_power hE hs m hw'
  refine ⟨l,hl,y,hy,hyN.trans ?_⟩
  have h₁ : -((m : ℝ)+1-(m+1/2)) = -(1/2 : ℝ) := by ring
  have h₂ : a^m * a^(-((m : ℝ)+1-1/2)) = a^(-(1/2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    ring
  have hRoot : a^(-(1/2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  rw [h₁] at hwN
  calc
    _ ≤ 2^m * (D*N*(a^(-(1/2 : ℝ))*‖z‖) +
        a^m * (D*N*(a^(-((m : ℝ)+1-1/2))*‖z‖))) :=
      mul_le_mul_of_nonneg_left (add_le_add hwN
        (mul_le_mul_of_nonneg_left hw₀N (by positivity))) (by positivity)
    _ = _ := by
      change _ = (2^m*(2*D))*(N/Real.sqrt a)*‖z‖
      rw [show a^m * (D*N*(a^(-((m : ℝ)+1-1/2))*‖z‖)) =
        D*N*((a^m*a^(-((m : ℝ)+1-1/2)))*‖z‖) by ring, h₂, hRoot, div_eq_mul_inv]
      ring

private theorem impulse_shift_monomial_lower {E : Spectrum H} (hE : E.nonnegative)
    {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {v z : H.E}
    (hz : Graph ((impulseShiftedEnergy E s).power (↑m+1)) v z) :
    (impulseShiftedEnergy E s).graphBound m v ((1+s)⁻¹ * ‖z‖) := by
  have hm : Measurable (fun e => powerSymbol m (s+e)) := (powerMeas m).comp (by fun_prop)
  have hM : Measurable (fun e => powerSymbol (↑m+1) (s+e)) :=
    (powerMeas _).comp (by fun_prop)
  obtain ⟨y,hy,hyN⟩ := graphOfDomination hm hM
    ((impulseShiftedEnergy_graph E s _ v z).mp hz)
    (show 0 ≤ (1+s)⁻¹ by positivity) (by
      filter_upwards [positiveAE hE v] with e he
      have hA : 0 < 1+s := by positivity
      have hB : 0 < 1+(s+e) := by positivity
      rw [show (m : ℝ)+1 = ((m+1 : ℕ) : ℝ) by norm_num]
      simp only [powerSymbol, Complex.norm_real, Real.rpow_natCast,
        Real.norm_of_nonneg (pow_nonneg hB.le _)]
      rw [← div_eq_inv_mul, le_div_iff₀ hA, pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact ⟨y, (impulseShiftedEnergy_graph E s m v y).mpr hy, hyN⟩

private theorem impulse_displaced_shift_one (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (labelWeight 1) g))
    (hω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g))
    (hω₁ : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (weightAmp (labelWeight 1) g)))
    {X : Spectrum H} (hX : Stone X
      (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g))))
    {s : ℝ} {v u l e : H.E}
    (hu : Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power 1) v u)
    (he : Graph (S.fock c.hbar).energy.operator v e) (hl : Graph X.operator v l) :
    let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
    Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power 1)
      (S.displacement g v) (S.displacement g (u+l+a • v)) := by
  let E := (S.fock c.hbar).energy
  let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
  have hSym : (fun t : ℝ => powerSymbol 1 (s+t)) = freq + fun _ => ((1+s : ℝ) : ℂ) := by
    ext t
    simp only [powerSymbol, Real.rpow_one, freq, Pi.add_apply, ← Complex.ofReal_add]
    congr 1
    ring
  have hU : u = e + ((1+s : ℝ) : ℂ) • v := by
    apply graphUnique ((impulseShiftedEnergy_graph E s 1 _ _).mp hu)
    rw [hSym]
    exact graphAdd freqMeas measurable_const he (graphConst E v _)
  have hu₀ := (powerOne E v e).mpr he
  have hD := moving_displaced_power_one c.quantum hg hg₁ hω hω₁ hX hu₀ he hl
  rw [map_add] at hD
  have hD₀ := (powerOne E _ _).mp hD
  apply (impulseShiftedEnergy_graph E s 1 _ _).mpr
  rw [hSym]
  have h := graphAdd freqMeas measurable_const hD₀ (graphConst E (S.displacement g v)
    ((1+s : ℝ) : ℂ))
  change Graph (E.mult (freq + fun _ => ((1+s : ℝ) : ℂ))) (S.displacement g v)
    (S.displacement g (u+l+a • v))
  rw [hU]
  rw [← map_smul, ← map_add] at h
  rw [show e + ((1+s : ℝ) : ℂ) • v + l + a • v =
      e + l + a • v + ((1+s : ℝ) : ℂ) • v by abel]
  exact h

set_option maxHeartbeats 1050000 in
/-- Integer Weyl graph preservation with a scalar shift on both faces.
The mean energy spends the shift once and a linear insertion spends its square root. -/
theorem shifted_displacement_integer (S : Sectors H) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ}, 0 ≤ s → ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) →
      Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ), ∀ D ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (labelWeight j)
          (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g)) ∧
          normAmp (weightAmp (labelWeight j)
            (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g)) ≤ B * Real.sqrt (1+s)) →
        |(pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re| ≤ D*(1+s) →
        ∀ {v z : H.E}, Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power m) v z →
          (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound m (S.displacement g v)
            ((1+C*B+D)^m * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {s} _ {g} _ _ _ _ B _ D _ _ _ {v z} hz => ?_⟩
    have hEq := (powerZero (impulseShiftedEnergy E s) v z).mp
      (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement g v, ?_, by simp [hEq]⟩
    simpa only [Nat.cast_zero] using (powerZero (impulseShiftedEnergy E s) _ _).mpr rfl
  | succ m ih =>
    obtain ⟨C₀,hC₀,hInd⟩ := ih
    obtain ⟨C₁,hC₁,hLin⟩ := impulse_linear_shift_step (c := c) S m
    refine ⟨C₀+C₁, by positivity,
      fun {s} hs {g} hg hg₁ hω hω₁ B hB D hD hWeight hMean {v z} hz => ?_⟩
    let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
    let f := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g
    let J := impulseShiftedEnergy E s
    have hJ := impulseShiftedEnergy_nonnegative hE hs
    have hz' : Graph (J.power (↑m+1)) v z := by simpa only [Nat.cast_succ] using hz
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨u,hu,_⟩ := powerMono hJ (show (1 : ℝ) ≤ ↑m+1 by linarith) hz'
    have huz : Graph (J.power m) u z := (powerProduct hJ hu (m : ℝ) z).mpr
      (by simpa only [add_comm (1 : ℝ)] using hz')
    obtain ⟨e₀,he₀,_⟩ := impulse_power_from_shift hE hs zero_le_one
      (show (1 : ℝ) ≤ ↑m+1 by linarith) hz'
    have he : Graph E.operator v (e₀-v) := (powerOne E _ _).mp
      (by rwa [sub_add_cancel])
    obtain ⟨X,hX⟩ := ordinaryStone_exists S (amplitude_smul Complex.I hω)
    obtain ⟨l,hl,w,hw,hwN⟩ := hLin hs (amplitude_smul Complex.I hω)
      (hWeight m (Nat.lt_succ_self m)).1 hX hz'
    have hW : ‖w‖ ≤ C₁*B*‖z‖ := by
      apply hwN.trans
      gcongr
      exact (div_le_iff₀ (Real.sqrt_pos.2 (by positivity : 0 < 1+s))).mpr
        (hWeight m (Nat.lt_succ_self m)).2
    obtain ⟨v',hv',hvN⟩ := impulse_shift_monomial_lower hE hs m hz'
    let y := u+l+a • v
    let z' := z+w+a • v'
    have hy : Graph (J.power m) y z' := by
      apply graphMem.mpr
      have ha := (J.power m).graph.smul_mem (a : ℂ) (graphMem.mp hv')
      have hadd := (J.power m).graph.add_mem (graphMem.mp huz) (graphMem.mp hw)
      simpa only [y, z', Complex.coe_smul, Prod.mk_add_mk, Prod.smul_mk] using
        (J.power m).graph.add_mem hadd ha
    have haN : ‖a • v'‖ ≤ D * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (D*(1+s))*((1+s)⁻¹*‖z‖) :=
          mul_le_mul hMean hvN (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    have hzN : ‖z'‖ ≤ (1+C₁*B+D)*‖z‖ := by
      calc
        _ ≤ ‖z‖+‖w‖+‖a • v'‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖z‖+C₁*B*‖z‖+D*‖z‖ := add_le_add (add_le_add le_rfl hW) haN
        _ = _ := by ring
    have hY := impulse_displaced_shift_one S hg hg₁ hω hω₁ hX hu he hl
    obtain ⟨q,hq,hqN⟩ := hInd hs hg hg₁ hω hω₁ B hB D hD
      (fun j hj => hWeight j (hj.trans (Nat.lt_succ_self m))) hMean hy
    refine ⟨q, ?_, ?_⟩
    · have hPower := (powerProduct hJ hY m q).mp hq
      rw [add_comm (1 : ℝ)] at hPower
      simpa only [Nat.cast_succ] using hPower
    · let K := 1+(C₀+C₁)*B+D
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hK₀ : 1+C₀*B+D ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₁.le hB]
      have hK₁ : 1+C₁*B+D ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₀.le hB]
      calc
        ‖q‖ ≤ (1+C₀*B+D)^m * ‖z'‖ := hqN
        _ ≤ K^m*(K*‖z‖) := mul_le_mul (pow_le_pow_left₀ (by positivity) hK₀ _)
          (hzN.trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
        _ = K^(m+1)*‖z‖ := by rw [pow_succ, mul_assoc]

end QG.Scalar.Dynamics.Radiation
