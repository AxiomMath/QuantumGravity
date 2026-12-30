import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftNormal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseScaled

/-! The ordinary impulse estimate before binding gives a physical shifted
power bound through the exact Fock dilation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The comoving ordinary impulse bound with incident increment
`1 + L² t²` and one common shift `A`. -/
def OrdinaryBeforeBinding (c : Constants) {H : Hilbert} (S : Sectors H)
    (U : ℝ → ℝ → Unitary H H) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ζ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ t : ℝ, |t| ≤ 1 →
    ∀ A ≥ (1:ℝ), ∀ v z, let E := (S.fock c.hbar).energy
    Graph ((impulseShiftedEnergy E (A+L^2*t^2)).power k) v z →
      (impulseShiftedEnergy E (A-1)).graphBound k
        ((((S.scaling L).trans (U L t)).trans (S.scaling L).symm) v)
        (C*(1+L*t^2)^ζ*‖z‖)

theorem OrdinaryBeforeBinding.power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : ℝ → ℝ → Unitary x.H x.H} (h : OrdinaryBeforeBinding c S U) :
    ShiftNormalPower x U := by
  intro k hk ζ hζ
  obtain ⟨C, hC, hCost⟩ := h k hk ζ hζ
  let M := C*(2:ℝ)^k
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  let K := M*(2:ℝ)^ζ
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (by norm_num) hζ.le)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro t ht v z hz
  rw [hF] at hz ⊢
  let E := (S.fock c.hbar).energy
  let s := L*t^2
  let A := L*(1+s)
  let V := ((S.scaling L).trans (U L t)).trans (S.scaling L).symm
  have hL₀ := zero_le_one.trans hL
  have hs : 0 ≤ s := mul_nonneg hL₀ (sq_nonneg _)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hL (by linarith)
  have hCov (w : x.H.E) : U L t (S.scaling L w) = S.scaling L (V w) :=
    ((S.scaling L).apply_symm_apply (U L t (S.scaling L w))).symm
  have hComoving (v y : x.H.E)
      (hy : Graph ((impulseShiftedEnergy E (A-1)).power k) v y) :
      (impulseShiftedEnergy E (A-1)).graphBound k (V v) (M*(1+s)^ζ*‖y‖) := by
    have hInc : Measurable (fun e : ℝ => powerSymbol k (A+L^2*t^2+e)) :=
      (powerMeas k).comp (by fun_prop)
    have hBase : Measurable (fun e : ℝ => powerSymbol k (A-1+e)) :=
      (powerMeas k).comp (by fun_prop)
    obtain ⟨a, ha, haN⟩ := graphOfDomination hInc hBase
      ((impulseShiftedEnergy_graph E (A-1) k v y).mp hy)
      (show 0 ≤ (2:ℝ)^k by positivity) (by
        filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative v] with e he
        have hInc₀ : 0 ≤ 1+(A+L^2*t^2+e) := by positivity
        have hBase₀ : 0 ≤ 1+(A-1+e) := by linarith
        have hBound : 1+(A+L^2*t^2+e) ≤ 2*(1+(A-1+e)) := by
          dsimp only [A, s]
          nlinarith only [hL, he]
        simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hInc₀ _), Real.norm_of_nonneg (pow_nonneg hBase₀ _)]
        exact (pow_le_pow_left₀ hInc₀ hBound k).trans_eq (mul_pow 2 (1+(A-1+e)) k))
    obtain ⟨b, hb, hbN⟩ := hCost L hL t ht A hA v a
      ((impulseShiftedEnergy_graph E (A+L^2*t^2) k v a).mpr ha)
    refine ⟨b, hb, hbN.trans ?_⟩
    calc
      _ ≤ (C*(1+s)^ζ)*((2:ℝ)^k*‖y‖) :=
        mul_le_mul_of_nonneg_left haN (by positivity)
      _ = _ := by dsimp only [M]; ring
  obtain ⟨w, hw, hwN⟩ := impulse_dilation_preserves (c := c) S hL hs V (U L t)
    hCov hComoving hz
  refine ⟨w, hw, hwN.trans ?_⟩
  have ht₂ : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hRaise : (1+s)^ζ ≤ (2:ℝ)^ζ*L^ζ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL₀]
    exact Real.rpow_le_rpow (by positivity) (by
      dsimp only [s]
      linarith [mul_le_mul_of_nonneg_left ht₂ hL₀]) hζ.le
  calc
    _ ≤ (M*((2:ℝ)^ζ*L^ζ))*‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRaise (zero_le_one.trans hM)) (norm_nonneg _)
    _ = _ := by dsimp only [K]; ring

theorem ShiftNormalPower.strip (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P : Unitary x.H x.H)
    (hP : ∀ k : ℕ, 0 < k → QG.Scalar.Integration.PowerOrderOn x.F.energy P univ k k ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy P.symm univ k k)
    {U : ℝ → ℝ → Unitary x.H x.H}
    (h : OrdinaryBeforeBinding c S (fun L t => (P.symm.trans (U L t)).trans P)) :
    ShiftNormalPower x U := by
  have hForward := ShiftNormalPower.of_power (fun k hk => (hP k hk).1)
  have hReverse := ShiftNormalPower.of_power (fun k hk => (hP k hk).2)
  have hWord := (hForward.trans (h.power S hF)).trans hReverse
  have hEq : (fun L t => (P.trans ((P.symm.trans (U L t)).trans P)).trans P.symm) = U := by
    funext L t
    ext v
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rwa [hEq] at hWord

end QG.Scalar.Dynamics.Radiation
