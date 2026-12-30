import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseWeyl
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-! Dilation transports the shifted maximal graphs with explicit reciprocal weights. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

variable {H : Hilbert} {c : Constants}

private theorem impulse_dilation_graph (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℂ} (hf : Measurable f) (v z : H.E) :
    Graph ((S.fock c.hbar).energy.mult fun e => f (e/L)) v z ↔
      Graph ((S.fock c.hbar).energy.mult f) (S.scaling L v) (S.scaling L z) := by
  let E := (S.fock c.hbar).energy
  let D := S.scaling L
  let k (e : ℝ) := L*e
  let g (e : ℝ) := f (e/L)
  have hk : Measurable k := by fun_prop
  have hg : Measurable g := hf.comp (measurable_id.div_const L)
  let T := (marginal E hk).spectral
  have hLaw (u : H.E) : E.law (D.symm u) = T.law u :=
    moving_free_energy_dilation_law c S hL u
  have hEq : g ∘ k = f := by
    funext e
    change f (L*e/L) = f e
    rw [mul_comm, mul_div_cancel_right₀ _ hL.ne']
  have h := transferGraph hLaw hg (D v) (D z)
  rw [marginalGraph E hk hg, hEq, D.symm_apply_apply, D.symm_apply_apply] at h
  exact h.symm

theorem impulse_dilation_shift_graph (S : Sectors H) {L s p : ℝ}
    (hL : 1 ≤ L) (hs : 0 ≤ s) (v z : H.E) :
    Graph ((impulseShiftedEnergy (S.fock c.hbar).energy (L*(1+s)-1)).power p) v z ↔
      Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power p)
        (S.scaling L v) ((L^(-p)) • S.scaling L z) := by
  let E := (S.fock c.hbar).energy
  let J := L*(1+s)-1
  let f (e : ℝ) := powerSymbol p (s+e)
  let g (e : ℝ) := powerSymbol p (J+e)
  let k (e : ℝ) := f (e/L)
  let d : ℝ := L^(-p)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hJ : 0 ≤ J := by
    dsimp [J]
    nlinarith [mul_nonneg hLp.le hs]
  have hf : Measurable f := (powerMeas p).comp (by fun_prop)
  have hg : Measurable g := (powerMeas p).comp (by fun_prop)
  have hk : Measurable k := hf.comp (measurable_id.div_const L)
  have hd : 0 < d := Real.rpow_pos_of_pos hLp _
  have hEq : ∀ e : ℝ, 0 ≤ e → k e = (d : ℂ) • g e := by
    intro e he
    have hbase : 1+(s+e/L) = L⁻¹ * (1+(J+e)) := by dsimp [J]; field_simp; ring
    dsimp [k, f, g, d, powerSymbol]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hLp.le, ← Real.rpow_neg hLp.le, Complex.ofReal_mul]
  have hInv : ∀ e : ℝ, 0 ≤ e → g e = (d⁻¹ : ℝ) • k e := by
    intro e he
    change g e = ((d⁻¹ : ℝ) : ℂ) • k e
    rw [hEq e he, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]
  have hMap : S.scaling L (d • z) = d • S.scaling L z := by
    simp only [← Complex.coe_smul, map_smul]
  rw [impulseShiftedEnergy_graph, impulseShiftedEnergy_graph]
  constructor
  · intro hz
    have hS := graphSmul hg hz (d : ℂ)
    have hx := (graphCongr E hk (hg.const_smul (d : ℂ))
      ((positiveAE (S.energyScale c.quantum).nonnegative v).mono (fun e => hEq e))).mpr hS
    have hh := (impulse_dilation_graph S hLp hf v (d • z)).mp hx
    rwa [hMap] at hh
  · intro hz
    change Graph (E.mult f) (S.scaling L v) (d • S.scaling L z) at hz
    rw [← hMap] at hz
    have hh := (impulse_dilation_graph S hLp hf v (d • z)).mpr hz
    have hS := graphSmul hk hh (d⁻¹ : ℝ)
    have hx := (graphCongr E hg (hk.const_smul ((d⁻¹ : ℝ) : ℂ))
      ((positiveAE (S.energyScale c.quantum).nonnegative v).mono (fun e => hInv e))).mpr hS
    change Graph (E.mult g) v ((d⁻¹ : ℝ) • d • z) at hx
    rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at hx
    exact hx

set_option maxHeartbeats 700000 in
/-- The shifted Weyl estimate for a supported label, with explicit dependence
on the annular radii and label norm divided by the square root of the shift. -/
theorem shifted_displacement_annular_integer (S : Sectors H) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {s r R N : ℝ}, 0 ≤ s → 0 < r → 0 ≤ R → 0 ≤ N →
      ∀ {g : Amp}, Amplitude g →
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
        normAmp g ≤ N * Real.sqrt (1+s) →
        ∀ {v z : H.E}, Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power m) v z →
          let W := (1+R)^m * (1+r^(-3/4 : ℝ))
          (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound m (S.displacement g v)
            ((1+C*(c.hbar*R*W*N)+c.hbar*R*N^2)^m * ‖z‖) := by
  obtain ⟨C,hC,hDisp⟩ := shifted_displacement_integer (c := c) S m
  refine ⟨C,hC, ?_⟩
  intro s r R N hs hr hR hN g hg hBand hgN v z hz W
  let ω (k : Space3) := c.hbar*‖k‖
  let W' (j : ℕ) := (1+R)^j * (1+r^(-3/4 : ℝ))
  have hωm : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hLabel₀ (j : ℕ) (k : Space3) : 0 ≤ labelWeight j k := by unfold labelWeight; positivity
  have hLabel (j : ℕ) (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
      labelWeight j k ≤ W' j := by
    dsimp only [labelWeight, W']
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) j)
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num)) 1)
      (by positivity) (by positivity)
  have hSome : ∀ᵐ k ∂volume, g k ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    hBand.mono fun _ h hg' => Classical.byContradiction fun hz' => hg' (h hz')
  have hg₁ : Amplitude (weightAmp (labelWeight 1) g) := (closing_weighted_amplitude hg
    (LabelBounds.measurable_labelWeight 1) (by dsimp [W']; positivity : 0 ≤ W' 1)
    (hSome.mono fun k hk hnz => (abs_of_nonneg (hLabel₀ 1 k)).symm ▸ hLabel 1 k (hk hnz))).1
  obtain ⟨hω, hωN⟩ := closing_weighted_amplitude hg hωm (mul_nonneg c.quantum.le hR)
    (hSome.mono fun k hk hnz => (abs_of_nonneg (hω₀ k)).symm ▸
      mul_le_mul_of_nonneg_left (hk hnz).2 c.quantum.le)
  have hWeighted (j : ℕ) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤
          c.hbar*R*W' j*normAmp g := by
    apply closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight j))
      (by dsimp [W']; positivity [c.quantum])
    filter_upwards [hSome] with k hk hnz
    change |ω k * labelWeight j k| ≤ c.hbar*R*W' j
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) (hLabel₀ j k))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk hnz).2 c.quantum.le) (hLabel j k (hk hnz))
      (hLabel₀ j k) (by positivity [c.quantum])
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    convert (hWeighted 1).1 using 1
    funext k i
    simp [weightAmp, mul_assoc]
  let B := c.hbar*R*W*N
  let D := c.hbar*R*N^2
  have hB : 0 ≤ B := by dsimp [B, W]; positivity [c.quantum]
  have hD : 0 ≤ D := by dsimp [D]; positivity [c.quantum]
  have hStone (j : ℕ) (hj : j < m) :
      let f := weightAmp (labelWeight j) (Complex.I • weightAmp ω g)
      Amplitude f ∧ normAmp f ≤ B * Real.sqrt (1+s) := by
    have he : weightAmp (labelWeight j) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight j k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨hf, hfN⟩ := hWeighted j
    have hIf := amplitude_smul Complex.I hf
    refine ⟨hIf, ?_⟩
    rw [← ampLp_norm hIf, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf]
    have hW : W' j ≤ W := by
      dsimp only [W', W]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj.le) (by positivity)
    refine hfN.trans ?_
    change _ ≤ c.hbar*R*W*N*Real.sqrt (1+s)
    rw [mul_assoc (c.hbar*R*W)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity [c.quantum])) hgN
      (by unfold normAmp; positivity) (by dsimp [W]; positivity [c.quantum])
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ D*(1+s) := by
    have hD' : (N*Real.sqrt (1+s))^2 = N^2*(1+s) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ‖pairAmp g (weightAmp ω g)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp g * normAmp (weightAmp ω g) := pair_bound hg hω
      _ ≤ normAmp g * (c.hbar*R*normAmp g) :=
        mul_le_mul_of_nonneg_left hωN (by unfold normAmp; positivity)
      _ = c.hbar*R*(normAmp g)^2 := by ring
      _ ≤ c.hbar*R*(N*Real.sqrt (1+s))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold normAmp; positivity) hgN 2)
          (by positivity [c.quantum])
      _ = _ := by rw [hD']; dsimp [D]; ring
  exact hDisp hs hg hg₁ hω hω₁ B hB D hD hStone hMean hz

/-- Integer bounds on a shifted graph interpolate on the same marginal spectrum. -/
theorem impulse_shift_interpolate {E : Spectrum H} (hE : E.nonnegative) {s q : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m) (hqm : q ≤ m)
    (U : Unitary H H) {C : ℝ} (hC : 1 ≤ C)
    (hU : ∀ v z, Graph ((impulseShiftedEnergy E s).power m) v z →
      (impulseShiftedEnergy E s).graphBound m (U v) (C*‖z‖))
    {v z : H.E} (hz : Graph ((impulseShiftedEnergy E s).power q) v z) :
    (impulseShiftedEnergy E s).graphBound q (U v) (C*‖z‖) := by
  let J := impulseShiftedEnergy E s
  have hJ := impulseShiftedEnergy_nonnegative hE hs
  let θ := q/(m : ℝ)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hq hm'.le, (div_le_one hm').mpr hqm⟩
  have hEq : (m : ℝ)*θ = q := by dsimp [θ]; field_simp
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : ‖T‖ ≤ C := (ContinuousLinearMap.opNorm_le_bound T zero_le_one
    (fun v => by change ‖U v‖ ≤ 1*‖v‖; rw [U.norm_map, one_mul])).trans hC
  rw [← hEq] at hz ⊢
  exact powerGraphBoundInterpolate J J hJ hJ hm'.le hm'.le T
    (zero_le_one.trans hC) hT hU θ hθ v z hz

end QG.Scalar.Dynamics.Radiation
