import QG.Scalar.Scattering.Shifts.HardShiftGatedEnds
import QG.Boson.Free
import QG.Cosmology.Canonical.ParticleLaw

/-! The occupation Gaussian pays all number powers of the hard-shift
generator, and the lower energy support controls the flow displacement. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace ContinuousLinearMap
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical

open private gatedShiftBlock gatedShiftPrice gatedShiftBlock_bound gatedShiftPrice_nonneg
  gatedShiftBlock_add gatedShiftBlock_add_right gatedShiftBlock_smul gatedShiftBlock_smul_right gatedShiftBlock_summable
  hardShiftGatedRaising_series from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private liftSectors from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits

variable {c : Constants} {x : Realized c} {B : ℝ}

/-- Every polynomial factor is summable against the Gaussian occupation
gate, even in the presence of exponential growth of the coefficients. -/
theorem lowerClock_summable_gauss_power {q k p : ℝ} (hq : 0 < q)
    (hk : 0 < k) (hp : 0 ≤ p) :
    Summable (fun n : ℕ => q^n * ((n : ℝ)+k)^p * Real.exp (-((n : ℝ)+2)^2/2)) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_exp_neg_nat.mul_left (Real.exp ((k - 1) * p)))
  refine eventually_atTop.2 ⟨⌈2 * (Real.log q + p + 1)⌉₊, fun n hn => ?_⟩
  have hn' := (Nat.le_ceil (2 * (Real.log q + p + 1))).trans (Nat.cast_le.mpr hn)
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb : 0 < (n : ℝ) + k := by positivity
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hb) hp
  have ht := mul_nonneg (sub_nonneg.mpr hn') hn₀
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_log hq, ← Real.exp_nat_mul,
    Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem lowerClock_summable_shiftGate_power (c : Constants) (B : ℝ) (hB : 0 < B)
    {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    Summable (fun n : ℕ => RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
      Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n)) * ((n : ℝ)+k)^p) := by
  let q := 2 * (Fintype.card Component : ℝ)
  let C := (2 : ℝ)^5 * (Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass)
  have hq : 0 < q := by
    have : 0 < Fintype.card Component := Fintype.card_pos
    dsimp only [q]
    positivity
  refine ((lowerClock_summable_gauss_power hq hk hp).mul_left C).of_nonneg_of_le
    (fun n => by unfold RadialForms.coefficient; positivity) ?_
  intro n
  have hD := (gateActiveCap_pos (c := c) hB n).le
  have hc : (Fintype.card (Spins n) : ℝ) = (Fintype.card Component : ℝ)^n := by simp [Spins]
  have hP : Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n)) ≤
      Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass *
        Real.exp (-((n : ℝ)+2)^2/2) := by
    rw [hardShiftCartesianPrice_eq c hD, Real.sqrt_mul (hardShiftCartesianPrice_nonneg c 1)]
    calc
      _ ≤ Real.sqrt (hardShiftCartesianPrice c 1) *
          Real.sqrt (c.mass * Real.exp (-((n : ℝ)+2)^2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) (Real.sqrt_nonneg _)
      _ = _ := by
        have he : Real.sqrt (Real.exp (-((n : ℝ)+2)^2)) =
            Real.exp (-((n : ℝ)+2)^2/2) := by
          apply (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).2
          rw [pow_two (Real.exp _), ← Real.exp_add]
          congr 1
          ring
        rw [Real.sqrt_mul (planck_pos c).le, he, mul_assoc]
  calc
    _ ≤ (((2 : ℝ)^(2+3+n) * (Fintype.card (Spins n) : ℝ)) *
        (Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass *
          Real.exp (-((n : ℝ)+2)^2/2))) * ((n : ℝ)+k)^p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (coefficient_le_exp_count 2 3 n) (by positivity))
          hP (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [hc, pow_add]; unfold C q; rw [mul_pow]; ring

private theorem gatedShiftPrice_summable_power (hB : 0 < B)
    {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    Summable (fun n : ℕ => ((n : ℝ) + k)^p * gatedShiftPrice c B n) := by
  simpa only [gatedShiftPrice, mul_left_comm, mul_assoc, mul_comm] using
    (lowerClock_summable_shiftGate_power c B hB hk hp).mul_left
      (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ))

private theorem hardShiftNumber_graph_wave {p : ℝ} {v w : x.H.E}
    (h : Graph (x.F.number.power p) v w) (m : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave m w k = powerSymbol p (m : ℝ) • x.F.wave m v k := by
  let S := liftSectors x
  have ht : Transported (S.fock c.hbar).number x.F.number (LinearIsometryEquiv.refl ℂ x.H.E) := by
    intro t ht' u
    change (S.fock c.hbar).number.P t u = x.F.number.P t u
    apply S.ext
    intro n
    filter_upwards [(S.fock c.hbar).count t ht' n u, x.F.count t ht' n u] with k h₁ h₂
    exact h₁.trans h₂.symm
  exact (S.number_graph (powerMeas p) v w).mp ((transportGraph ht (powerMeas p) v w).mpr h) m

private theorem cut_wave_power {p : ℝ} {v w : x.H.E}
    (h : Graph (x.F.number.power p) v w) (N m : ℕ) :
    x.F.wave m (LowerClock.cut x B N w) =ᵐ[volume]
      x.F.wave m (powerSymbol p (m : ℝ) • LowerClock.cut x B N v) := by
  have hw := hardShiftNumber_graph_wave h m
  have hs := (liftSectors x).wave_smul m (powerSymbol p (m : ℝ)) (LowerClock.cut x B N v)
  filter_upwards [LowerClock.cut_wave x B N m w, LowerClock.cut_wave x B N m v, hw, hs]
    with q hwcut hvcut hpw hsmul
  change x.F.wave m (powerSymbol p (m : ℝ) • LowerClock.cut x B N v) q =
    powerSymbol p (m : ℝ) • x.F.wave m (LowerClock.cut x B N v) q at hsmul
  rw [hwcut, hsmul, hvcut]
  split_ifs <;> simp only [hpw, smul_zero]

private theorem gatedShiftBlock_power_left (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {p : ℝ} {v w : x.H.E} (h : Graph (x.F.number.power p) v w) (n : ℕ) (u : x.H.E) :
    gatedShiftBlock hB hsmall n w u =
      ((((n : ℝ)+3)^p : ℝ) : ℂ) * gatedShiftBlock hB hsmall n v u := by
  let a := powerSymbol p ((2+n : ℕ) : ℝ)
  have hs : x.F.wave (2+n) (LowerClock.cut x B (n+3) (a • v)) =ᵐ[volume]
      x.F.wave (2+n) (a • LowerClock.cut x B (n+3) v) := by
    rw [map_smul]
  have hb : gatedShiftBlock hB hsmall n w u = gatedShiftBlock hB hsmall n (a • v) u :=
    lowerClock_shiftLift_congr _ n ((cut_wave_power h _ _).trans hs.symm) EventuallyEq.rfl
  rw [hb, gatedShiftBlock_smul]
  have ha : a = ((((n : ℝ)+3)^p : ℝ) : ℂ) := by
    unfold a powerSymbol
    push_cast
    congr 2
    ring
  rw [ha]

private theorem gatedShiftBlock_power_right (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {p : ℝ} {v w : x.H.E} (h : Graph (x.F.number.power p) v w) (n : ℕ) (u : x.H.E) :
    gatedShiftBlock hB hsmall n u w =
      ((((n : ℝ)+4)^p : ℝ) : ℂ) * gatedShiftBlock hB hsmall n u v := by
  let a := powerSymbol p ((3+n : ℕ) : ℝ)
  have hs : x.F.wave (3+n) (LowerClock.cut x B (n+3) (a • v)) =ᵐ[volume]
      x.F.wave (3+n) (a • LowerClock.cut x B (n+3) v) := by
    rw [map_smul]
  have hb : gatedShiftBlock hB hsmall n u w = gatedShiftBlock hB hsmall n u (a • v) :=
    lowerClock_shiftLift_congr _ n EventuallyEq.rfl ((cut_wave_power h _ _).trans hs.symm)
  rw [hb, gatedShiftBlock_smul_right]
  have ha : a = ((((n : ℝ)+4)^p : ℝ) : ℂ) := by
    unfold a powerSymbol
    push_cast
    congr 2
    ring
  simp only [ha, Complex.conj_ofReal]

private theorem hardShiftGatedSkew_numberBound (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C ≥ (0 : ℝ), ∀ u : x.H.E,
      x.F.number.graphBound p (hardShiftGatedSkew hB hsmall u) (C * ‖u‖) := by
  let price (n : ℕ) := (((n : ℝ)+4)^p + ((n : ℝ)+3)^p) * gatedShiftPrice c B n
  have hprice (n : ℕ) : 0 ≤ price n := by
    unfold price
    positivity [gatedShiftPrice_nonneg (c := c) (B := B) n]
  have hpriceSum : Summable price := by
    simp only [price, add_mul]
    exact (gatedShiftPrice_summable_power (by exact hB) (by norm_num : (0 : ℝ) < 4) hp).add
      (gatedShiftPrice_summable_power hB (by norm_num : (0 : ℝ) < 3) hp)
  let C := ∑' n, price n
  have hC : 0 ≤ C := tsum_nonneg hprice
  refine ⟨C, hC, fun u => ?_⟩
  let term (v : x.H.E) (n : ℕ) : ℂ :=
    ((((n : ℝ)+4)^p : ℝ) : ℂ) * conj (gatedShiftBlock hB hsmall n u v) -
      ((((n : ℝ)+3)^p : ℝ) : ℂ) * gatedShiftBlock hB hsmall n v u
  have hb (v : x.H.E) (n : ℕ) : ‖term v n‖ ≤ price n * ‖u‖ * ‖v‖ := by
    unfold term price
    have h₁ : 0 ≤ ((n : ℝ)+4)^p := by positivity
    have h₂ : 0 ≤ ((n : ℝ)+3)^p := by positivity
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
    calc
      _ ≤ ((n : ℝ)+4)^p * (gatedShiftPrice c B n * ‖u‖ * ‖v‖) +
          ((n : ℝ)+3)^p * (gatedShiftPrice c B n * ‖v‖ * ‖u‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (gatedShiftBlock_bound hB hsmall n u v) h₁)
          (mul_le_mul_of_nonneg_left (gatedShiftBlock_bound hB hsmall n v u) h₂)
      _ = _ := by ring
  have hs (v : x.H.E) := (hpriceSum.mul_right ‖u‖).mul_right ‖v‖
  have hn (v : x.H.E) : Summable (fun n => ‖term v n‖) :=
    (hs v).of_nonneg_of_le (fun _ => norm_nonneg _) (hb v)
  have hnorm (v : x.H.E) : ‖∑' n, term v n‖ ≤ (C * ‖u‖) * ‖v‖ := by
    refine (norm_tsum_le_tsum_norm (hn v)).trans
      (((hn v).tsum_le_tsum (hb v) (hs v)).trans_eq ?_)
    rw [tsum_mul_right, tsum_mul_right]
  let L : x.H.E →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑' n, term v n
      map_add' := fun v w => by
        have he (n : ℕ) : term (v+w) n = term v n + term w n := by
          simp only [term, gatedShiftBlock_add, gatedShiftBlock_add_right, map_add]
          ring
        simp_rw [he]
        exact (hn v).of_norm.tsum_add (hn w).of_norm
      map_smul' := fun a v => by
        have he (n : ℕ) : term (a • v) n = a * term v n := by
          simp only [term, gatedShiftBlock_smul, gatedShiftBlock_smul_right, map_mul, Complex.conj_conj]
          ring
        simp only [he, tsum_mul_left, RingHom.id_apply, smul_eq_mul] }
  let T := L.mkContinuous (C * ‖u‖) hnorm
  let z := (InnerProductSpace.toDual ℂ x.H.E).symm T
  refine ⟨z, (selfAdjointGraph (powerSelfAdjoint x.F.number p) _ _).mpr ?_, ?_⟩
  · intro v w hw
    rw [InnerProductSpace.toDual_symm_apply]
    change (∑' n, term v n) = ⟪hardShiftGatedSkew hB hsmall u, w⟫_ℂ
    rw [hardShiftGatedSkew, sub_apply, inner_sub_left, adjoint_inner_left,
      ← inner_conj_symm (hardShiftGatedRaising hB hsmall u) w,
      hardShiftGatedRaising_series, hardShiftGatedRaising_series]
    have h₁ := gatedShiftBlock_summable hB hsmall u w
    have h₂ := gatedShiftBlock_summable hB hsmall w u
    change (∑' n, term v n) =
      Complex.conjCLE (∑' n, gatedShiftBlock hB hsmall n u w) -
        (∑' n, gatedShiftBlock hB hsmall n w u)
    rw [Complex.conjCLE.map_tsum]
    change (∑' n, term v n) =
      (∑' n, conj (gatedShiftBlock hB hsmall n u w)) -
        (∑' n, gatedShiftBlock hB hsmall n w u)
    have hc : Summable (fun n => conj (gatedShiftBlock hB hsmall n u w)) :=
      (h₁.hasSum.mapL Complex.conjCLE.toContinuousLinearMap).summable
    rw [← hc.tsum_sub h₂]
    apply tsum_congr
    intro n
    rw [gatedShiftBlock_power_left hB hsmall hw, gatedShiftBlock_power_right hB hsmall hw]
    simp only [term, map_mul, Complex.conj_ofReal]
  · rw [(InnerProductSpace.toDual ℂ x.H.E).symm.norm_map]
    exact L.mkContinuous_norm_le (mul_nonneg hC (norm_nonneg _)) hnorm

/-- The displacement of a bounded exponential lies in the range of its
generator, with a bounded right factor obtained by shifting the series. -/
theorem exp_displacement_factor {H : Hilbert} (X : Op H) :
    ∃ Y : Op H, exp X - 1 = X * Y := by
  let f (n : ℕ) : Op H := ((n+1).factorial : ℝ)⁻¹ • X^n
  have hs : Summable f := by
    have hsum := norm_expSeries_summable' (𝕂 := ℝ) X
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hs' : (0 : ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
    have hle : (n.factorial : ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hs'.le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hn hle) (norm_nonneg _)
  refine ⟨∑' n, f n, ?_⟩
  rw [← hs.tsum_mul_left, show exp X = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • X^n by
    rw [exp_eq_tsum ℝ],
    (expSeries_summable' (𝕂 := ℝ) X).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  exact tsum_congr (fun n => by simp only [f, mul_smul_comm, pow_succ'])

/-- A displacement in the lower energy interval has a bounded energy power
on the full Hilbert space. -/
theorem lowerClock_displacement_energyBound (hB : 0 ≤ B) (U : Unitary x.H x.H)
    (hU : ∀ v, LowerClock.low x B (U v - v) = U v - v) (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ v, x.F.energy.graphBound p (U v - v) (C * ‖v‖) := by
  let C := (1+B) ^ max p 0
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  obtain ⟨J, hJ, hgraph⟩ := power_graph_of_projection x.F.energy
    (S := Ioo 0 B) measurableSet_Ioo (p := p) hC
    (fun e he => bandSymbol_bound (show e ∈ Icc 0 B from ⟨he.1.le, he.2.le⟩))
  refine ⟨2*C, by positivity, fun v => ⟨J (U v-v), ?_, ?_⟩⟩
  · have h := hgraph (U v-v)
    change Graph (x.F.energy.power p) (LowerClock.low x B (U v-v)) (J (U v-v)) at h
    rwa [hU] at h
  · calc
      _ ≤ C * ‖U v-v‖ := J.le_of_opNorm_le hJ _
      _ ≤ C * (‖U v‖ + ‖v‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
      _ = _ := by rw [U.norm_map]; ring

/-- Bounded graph displacements on both spectra preserve the same order of
the separate energy and joint number-energy bounds. -/
theorem graphControl_jointPowers_of_displacements {H : Hilbert} {h : ℝ} {F : Fock H h}
    (U : Unitary H H) (hE : F.energy.nonnegative)
    (hn : ∀ p ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ v, F.number.graphBound p (U v - v) (C * ‖v‖))
    (he : ∀ p ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ v, F.energy.graphBound p (U v - v) (C * ‖v‖)) :
    GraphControl F.energy U ∧ DS.jointPowers F U := by
  have graphAddDisplacement {S : Spectrum H} {p : ℝ} {v w a : H.E}
      (ha : Graph (S.power p) (U v - v) a) (hw : Graph (S.power p) v w) :
      Graph (S.power p) (U v) (a+w) := by
    have hadd := (S.power p).graph.add_mem (graphMem.mp ha) (graphMem.mp hw)
    apply graphMem.mpr
    simpa only [Prod.mk_add_mk, sub_add_cancel] using hadd
  constructor
  · intro p hp
    obtain ⟨C, hC, h⟩ := he p hp
    refine ⟨p, 1+C, hp, by positivity, fun v => ?_⟩
    obtain ⟨a, ha, hab⟩ := h v
    have hw : Graph (F.energy.power p) v (F.energy.power p v) := ⟨v.property, rfl⟩
    refine ⟨a + _, graphAddDisplacement ha hw, (norm_add_le _ _).trans ?_⟩
    have hv := powerExpansive hE hp hw
    calc
      _ ≤ C * ‖(v : H.E)‖ + ‖F.energy.power p v‖ := add_le_add_left hab _
      _ ≤ C * ‖F.energy.power p v‖ + ‖F.energy.power p v‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hv hC) _
      _ = _ := by ring
  · intro p hp
    obtain ⟨CN, hCN, hN⟩ := hn p hp
    obtain ⟨CE, hCE, hU⟩ := he p hp
    refine ⟨p, 1+CN+CE, hp, by positivity, fun v n e hnv hev => ?_⟩
    obtain ⟨a, ha, hab⟩ := hN v
    obtain ⟨b, hb, hbb⟩ := hU v
    have hv := (powerExpansive hE hp hev).trans (le_add_of_nonneg_left (norm_nonneg n))
    refine ⟨a+n, b+e, graphAddDisplacement ha hnv, graphAddDisplacement hb hev, ?_⟩
    calc
      _ ≤ (‖a‖ + ‖n‖) + (‖b‖ + ‖e‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (CN * ‖v‖ + ‖n‖) + (CE * ‖v‖ + ‖e‖) :=
        add_le_add (add_le_add_left hab _) (add_le_add_left hbb _)
      _ ≤ (CN * (‖n‖+‖e‖) + ‖n‖) + (CE * (‖n‖+‖e‖) + ‖e‖) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hv hCN) _)
          (add_le_add_left (mul_le_mul_of_nonneg_left hv hCE) _)
      _ = _ := by ring

private theorem hardShiftGatedFlow_numberDisplacement (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t p : ℝ) (hp : 0 ≤ p) :
    ∃ C ≥ (0 : ℝ), ∀ v : x.H.E,
      x.F.number.graphBound p ((hardShiftGatedFlow hB hsmall).run t v - v) (C * ‖v‖) := by
  let X := hardShiftGatedSkew (x := x) hB hsmall
  obtain ⟨Y, hY⟩ := exp_displacement_factor (t • X)
  obtain ⟨C, hC, hX⟩ := hardShiftGatedSkew_numberBound (x := x) hB hsmall p hp
  refine ⟨C * ‖t • Y‖, by positivity, fun v => ?_⟩
  obtain ⟨z, hz, hnorm⟩ := hX ((t • Y) v)
  refine ⟨z, ?_, hnorm.trans ?_⟩
  · rw [hardShiftGatedFlow_apply]
    have hv := DFunLike.congr_fun hY v
    rw [smul_mul_assoc, ← mul_smul_comm, mul_apply_eq_comp, sub_apply, one_apply_eq_self] at hv
    change Graph (x.F.number.power p) (X ((t • Y) v)) z at hz
    simpa only [X, hv] using hz
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_opNorm _ _) hC

/-- The actual Gaussian-gated hard-shift flow obeys the particle-law graph
controls on the full carrier, in both directions, at the same power order. -/
theorem hardShiftGatedFlow_graphs (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    let U := (hardShiftGatedFlow (x := x) hB hsmall).run 1
    GraphControl x.F.energy U ∧ GraphControl x.F.energy U.symm ∧
      DS.jointPowers x.F U ∧ DS.jointPowers x.F U.symm := by
  let F := hardShiftGatedFlow (x := x) hB hsmall
  have hk (t : ℝ) : GraphControl x.F.energy (F.run t) ∧ DS.jointPowers x.F (F.run t) :=
    graphControl_jointPowers_of_displacements _ (fockEnergy_nonnegative x.F)
      (hardShiftGatedFlow_numberDisplacement hB hsmall t)
      (fun p _ => lowerClock_displacement_energyBound hB.le (F.run t)
        (hardShiftGatedFlow_displacement_low hB hsmall t) p)
  have he : (F.run 1).symm = F.run (-1) := by
    ext v
    apply (F.run 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← F.group,
      show (1 : ℝ)+(-1) = 0 by norm_num, F.zero]
  change GraphControl x.F.energy (F.run 1) ∧ GraphControl x.F.energy (F.run 1).symm ∧
    DS.jointPowers x.F (F.run 1) ∧ DS.jointPowers x.F (F.run 1).symm
  rw [he]
  exact ⟨(hk 1).1, (hk (-1)).1, (hk 1).2, (hk (-1)).2⟩

end QG.Scalar.Scattering
