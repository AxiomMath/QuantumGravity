import QG.Scalar.Laboratory.NewtonCellPhase
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialOpening

/-! The cubic spatial phase bound and its rest-vacuum entrance graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Boson QG.Spectral
open private forward_difference_le forward_difference_le_two bounded_phase_difference
  from QG.Scalar.Laboratory.NewtonCellPhase
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 1500000 in
/-- The true low-energy projection and cubic spatial graph control the
free-to-fitted phase difference through the common upper-clock cells. -/
theorem newton_rest_phase (R : Canonical.RadialProduct.Data pack collision F) :
    ∃ K ≥ (0 : ℝ), ∃ r₀ ≥ (1 : ℝ), ∀ {r : ℝ}, r₀ ≤ r → ∀ (τ : ℝ) (v k : x.H.E),
      Graph (x.F.charge.mult fun p => (‖p.2‖ : ℂ)^3) v k →
      let U := R.pulse.apply.symm.trans F.radial
      let Y := R.upper.fit.flat
      ‖x.F.free τ (U v) - U (Y.bounded (fun p => forward c.hbar τ p.1) v)‖ ≤
        K * (|τ| / r^8 * ‖v‖ + ‖x.F.energy.P (Set.Iic r) (U v)‖ + ‖k‖ / r^3) := by
  let C := newtonCellEnergy c R.M
  have hC : Measurable C := measurable_newtonCellEnergy _ _
  obtain ⟨D, hD, hWidth₀⟩ := newtonCellEnergy_width c R.M 0
  obtain ⟨B, hB, hWidth₈⟩ := newtonCellEnergy_width c R.M 8
  let A : ℝ := 4^8 * B / c.hbar
  have hA : 0 ≤ A := by dsimp [A]; positivity [c.quantum]
  refine ⟨2*A+128, by positivity, max 1 (4*D), le_max_left _ _, ?_⟩
  intro r hr τ v k hk U Y
  let E := x.F.energy
  let t := newtonTrialEnergy
  have ht : Measurable t := measurable_newtonTrialEnergy
  have ht₀ (p : Four) : 0 ≤ t p := (norm_nonneg p.2).trans (le_max_right _ _)
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hDcut : 4*D ≤ r := (le_max_right _ _).trans hr
  let s : Set ℂ := {z | ‖z‖ ≤ r/2}
  have hs : MeasurableSet s := measurableSet_le continuous_norm.measurable measurable_const
  let low (z : ℂ) : ℝ := if z ∈ s then 1 else 0
  have hLow (z : ℂ) : (low z : ℂ) = ind s z := by
    by_cases hz : z ∈ s <;> simp [low, ind, hz]
  have hLow₀ (z : ℂ) : 0 ≤ low z := by
    by_cases hz : z ∈ s <;> simp [low, hz]
  have hRound (e : ℝ) (he : 0 ≤ e) : |e - ‖C e‖| ≤ D := by
    have h := abs_norm_sub_norm_le (e : ℂ) (C e)
    rw [Complex.norm_real, Real.norm_of_nonneg he] at h
    exact h.trans (by simpa only [C, pow_zero, one_mul] using hWidth₀ e he)
  have hLowTrue (e : ℝ) (he : 0 ≤ e) (heC : C e ∈ s) : e ≤ r := by
    change ‖C e‖ ≤ r/2 at heC
    linarith [(abs_le.mp (hRound e he)).2]
  have hHigh (e : ℝ) (he : 0 ≤ e) (heC : C e ∉ s) : r/4 ≤ e := by
    have h : r/2 < ‖C e‖ := lt_of_not_ge heC
    linarith [(abs_le.mp (hRound e he)).1]
  let a : ℝ := A * (|τ| / r^8)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let phase := forward c.hbar τ
  let ψ (z : ℂ) := phase z.re
  have hphase : IsBoundedBorel phase := forwardBB _ _
  have hψ : IsBoundedBorel ψ := bb_comp (f := phase) hphase Complex.continuous_re.measurable
  have hFast (e : ℝ) (he : 0 ≤ e) (heC : C e ∉ s) :
      ‖phase e - ψ (C e)‖ ≤ a := by
    have hPow : (r/4)^8 ≤ (1+e)^8 := pow_le_pow_left₀ (by positivity)
      (by linarith [hHigh e he heC]) 8
    have hWidth : ‖(e : ℂ) - C e‖ ≤ B / (r/4)^8 := by
      apply (le_div_iff₀ (by positivity : 0 < (r/4)^8)).2
      calc
        _ ≤ ‖(e : ℂ) - C e‖ * (1+e)^8 :=
          mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
        _ ≤ B := by simpa only [mul_comm, C] using hWidth₈ e he
    calc
      _ ≤ (|τ| / c.hbar) * ‖(e : ℂ) - C e‖ := forward_difference_le _ _ _
      _ ≤ (|τ| / c.hbar) * (B / (r/4)^8) :=
        mul_le_mul_of_nonneg_left hWidth (by positivity [c.quantum])
      _ = a := by dsimp only [a, A]; field_simp [hr₀.ne', c.quantum.ne']
  let m (p : Four) : ℂ := (‖p.2‖ : ℂ)^3
  have hm₀ : Measurable (fun q : Space3 => (‖q‖ : ℂ)^3) := by fun_prop
  have hm : Measurable m := hm₀.comp measurable_snd
  have hkY : Graph (Y.mult m) v k := (newton_fitted_spatial_graph R.upper.fit hm₀ v k).mpr hk
  have hTrueScalar (e : ℝ) (he : 0 ≤ e) :
      ‖phase e - ψ (C e)‖ ≤ a + 2 * low (C e) := by
    by_cases heC : C e ∈ s
    · exact (forward_difference_le_two _ _ _ _).trans (by simp [low, heC]; linarith)
    · simpa only [low, ite_eq_right heC, mul_zero, add_zero] using hFast e he heC
  have hTrialScalar (p : Four) :
      ‖phase p.1 - ψ (C (t p))‖ ≤ a + 2 * low (C (t p)) + (128/r^3) * ‖p.2‖^3 := by
    have hSpatial₀ : 0 ≤ (128/r^3) * ‖p.2‖^3 := by positivity
    by_cases hSmall : C (t p) ∈ s
    · exact (forward_difference_le_two _ _ _ _).trans (by simp [low, hSmall]; linarith)
    · by_cases hp : ‖p.2‖ ≤ p.1
      · have he : t p = p.1 := max_eq_left hp
        rw [← he]
        exact (hFast (t p) (ht₀ p) hSmall).trans
          (by simp only [low, ite_eq_right hSmall, mul_zero, add_zero]; linarith)
      · have he : t p = ‖p.2‖ := max_eq_right (le_of_not_ge hp)
        have hp' : r/4 ≤ ‖p.2‖ := he ▸ hHigh (t p) (ht₀ p) hSmall
        have hPow : (r/4)^3 ≤ ‖p.2‖^3 := pow_le_pow_left₀ (by positivity) hp' 3
        have hWide : 2 ≤ (128/r^3) * ‖p.2‖^3 := by
          calc
            2 = (128/r^3) * (r/4)^3 := by
              field_simp [hr₀.ne']
              ring
            _ ≤ (128/r^3) * ‖p.2‖^3 := mul_le_mul_of_nonneg_left hPow (by positivity)
        exact (forward_difference_le_two _ _ _ _).trans
          (by simp only [low, ite_eq_right hSmall, mul_zero, add_zero]; linarith)
  let lE := ind s ∘ C
  let lY := ind s ∘ C ∘ t
  have hlE : Measurable lE := (indBB hs).1.comp hC
  have hlY : Measurable lY := hlE.comp ht
  have hER : Graph (E.mult (ind (Iic r))) (U v) (E.P (Iic r) (U v)) := by
    rw [← boundedInd E measurableSet_Iic]
    exact graphBounded E (indBB measurableSet_Iic) (U v)
  obtain ⟨u, hu, huN⟩ := graphOfDomination hlE (indBB measurableSet_Iic).1 hER zero_le_one
    ((positiveAE (fockEnergy_nonnegative x.F) (U v)).mono fun e he => by
      by_cases heC : C e ∈ s
      · have heR : e ∈ Iic r := hLowTrue e he heC
        simp [lE, ind, heC, heR]
      · simp [lE, ind, heC])
  let uY := U.symm u
  have huY : Graph (Y.mult lY) v uY := by
    apply (newton_cell_graph R (indBB hs).1 v uY).mpr
    change Graph (E.mult lE) (U v) (U (U.symm u))
    rwa [U.apply_symm_apply]
  have hVec : ‖uY‖ = ‖u‖ := U.symm.norm_map _
  let bE : ℝ → ℂ := (fun _ => (a : ℂ)) + (2 : ℂ) • lE
  let bY : Four → ℂ := (fun _ => (a : ℂ)) + (2 : ℂ) • lY + ((128/r^3 : ℝ) : ℂ) • m
  have hbE : Measurable bE := measurable_const.add (hlE.const_smul _)
  have hbY : Measurable bY := (measurable_const.add (hlY.const_smul _)).add (hm.const_smul _)
  have hBudgetE : Graph (E.mult bE) (U v) ((a : ℂ) • U v + (2 : ℂ) • u) :=
    graphAdd measurable_const (hlE.const_smul _) (graphConst E (U v) a) (graphSmul hlE hu 2)
  have hBudgetY : Graph (Y.mult bY) v ((a : ℂ) • v + (2 : ℂ) • uY + ((128/r^3 : ℝ) : ℂ) • k) :=
    graphAdd (measurable_const.add (hlY.const_smul _)) (hm.const_smul _)
      (graphAdd measurable_const (hlY.const_smul _) (graphConst Y v a) (graphSmul hlY huY 2))
      (graphSmul hm hkY _)
  have hBudgetE_norm (e : ℝ) : ‖bE e‖ = a + 2 * low (C e) := by
    change ‖(a : ℂ) + (2 : ℂ) * ind s (C e)‖ = _
    rw [← hLow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity [hLow₀ (C e)])]
  have hBudgetY_norm (p : Four) : ‖bY p‖ = a + 2 * low (C (t p)) + (128/r^3) * ‖p.2‖^3 := by
    change ‖(a : ℂ) + (2 : ℂ) * ind s (C (t p)) + ((128/r^3 : ℝ) : ℂ) * (‖p.2‖ : ℂ)^3‖ = _
    rw [← hLow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [hLow₀ (C (t p))])]
  have hTrue := bounded_phase_difference E hphase (bb_comp hψ hC) hbE hBudgetE
    ((positiveAE (fockEnergy_nonnegative x.F) (U v)).mono fun e he => by
      rw [hBudgetE_norm]; exact hTrueScalar e he)
  have hTrial := bounded_phase_difference Y (bb_comp hphase measurable_fst)
    (bb_comp hψ (hC.comp ht)) hbY hBudgetY (Eventually.of_forall fun p => by
      rw [hBudgetY_norm]; exact hTrialScalar p)
  have hCommon : U (Y.bounded (ψ ∘ C ∘ t) v) = E.bounded (ψ ∘ C) (U v) :=
    graphUnique ((newton_cell_graph R hψ.1 _ _).mp (graphBounded Y (bb_comp hψ (hC.comp ht)) v))
      (graphBounded E (bb_comp hψ hC) (U v))
  have hTrueNorm : ‖(a : ℂ) • U v + (2 : ℂ) • u‖ ≤ a * ‖v‖ + 2 * ‖u‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_ofNat, U.norm_map]
    exact le_rfl
  have hTrialNorm : ‖(a : ℂ) • v + (2 : ℂ) • uY + ((128/r^3 : ℝ) : ℂ) • k‖ ≤
      a * ‖v‖ + 2 * ‖u‖ + (128/r^3) * ‖k‖ := by
    apply (norm_add_le _ _).trans
    apply add_le_add (norm_add_le _ _ |>.trans ?_) ?_
    · simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_ofNat, hVec]
      exact le_rfl
    · simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 128/r^3)]
      exact le_rfl
  change ‖E.bounded phase (U v) - U (Y.bounded (phase ∘ Prod.fst) v)‖ ≤ _
  calc
    _ ≤ ‖E.bounded phase (U v) - E.bounded (ψ ∘ C) (U v)‖ +
        ‖E.bounded (ψ ∘ C) (U v) - U (Y.bounded (phase ∘ Prod.fst) v)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (a * ‖v‖ + 2 * ‖u‖) +
        (a * ‖v‖ + 2 * ‖u‖ + (128/r^3) * ‖k‖) := by
      refine add_le_add (hTrue.trans hTrueNorm) ?_
      rw [← hCommon, ← map_sub, U.norm_map,
        norm_sub_rev (Y.bounded (ψ ∘ C ∘ t) v)]
      exact hTrial.trans hTrialNorm
    _ ≤ _ := by
      simp only [one_mul] at huN
      have hP : 0 ≤ ‖E.P (Iic r) (U v)‖ := norm_nonneg _
      have hR : 0 ≤ ‖k‖ / r^3 := by positivity
      have hT : 0 ≤ |τ| / r^8 * ‖v‖ := by positivity
      calc
        _ = 2*A * (|τ| / r^8 * ‖v‖) + 4 * ‖u‖ + 128 * (‖k‖ / r^3) := by
          dsimp only [a]
          ring
        _ ≤ 2*A * (|τ| / r^8 * ‖v‖) + 4 * ‖E.P (Iic r) (U v)‖ + 128 * (‖k‖ / r^3) :=
          add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left huN (by norm_num : (0 : ℝ) ≤ 4))) le_rfl
        _ ≤ _ := by
          rw [mul_add, mul_add]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hT)
              (mul_le_mul_of_nonneg_right (by linarith) hP))
            (mul_le_mul_of_nonneg_right (by linarith) hR)

set_option maxHeartbeats 900000 in
/-- At zero chart momentum the pulsed vacuum entry has a cubic spatial
graph of norm at most L^(1/16) for all sufficiently large L. -/
theorem newton_rest_spatial_cube (R : Canonical.RadialProduct.Data pack collision F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hFree : x.F = S.fock c.hbar)
    {z : Label} (hp : momentum3 z = 0) :
    ∀ᶠ L : ℝ in atTop, ∃ k,
      Graph (x.F.charge.mult fun p => (‖p.2‖ : ℂ)^3)
        (R.pulse.apply (newtonParticleEntry F A S B L z S.vac)) k ∧
      ‖k‖ ≤ L^(1/16 : ℝ) := by
  obtain ⟨C, _, hSpatial⟩ :=
    newton_spatial_opening R A S hFree {z} isCompact_singleton 3
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/32 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop C,
    newton_initial_residual_graph A S B {z} isCompact_singleton 3 (1/32) (by norm_num)]
    with L hLarge hCL hResidual
  have hL : 0 < L := zero_lt_one.trans_le hLarge
  let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1/c.hbar)
  obtain ⟨w, hw, hwN⟩ := hResidual hL z rfl S.vac S.vac
    (relativeEntry_vacuum_joint_graph S c.hbar _)
  rw [S.vac_norm, mul_one] at hwN
  obtain ⟨s, hs, hsN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 3) hw).2
  obtain ⟨k, hk, hkN⟩ := hSpatial hLarge hL z rfl (Q S.vac) s hs
  simp only [hp, smul_zero, sub_zero] at hk
  obtain ⟨ζ, hζ, hFrame⟩ := newton_particle_entry_frame F A S B z hL
  have hPulse : R.pulse.apply (newtonParticleEntry F A S B L z S.vac) =
      ζ • R.pulse.apply (U (Q S.vac)) := by
    rw [hFrame, map_smul]
    rfl
  refine ⟨ζ • k, ?_, ?_⟩
  · rw [hPulse]
    exact graphMem.mpr
      ((x.F.charge.mult fun p => (‖p.2‖ : ℂ)^3).graph.smul_mem ζ (graphMem.mp hk))
  · rw [norm_smul, hζ, one_mul]
    calc
      ‖k‖ ≤ C * ‖s‖ := hkN
      _ ≤ L^(1/32 : ℝ) * L^(1/32 : ℝ) :=
        mul_le_mul hCL (hsN.trans hwN) (norm_nonneg _) (by positivity)
      _ = L^(1/16 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
