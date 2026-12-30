import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCut

/-! The scheduled count floors at a fixed power-small square threshold. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {N : ℕ} {H : Hilbert}

theorem idealColourCut_floors_power (w : SplittingWindows N c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ n,
      L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1) ∨
      L^(-δ) < (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
  obtain ⟨A, hA, hRadius⟩ := idealColourCut_active_radius w
  let K := 7 + Real.log (4*A)
  have hK : 4 ≤ K := by
    dsimp only [K]
    linarith [Real.log_nonneg (show 1 ≤ 4*A by linarith)]
  have hLog := (isLittleO_log_rpow_atTop (show 0 < δ/6 by positivity)).bound zero_lt_one
  have hDecay : Tendsto (fun L : ℝ => (24^2*K^3)*L^(-(δ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < δ/2 by positivity)).const_mul (24^2*K^3)
  filter_upwards [eventually_ge_atTop (1:ℝ), hLog,
    hDecay.eventually_lt_const (sq_pos_of_pos c.quantum)] with L hL hLog hDecay n
  by_cases hE : L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1)
  · exact Or.inl hE
  refine Or.inr ?_
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hL₀ := zero_lt_one.trans_le hL
  have hr := idealColourCut_radius_one w n
  have hJ : 1 ≤ w.J n := by linarith [(w.stage n).1]
  have hℓ := (idealColourCut_stage w n).1
  have hℓJ : ℓ ≤ w.J n + 1 := by
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hJ),
      Real.log_le_sub_one_of_pos (show 0 < 1+Real.log (w.J n) by
        linarith [Real.log_nonneg hJ])]
  have hRad : 1+r ≤ (4*A)*L^4 := by
    refine (hRadius (sq_nonneg L) n (le_of_not_gt hE)).trans ?_
    have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
    calc
      _ ≤ A*(2*L^2)^2 := by gcongr; linarith
      _ = _ := by ring
  have hLogR := Real.log_le_log (show 0 < 1+r by linarith) hRad
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hLogR
  have hLogL : Real.log L ≤ L^(δ/6) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg (Real.rpow_nonneg hL₀.le _), one_mul] using hLog
  have hGrow : 1 ≤ L^(δ/6) := Real.one_le_rpow hL (by positivity)
  have hJLog : w.J n ≤ 1 + Real.log (1+r) := (w.stage n).2
  have hLogA : 0 ≤ Real.log (4*A) := Real.log_nonneg (by linarith)
  have hStage : w.J n + 1 ≤ K*L^(δ/6) := by
    calc
      _ ≤ 2 + Real.log (4*A) + 4*Real.log L := by linarith
      _ ≤ (2 + Real.log (4*A))*L^(δ/6) + 4*L^(δ/6) := by
        exact add_le_add (le_mul_of_one_le_right (by linarith) hGrow) (mul_le_mul_of_nonneg_left hLogL (by norm_num))
      _ ≤ _ := by dsimp only [K]; nlinarith
  have hJP : (w.J n)^(1/8 : ℝ) ≤ K*L^(δ/6) :=
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (1/8:ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hDenom : (w.J n)^(1/8 : ℝ) * (24*ℓ)^2 ≤ (24^2*K^3)*L^(δ/2) := by
    calc
      _ ≤ (K*L^(δ/6)) * (24*(K*L^(δ/6)))^2 :=
        mul_le_mul hJP
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hℓJ.trans hStage)
            (by norm_num)) 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [show (δ/2 : ℝ) = (δ/6)*3 by ring, Real.rpow_mul hL₀.le,
          show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        ring
  have hPos : 0 < (w.J n)^(1/8 : ℝ) * (24*ℓ)^2 := by positivity
  have hCount := (wickVertexDyadic_countFloors (j := w.J n) c.quantum.le
    (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hℓ)).2
  calc
    L^(-δ) < c.hbar^2 / ((w.J n)^(1/8 : ℝ) * (24*ℓ)^2) := by
      apply (lt_div_iff₀ hPos).mpr
      refine (mul_le_mul_of_nonneg_left hDenom (Real.rpow_nonneg hL₀.le _)).trans_lt ?_
      calc
        _ = (24^2*K^3)*L^(-(δ/2)) := by
          rw [mul_left_comm, ← Real.rpow_add hL₀, show -δ + δ/2 = -(δ/2) by ring]
        _ < _ := hDecay
    _ = c.hbar^2 * (w.J n)^(-1/8 : ℝ) / (24*ℓ)^2 := by
      rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg (zero_le_one.trans hJ),
        ← div_eq_mul_inv, div_div]
    _ ≤ _ := hCount

/-- The original reference rows agree with the installed prefix on the enlarged joint window. -/
theorem idealColourCut_installed_prefix_power
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H)
    (hRows : ∀ (i : Fin 2) (k n : ℕ), IdealColourCutRow P R ρ w S ((2*w.C₁+1)*((k : ℝ)+1))
      n (w.cap n) (w.F n) (U i k n)) :
    ∃ (V : ℕ → ℕ → Op H) (C : ℝ), 0 ≤ C ∧
      (∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
        IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V k n)) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ i M k,
        ‖(idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k).comp
          ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250) ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ L : ℝ in atTop, ∀ i M k v,
        (S.fock c.hbar).energy.P (Iic (L^2)) v = v →
        ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-δ))) v = v →
        idealColourFinitePrefix w S U i M k v = idealColourCutReferencePrefix w S V i M k v := by
  obtain ⟨V,C,hC,hV,hCap,_⟩ := idealColourCut_installed_prefix P R hρ hρ₀ hρ₁ w hw S U hRows
  refine ⟨V,C,hC,hV,hCap,?_⟩
  have hOne (n a : ℕ) (ha : (a : ℝ) < idealColourCutCount w n) : w.F n a = 1 := by
    have ha' : a < idealColourCutCount w n := Nat.cast_lt.mp ha
    have hm : 0 < idealColourCutCount w n := (Nat.zero_le a).trans_lt ha'
    rw [hw.value]
    exact (occupation_spec c hm a).2.1 ha'.le
  intro δ hδ
  filter_upwards [idealColourCut_floors_power w hδ] with L hFloor
  intro i M k v hE hSq
  let ev := ContinuousLinearMap.apply ℂ H.E v
  change ev (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, idealColourCutShell w S n (U i k n)) =
    ev (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, idealColourCutShell w S n (V k n))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun n _ => sub_eq_zero.mp ?_)
  let Δ := idealColourCutShell w S n (U i k n) - idealColourCutShell w S n (V k n)
  change Δ v = 0
  obtain ⟨hZE,hZSq⟩ := idealColourCut_shell_floors P R ρ w S hOne _ n (U i k n) (V k n)
    (hRows i k n) (hV k n)
  rcases hFloor n with h | h
  · have hz := wickVertexDyadic_zero_energy_window (S.fock c.hbar).energy Δ h hZE
    have hEval := congrArg (fun D : Op H => D v) hz
    change Δ ((S.fock c.hbar).energy.P (Iic (L^2)) v) = 0 at hEval
    rwa [hE] at hEval
  · let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := Sq.P (Iio (L^(-δ)))
    let J := Sq.P (Iio ((idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1)))
    have hQ : J.comp Q = Q := by
      change J * Q = Q
      rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio,
        inter_eq_right.mpr (Iio_subset_Iio h.le)]
    have hz : Δ.comp Q = 0 := by
      rw [← hQ, ← ContinuousLinearMap.comp_assoc, hZSq, ContinuousLinearMap.zero_comp]
    have hEval := congrArg (fun D : Op H => D v) hz
    change Δ (Q v) = 0 at hEval
    rwa [hSq] at hEval

end QG.Scalar.Dynamics.Radiation
