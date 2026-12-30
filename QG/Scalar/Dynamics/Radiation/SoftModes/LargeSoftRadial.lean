import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingMiddleFitPrice
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowerInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedLowerGain

/-! The radial time insertion on the joint one-leg and total-energy cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral Fields
open Canonical.RadialDelay (energy legEnergy)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private delay_stage_linear_bound from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softRadial_wave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v) :
    ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, h < c.hbar * ‖k i‖) → S.wave n v k = 0 := by
  unfold RareReturnLegCap at hv
  rwa [hF] at hv

/-- On the strict lower interval the physical one-leg cap pays the applied
energy defect directly at order zero. -/
theorem softRadial_lower (R : RadialProduct.Data pack collision f) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {loss : ℝ} (hloss : 0 < loss) (hloss' : loss < 1)
    (hGain : AppliedLowerGain R S loss 0 3) :
    ∃ K ≥ (0 : ℝ), ∀ {h : ℝ}, 0 ≤ h → ∀ {v y : x.H.E},
      RareReturnLegCap x h v → x.F.energy.P (Iio (c.mass * R.M.B)) v = v →
      Graph x.F.energy.operator v y →
      ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
        ‖e‖ ≤ K * h^(3-loss) * ‖v‖ := by
  obtain ⟨K,_,hK,_,_,hRaw⟩ := hGain
  refine ⟨K,hK,?_⟩
  intro h hh v y hSoft hLower hy
  have hEdge : 0 < c.mass * R.M.B := mul_pos (planck_pos c) R.M.low
  obtain ⟨z,hz,hzN⟩ := rareReturn_outgoing_clock_soft_weight S c.quantum.le hh
    (p := 3-loss) (by linarith) 3 (by norm_num; linarith) (softRadial_wave S hF hSoft)
  obtain ⟨a,ha,haN⟩ := hRaw hLower (i := 0) le_rfl (by simpa using hz)
  simp only [pow_zero, Complex.ofReal_one] at ha
  rw [graphUnique ha (graphOne x.F.energy _)] at haN
  obtain ⟨hY,hRadial,_⟩ := rareReturn_closing_radial_lower_column R hEdge hLower
  let T := coarseFreeEnergy x (c.mass * R.M.B / 32)
  let k := R.low.apply.symm (T (R.low.apply v)) - T v
  have hTransport : Transported (Witness.carriedPVM f.radial.symm x.F.energy).spectral
      x.F.energy f.radial := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried f.radial.symm x.F.energy)
  have hGraph := (transportGraph hTransport freqMeas _ _).mp hRadial
  change Graph x.F.energy.operator (f.radial v) (f.radial (T v + k)) at hGraph
  rw [map_add, graphUnique hY hy] at hGraph
  change ‖k‖ ≤ K * ‖z‖ at haN
  refine ⟨f.radial k,hGraph,?_⟩
  rw [f.radial.norm_map, mul_assoc]
  exact haN.trans (mul_le_mul_of_nonneg_left hzN hK)

set_option maxHeartbeats 1800000 in
/-- On the closed upper interval one-leg softness eliminates the fitted source.
The inverse occupation estimate pays the entire insertion at any prescribed
inverse dilation order. -/
theorem softRadial_upper (R : RadialProduct.Data pack collision f) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hRadial : GraphControl x.F.energy f.radial)
    (hGain : RareReturnUpperInsertionGain R S) (j : ℕ) :
    ∃ δ > (0 : ℝ), δ ≤ 1/128 ∧ ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v y : x.H.E},
        RareReturnLegCap x h v → boundedEnergy x (c.mass * L^δ) v →
        x.F.energy.P (Ici (c.mass * R.M.B)) v = v →
        Graph x.F.energy.operator v y →
        ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
          ‖e‖ ≤ K * L^(-(j : ℝ)) * ‖v‖ := by
  let m := 16 * (j+1)
  obtain ⟨Q,_,k,A,hA,Kfit,_,hMiddle⟩ :=
    rareReturn_outgoing_middle_radial_of_fit_price R S hF hRadial hGain m
  let δ : ℝ := 1/(128+(k : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδup : δ ≤ 1/128 := by
    dsimp only [δ]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  obtain ⟨D,hD,hStage⟩ := delay_stage_linear_bound R.d.windows
  let a₀ := 2/R.V.blocks.a
  have ha₀ : 0 ≤ a₀ := div_nonneg (by norm_num) R.upper.fit.region.a_pos.le
  let G := 2*D*(1+a₀)*a₀
  have hG : 0 ≤ G := by dsimp only [G]; positivity [zero_le_one.trans hD]
  let d := (c.mass * R.M.B)/2
  have hMass := planck_pos c
  have hd : 0 < d := div_pos (mul_pos hMass R.M.low) (by norm_num)
  let K := A*(d⁻¹)^m
  refine ⟨δ,hδ,hδup,K,by dsimp only [K]; positivity,?_⟩
  have hDecay : Tendsto (fun L : ℝ => L^(-(1/32 : ℝ))/c.mass) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/32)).div_const c.mass
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (hDecay.const_mul 8).eventually_lt_const (by simpa using R.M.low),
    (hDecay.const_mul G).eventually_lt_const (show G*0 < (1 : ℝ) by simp)] with
    L hL hFloor hGuard
  intro h hh hSoftL v y hSoft hCap hHigh hy
  let E := x.F.energy
  let a := L^δ
  let I := Icc (c.mass * R.M.B) (c.mass * a)
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 1 ≤ a := Real.one_le_rpow hL hδ.le
  have hPrice : a^2 * (h/c.mass) ≤ L^(-(1/32 : ℝ))/c.mass := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hMass.le
    calc
      a^2*h ≤ a^2*L^(-(1/16 : ℝ)) := mul_le_mul_of_nonneg_left hSoftL (sq_nonneg _)
      _ = L^(δ*2-1/16) := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀, sub_eq_add_neg]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hBase : h/c.mass ≤ a^2*(h/c.mass) :=
    le_mul_of_one_le_left (div_nonneg hh hMass.le) (one_le_pow₀ ha)
  have hReserve : 8*(h/c.mass) < R.M.B :=
    (mul_le_mul_of_nonneg_left (hBase.trans hPrice) (by norm_num)).trans_lt hFloor
  have hGuard' : 2*(R.d.windows.stage (2*a/R.V.blocks.a) : ℝ)*
      (2*a/R.V.blocks.a)*(h/c.mass) ≤ 1 := by
    rw [show 2*a/R.V.blocks.a = a₀*a by dsimp only [a₀]; ring]
    have hStage' := (hStage (a₀*a) (mul_nonneg ha₀ (zero_le_one.trans ha))).trans
      (show D*(1+a₀*a) ≤ D*((1+a₀)*a) by gcongr; linarith)
    calc
      _ ≤ 2*(D*((1+a₀)*a))*(a₀*a)*(h/c.mass) := by gcongr
      _ = G * (a^2*(h/c.mass)) := by dsimp only [G]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPrice hG).trans hGuard.le
  have hMid : E.P I v = v := by
    have hEq : E.P (Ici (c.mass * R.M.B)) * E.P (Iic (c.mass*a)) = E.P I := by
      rw [← E.inter _ _ measurableSet_Ici measurableSet_Iic]
      rfl
    rw [← hEq, mul_apply_eq_comp, hCap, hHigh]
  have hSupport : ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      8*(h/c.mass) < energy c k ∧ energy c k ≤ a ∧ ∀ i, legEnergy c (k i) ≤ h/c.mass := by
    intro n
    have hw := energy_wave x (show MeasurableSet I from measurableSet_Icc) n v
    rw [hMid,hF] at hw
    filter_upwards [hw,softRadial_wave S hF hSoft n] with p hp hs hne
    have hI : (freeTotal c.hbar p).1 ∈ I := by
      by_contra hOut
      rw [ite_eq_right hOut] at hp
      exact hne hp
    refine ⟨hReserve.trans_le ((le_div_iff₀ hMass).mpr (by simpa only [mul_comm] using hI.1)),
      (div_le_iff₀ hMass).mpr (by simpa only [mul_comm] using hI.2), fun i => ?_⟩
    apply div_le_div_of_nonneg_right _ hMass.le
    by_contra! hBad
    exact hne (hs ⟨i,hBad⟩)
  have hX := (rareReturn_outgoing_high_fit_fixes R.upper.fit S hF (div_nonneg hh hMass.le)
    hGuard' hSupport).1
  have hFit : R.upper.fit.X (x.F.number.P (Ioi (max 3 (Q^2*a^4))) v) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,
      show R.upper.fit.X ∘L x.F.number.P (Ioi (max 3 (Q^2*a^4))) =
        x.F.number.P (Ioi (max 3 (Q^2*a^4))) ∘L R.upper.fit.X from
          (rareReturn_outgoing_fit_commutes_count R.upper.fit measurableSet_Ioi).eq,
      ContinuousLinearMap.comp_apply, hX, map_zero]
  have hAbove : E.P (Ioi d) v = v := by
    have hSub : Ici (c.mass * R.M.B) ⊆ Ioi d := fun _ he =>
      (show d < c.mass*R.M.B by dsimp only [d]; linarith [mul_pos hMass R.M.low]).trans_le he
    calc
      E.P (Ioi d) v = E.P (Ioi d) (E.P (Ici (c.mass * R.M.B)) v) :=
        congrArg (E.P (Ioi d)) hHigh.symm
      _ = E.P (Ici (c.mass * R.M.B)) v := by
        change (E.P (Ioi d) * E.P (Ici (c.mass * R.M.B))) v = _
        rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ici,inter_eq_right.mpr hSub]
      _ = v := hHigh
  have hInv := rareReturn_outgoing_high_inverse_number S c.quantum.le hh hd m
    (softRadial_wave S hF hSoft)
  change ‖closingInverseNumber S c.hbar m ((S.fock c.hbar).energy.P (Ioi d) v)‖ ≤
    (h/d)^m * ‖(S.fock c.hbar).energy.P (Ioi d) v‖ at hInv
  rw [← hF,hAbove] at hInv
  have hInvPrice : ‖closingInverseNumber S c.hbar m v‖ ≤ (d⁻¹)^m*L^(-(j : ℝ)-1)*‖v‖ := by
    refine hInv.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hh hd.le) (div_le_div_of_nonneg_right hSoftL hd.le) m)
      (norm_nonneg _)).trans_eq ?_)
    rw [div_eq_mul_inv (L^(-(1/16 : ℝ))) d, mul_pow,
      ← Real.rpow_natCast (L^(-(1/16 : ℝ))) m, ← Real.rpow_mul hL₀.le]
    rw [show -(1/16 : ℝ)*(m : ℝ) = -(j : ℝ)-1 by dsimp only [m]; push_cast; ring]
    ring
  have haPow : a^k ≤ L := by
    dsimp only [a]
    rw [← Real.rpow_natCast,← Real.rpow_mul hL₀.le]
    conv_rhs => rw [← Real.rpow_one L]
    apply Real.rpow_le_rpow_of_exponent_le hL
    dsimp only [δ]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨e,he,heN⟩ := hMiddle ha hMid hy
  rw [hFit,norm_zero,mul_zero,add_zero] at heN
  refine ⟨e,he,heN.trans ?_⟩
  calc
    _ ≤ (A*L) * ((d⁻¹)^m*L^(-(j : ℝ)-1)*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left haPow hA) hInvPrice (norm_nonneg _) (by positivity)
    _ = K * L^(-(j : ℝ)) * ‖v‖ := by
      have hPow : L * L^(-(j : ℝ)-1) = L^(-(j : ℝ)) := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀,show 1 + (-(j : ℝ)-1) = -(j : ℝ) by ring]
      dsimp only [K]
      calc
        _ = A*(d⁻¹)^m*(L * L^(-(j : ℝ)-1))*‖v‖ := by ring
        _ = _ := by rw [hPow]

/-- The radial energy graph on the physical soft cap combines the lower
one-leg gain and the arbitrary inverse scale upper estimate. -/
theorem softRadial_energy (R : RadialProduct.Data pack collision f) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hRadial : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) (j : ℕ) {loss : ℝ}
    (hloss : 0 < loss) (hloss' : loss < 1) :
    ∃ δ > (0 : ℝ), δ ≤ 1/128 ∧ ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v y : x.H.E},
        RareReturnLegCap x h v → boundedEnergy x (c.mass * L^δ) v →
        Graph x.F.energy.operator v y →
        ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
          ‖e‖ ≤ K * (h^(3-loss) + L^(-(j : ℝ))) * ‖v‖ := by
  obtain ⟨A,hA,hLow⟩ := softRadial_lower R S hF hloss hloss' (hLower loss hloss hloss' 3)
  obtain ⟨δ,hδ,hδup,B,hB,hHigh⟩ := softRadial_upper R S hF hRadial hUpper j
  refine ⟨δ,hδ,hδup,max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [hHigh,eventually_ge_atTop (1 : ℝ)] with L hHigh hL
  intro h hh hSoftL v y hSoft hCap hy
  let E := x.F.energy
  let d := c.mass * R.M.B
  let lo := E.P (Iio d)
  let hi := E.P (Ici d)
  have hLo : lo (lo v) = lo v := by
    change (E.P (Iio d) * E.P (Iio d)) v = _
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio,inter_self]
  have hHi : hi (hi v) = hi v := by
    change (E.P (Ici d) * E.P (Ici d)) v = _
    rw [← E.inter _ _ measurableSet_Ici measurableSet_Ici,inter_self]
  have hCapHi : boundedEnergy x (c.mass * L^δ) (hi v) := by
    change (E.P (Iic (c.mass*L^δ)) * hi) v = _
    have hComm : E.P (Iic (c.mass*L^δ)) * hi = hi * E.P (Iic (c.mass*L^δ)) := by
      dsimp only [hi]
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Ici,
        ← E.inter _ _ measurableSet_Ici measurableSet_Iic,inter_comm]
    rw [hComm,mul_apply_eq_comp,hCap]
  obtain ⟨e₀,he₀,hN₀⟩ := hLow hh (hSoft.projection measurableSet_Iio) hLo
    (projectionGraph measurableSet_Iio freqMeas hy)
  obtain ⟨e₁,he₁,hN₁⟩ := hHigh h hh hSoftL (hSoft.projection measurableSet_Ici) hCapHi hHi
    (projectionGraph measurableSet_Ici freqMeas hy)
  have hSplit (w : x.H.E) : lo w + hi w = w := by
    simpa only [lo,hi,compl_Iio] using response_projection_complement
      (Iio d) measurableSet_Iio w
  have hGraph := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp he₀) (graphMem.mp he₁))
  change Graph E.operator (f.radial (lo v) + f.radial (hi v))
    (f.radial (lo y) + e₀ + (f.radial (hi y) + e₁)) at hGraph
  rw [← map_add,hSplit,show f.radial (lo y) + e₀ + (f.radial (hi y) + e₁) =
    (f.radial (lo y) + f.radial (hi y)) + (e₀+e₁) by abel, ← map_add,hSplit] at hGraph
  refine ⟨e₀+e₁,hGraph,(norm_add_le _ _).trans ?_⟩
  have hLoN : ‖lo v‖ ≤ ‖v‖ := response_projection_contract E measurableSet_Iio v
  have hHiN : ‖hi v‖ ≤ ‖v‖ := response_projection_contract E measurableSet_Ici v
  calc
    _ ≤ (max A B * h^(3-loss))*‖v‖ + (max A B * L^(-(j : ℝ)))*‖v‖ :=
      add_le_add
        (hN₀.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hh _)) hLoN (norm_nonneg _) (by positivity)))
        (hN₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (zero_le_one.trans hL) _)) hHiN (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
