import QG.Scalar.Dynamics.Radiation.SoftModes.SoftColourSupport
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingClockSoftWeight

/-! A moving physical one-leg cap for the two colours of the first kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c}

private theorem softKick_cap_mono {d h : ℝ} {v : x.H.E}
    (hcap : RareReturnLegCap x d v) (hle : d ≤ h) : RareReturnLegCap x h v := by
  intro n
  exact (hcap n).mono fun _ hk ⟨i, hi⟩ => hk ⟨i, hle.trans_lt hi⟩

private theorem softKick_cap_iff (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {h : ℝ} {v : x.H.E} :
    RareReturnLegCap x (c.hbar*h) v ↔
      ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, h < ‖k i‖) → S.wave n v k = 0 := by
  unfold RareReturnLegCap
  rw [hF]
  simp only [mul_lt_mul_iff_right₀ c.quantum]
  rfl

/-- The forward cap and its inverse enlargement on any input with the
dressed one-leg ceiling. The rate is uniform over the incident dyad. -/
theorem softKick_support {N : ℕ} (C : WickVertexCubeFamily N) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), η < 1/2 ∧ ∃ loss > (0 : ℝ), loss < 1 ∧
      ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        let h := R*L^(-1+4*η)
        0 ≤ h ∧ h ≤ L^(-(1/16 : ℝ)) ∧
        (∀ u : x.H.E, RareReturnLegCap x (R*L^η/L) u →
          RareReturnLegCap x (L^(-(1/16 : ℝ))) u ∧ RareReturnLegCap x h (Z u)) ∧
        (∀ v : x.H.E, RareReturnLegCap x h v → RareReturnLegCap x (L^(-(1/16 : ℝ))) (Z.symm v)) ∧
        h^(3-loss) + L^(-(3 : ℝ)) ≤ 2*L^(-3+ε)*R^3 := by
  let η := min (1/100 : ℝ) (ε/24)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/100 := min_le_left _ _
  have hηε : η ≤ ε/24 := min_le_right _ _
  let q := 1-2*η-1/100
  have hq : 0 < q := by dsimp only [q]; linarith
  obtain ⟨a₀, hForward⟩ := eventually_atTop.mp
    (rareReturn_outgoing_colour_support C ramp windows hd S Z hZ hη (by linarith))
  have hInverse := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    (inverse_colour_support C ramp windows hd S Z hZ (κ := 1/2) (by norm_num) (by norm_num))
  refine ⟨η, hη, by linarith, η, hη, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hq).eventually_ge_atTop a₀,
    hInverse, (tendsto_rpow_atTop hη).eventually_ge_atTop c.hbar,
    (tendsto_rpow_neg_atTop hη).eventually_le_const c.quantum,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually_le_const c.quantum]
    with L hL hOnset hInverse hHbar hSmall hQuarter
  intro R hR hRup h
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  let a := L^(1-2*η)/R
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hL₀ _) hR₀
  have haOnset : a₀ ≤ a := hOnset.trans (by
    apply (le_div_iff₀ hR₀).mpr
    calc
      _ ≤ L^q * L^(1/100 : ℝ) := mul_le_mul_of_nonneg_left hRup (by positivity)
      _ = _ := by rw [← Real.rpow_add hL₀, show q + 1/100 = 1-2*η by dsimp only [q]; ring])
  have hLeg : R*L^η/L ≤ c.hbar*(1/a) := by
    rw [mul_one_div]
    apply (le_div_iff₀ ha).mpr
    calc
      _ = L^η * L^(1-2*η) / L := by dsimp only [a]; field_simp [hR₀.ne', hL₀.ne']
      _ = L^(η+(1-2*η)-1) := by rw [← Real.rpow_add hL₀, Real.rpow_sub hL₀, Real.rpow_one]
      _ = L^(-η) := by congr 1; ring
      _ ≤ _ := hSmall
  have hInput : R*L^η/L ≤ L^(-(1/16 : ℝ)) := by
    calc
      _ ≤ L^(1/100 : ℝ)*L^η/L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRup (by positivity)) hL₀.le
      _ = L^(1/100+η-1 : ℝ) := by rw [Real.rpow_sub hL₀, Real.rpow_one, Real.rpow_add hL₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hh : 0 ≤ h := mul_nonneg hR₀.le (Real.rpow_nonneg hL₀.le _)
  have hhQuarter : h ≤ L^(-(3/4 : ℝ)) := by
    calc
      _ ≤ L^(1/100 : ℝ)*L^(-1+4*η) := mul_le_mul_of_nonneg_right hRup (by positivity)
      _ = L^(1/100+(-1+4*η) : ℝ) := by rw [← Real.rpow_add hL₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hForwardCap : c.hbar*a^(-1+η) ≤ h := by
    have hExpand : a^(-1+η) = L^((1-2*η)*(-1+η))*R^(1-η) := by
      dsimp only [a]
      rw [Real.div_rpow (Real.rpow_nonneg hL₀.le _) hR₀.le, ← Real.rpow_mul hL₀.le,
        div_eq_mul_inv, ← Real.rpow_neg hR₀.le, show -(-1+η) = 1-η by ring]
    rw [hExpand, ← mul_assoc]
    calc
      _ ≤ (L^η * L^((1-2*η)*(-1+η)))*R^(1-η) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHbar (by positivity)) (by positivity)
      _ ≤ L^(-1+4*η)*R := by
        rw [← Real.rpow_add hL₀]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL (by nlinarith [sq_nonneg η]))
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hR (show 1-η ≤ 1 by linarith))
          (by positivity) (by positivity)
      _ = h := mul_comm _ _
  have hInverseIn : h ≤ c.hbar*(1/L^(1/2 : ℝ)) := by
    rw [mul_one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)).mpr
    calc
      _ ≤ L^(-(3/4 : ℝ))*L^(1/2 : ℝ) := mul_le_mul_of_nonneg_right hhQuarter (by positivity)
      _ = L^(-(1/4 : ℝ)) := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ _ := hQuarter
  have hInverseOut : c.hbar*(L^(1/2 : ℝ))^(-1+(1/2 : ℝ)) ≤ L^(-(1/16 : ℝ)) := by
    rw [← Real.rpow_mul hL₀.le, show (1/2 : ℝ)*(-1+1/2) = -(1/4) by norm_num]
    calc
      _ ≤ L^η*L^(-(1/4 : ℝ)) := mul_le_mul_of_nonneg_right hHbar (by positivity)
      _ ≤ _ := by rw [← Real.rpow_add hL₀]; exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hRate : h^(3-η) ≤ L^(-3+ε)*R^3 := by
    have hExp : (-1+4*η)*(3-η) ≤ -3+ε := by nlinarith [sq_nonneg η]
    have hRpow : R^(3-η) ≤ R^3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR (by push_cast; linarith)
    dsimp only [h]
    rw [Real.mul_rpow hR₀.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le, mul_comm]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL hExp) hRpow (by positivity) (by positivity)
  have hRate₀ : L^(-(3 : ℝ)) ≤ L^(-3+ε)*R^3 :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  refine ⟨hh, hhQuarter.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)), ?_, ?_, ?_⟩
  · intro u hu
    have hBase := (softKick_cap_iff S hF).mp (softKick_cap_mono hu hLeg)
    exact ⟨softKick_cap_mono hu hInput, softKick_cap_mono
      ((softKick_cap_iff S hF).mpr (hForward a haOnset u hBase)) hForwardCap⟩
  · intro v hv
    have hBase := (softKick_cap_iff S hF).mp (softKick_cap_mono hv hInverseIn)
    exact softKick_cap_mono ((softKick_cap_iff S hF).mpr (hInverse v hBase)) hInverseOut
  · exact (add_le_add hRate hRate₀).trans_eq (by ring)

/-- The first-kick input cap at any chosen positive exponent. -/
theorem softKick_firstKick_input (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ b : ℝ, ∀ w : x.H.E,
      x.F.energy.P (Iic (R*L^η)) w = w →
      RareReturnLegCap x (R*L^η/L) (rareReturnOutgoingFirstKickFrame A S f L b w) := by
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (c.hbar*(2*M))] with L hL hM
  intro R hR b w hw
  let u := rareReturnOutgoingFirstKickFrame A S f L b w
  have hRange := hM.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) hR)
  have hOrbit := rareReturn_outgoing_capped_first_kick_soft A S hF hf.1 hδ
    (hδ.trans hδM).le hL hRange hAnn b 0 hw
  have hZero : x.F.free 0 u = u := by
    change x.F.energy.bounded (forward c.hbar 0) u = u
    rw [forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  unfold RareReturnLegCap
  rw [hF]
  change ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, R*L^η/L < c.hbar*‖k i‖) →
    S.wave n u k = 0
  change ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, R*L^η/L < c.hbar*‖k i‖) →
    S.wave n (x.F.free 0 u) k = 0 at hOrbit
  rwa [hZero] at hOrbit

/-- The literal dressed first kick on a capped incident vector has the
moving cap for the two-colour free flight and its inverse. -/
theorem softKick_firstKick {N : ℕ} (C : WickVertexCubeFamily N) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (A : Shear c) {f : Amp} (hf : Annular f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), η < 1/2 ∧ ∃ loss > (0 : ℝ), loss < 1 ∧
      ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let u := rareReturnOutgoingFirstKickFrame A S f L b w
          ∃ h ≥ (0 : ℝ), h ≤ L^(-(1/16 : ℝ)) ∧
            RareReturnLegCap x (L^(-(1/16 : ℝ))) u ∧ RareReturnLegCap x h (Z u) ∧
            (∀ v : x.H.E, RareReturnLegCap x h v →
              RareReturnLegCap x (L^(-(1/16 : ℝ))) (Z.symm v)) ∧
            h^(3-loss) + L^(-(3 : ℝ)) ≤ 2*L^(-3+ε)*R^3 := by
  obtain ⟨η, hη, hη₁, loss, hLoss, hLoss₁, hSoft⟩ := softKick_support C ramp windows hd S hF Z hZ hε
  refine ⟨η, hη, hη₁, loss, hLoss, hLoss₁, ?_⟩
  filter_upwards [hSoft, softKick_firstKick_input A S hF hf hη] with L hSoft hInput
  intro R hR hRup b w hw u
  obtain ⟨hh, hhUpper, hForward, hInverse, hPrice⟩ := hSoft R hR hRup
  have hu : RareReturnLegCap x (R*L^η/L) u := hInput R hR b w hw
  obtain ⟨hu', hZu⟩ := hForward u hu
  exact ⟨_, hh, hhUpper, hu', hZu, hInverse, hPrice⟩

end QG.Scalar.Dynamics.Radiation
