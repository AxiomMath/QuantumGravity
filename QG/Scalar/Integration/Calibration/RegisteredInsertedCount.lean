import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Geometry.CalibrationNative.NativeCountCutoff
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Spectral.Core

/-! The native count plateau after one ordinary Stone insertion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Removal
open QG.Scalar.Fields
open QG.Scalar.Geometry.NativeCountCutoff QG.Scalar.Geometry.NativeCountLaw
  QG.Scalar.Geometry.NativePoissonTail QG.Canonical.BH.FractionSymbol

set_option autoImplicit false

private theorem normal_eq_zero_of_count_support {H : Hilbert} (S : Sectors H)
    {d e : ℕ} (hd : d ≤ 1) (K : Modes d × Modes e → ℂ) (a : ℝ) (v w : H.E)
    (hv : ∀ k : ℕ, (k : ℝ) ≤ a → S.wave k v =ᵐ[volume] 0)
    (hw : ∀ k : ℕ, a - 1 < (k : ℝ) → S.wave k w =ᵐ[volume] 0) :
    Removal.normal S K v w = 0 := by
  unfold Removal.normal
  refine (tsum_congr fun n => ?_).trans (tsum_zero : (∑' _ : ℕ, (0 : ℂ)) = 0)
  rw [← integral_zero]
  apply integral_congr_ae
  by_cases hn : ((d + n : ℕ) : ℝ) ≤ a
  · have h := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (ae_join (d := d) (n := n) (hv (d + n) hn))
    filter_upwards [h] with p hp
    simp [entry, Removal.raw, hp]
  · have hne : a - 1 < ((e + n : ℕ) : ℝ) := by
      push_cast at hn ⊢
      have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      linarith [Nat.cast_nonneg (α := ℝ) e]
    have h := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (ae_join (d := e) (n := n) (hw (e + n) hne))
    filter_upwards [h] with p hp
    simp [entry, Removal.raw, hp]

private theorem ordinary_normal_forms {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight (m + 1)) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • g))) :
    ∃ (Kcreate : Modes 1 × Modes 0 → ℂ) (Kannihilate : Modes 0 × Modes 1 → ℂ),
      ∀ {u y z : H.E}, Graph ((S.fock h).energy.power 1) u z →
        Graph X.operator u y → ∀ v, ⟪v, y⟫_ℂ =
          -Complex.I * Removal.normal S Kcreate v u + Complex.I * Removal.normal S Kannihilate v u := by
  let E := (S.fock h).energy
  let G := graphInverse E
  have hE := S.energyScale hh
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨_, _, hKernels⟩ := normal_bounds S hh hs G (graphInverse_self hE.nonnegative) hWaves m
  obtain ⟨_, _, hSymbols⟩ := linear_symbols (m + 1)
  obtain ⟨Kcreate, Kannihilate, hCreate, hAnnihilate, hSymbol⟩ := hSymbols g hg hw
  obtain ⟨Tcreate, _, _, _, _, _, hTcreate, _, _⟩ := hKernels (by decide : 1 + 0 ≤ 2) Kcreate hCreate.2.1
  obtain ⟨Tannihilate, _, _, _, _, _, hTannihilate, _, _⟩ := hKernels (by decide : 0 + 1 ≤ 2) Kannihilate hAnnihilate.2.1
  obtain ⟨_, _, hPrice⟩ := ordinary_linear_energy_graph S hh m
  obtain ⟨T, _, _, _, _, _, hT, _, _⟩ := hPrice hg hw hX
  have hExact : T = (-Complex.I) • Tcreate + Complex.I • Tannihilate := by
    apply coherent_ext hh hE.nonnegative (hE.core zero_le_one)
    intro a b z hz
    obtain ⟨y, hy, hPair⟩ := ordinary_graph S hg (config_valid b) hX
    have hEq := graphUnique (hT z) (hz.symm ▸ hy)
    change G 1 z = S.expVec (configuration b) at hz
    rw [hEq, hPair (config_valid a)]
    simp only [add_apply, smul_apply, inner_add_right,
      inner_smul_right, hTcreate, hTannihilate, hz]
    rw [normal_coherent S hCreate.1 (config_valid a) (config_valid b),
      normal_coherent S hAnnihilate.1 (config_valid a) (config_valid b)]
    change _ = -Complex.I * (symbol Kcreate (configuration a) (configuration b) *
        Complex.exp (pairAmp (configuration a) (configuration b))) +
      Complex.I * (symbol Kannihilate (configuration a) (configuration b) *
        Complex.exp (pairAmp (configuration a) (configuration b)))
    obtain ⟨hp, hm⟩ := hSymbol _ _ (config_valid a) (config_valid b)
    rw [hp, hm]
    ring
  refine ⟨Kcreate, Kannihilate, fun {u y z} hu hy v => ?_⟩
  have hu' : u = G 1 z :=
    (graphInverse_iff hE.nonnegative 1 u z).mp (by simpa only [Nat.cast_one] using hu)
  have hEq := graphUnique hy (hu'.symm ▸ hT z)
  rw [hEq, hExact]
  simp only [add_apply, smul_apply, inner_add_right,
    inner_smul_right, hTcreate, hTannihilate, ← hu']

/-- Above a real count edge, the ordinary Stone column is unchanged when the
input is restricted to the strict tail one sector lower. -/
theorem ordinaryStone_project_strictCountTail {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight (m + 1)) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • g))) (a : ℝ)
    {u y z y' : H.E} (hu : Graph ((S.fock h).energy.power 1) u z)
    (hy : Graph X.operator u y)
    (hy' : Graph X.operator ((S.fock h).number.P (Ioi (a - 1)) u) y') :
    (S.fock h).number.P (Ioi a) y = (S.fock h).number.P (Ioi a) y' := by
  let F := S.fock h
  let P := F.number.P (Ioi a)
  let Q := F.number.P (Ioi (a - 1))
  have hGraph := graphSub hu (fockNumber_project_energyPowerGraph F (D := Ioi (a - 1)) measurableSet_Ioi hu)
  obtain ⟨Kcreate, Kannihilate, hPair⟩ := ordinary_normal_forms S hh m hg hw hX
  have hLow (n : ℕ) (hn : a - 1 < (n : ℝ)) : S.wave n (u - Q u) =ᵐ[volume] 0 := by
    change F.wave n (u - Q u) =ᵐ[volume] 0
    have hSub : S.wave n (u - Q u) =ᵐ[volume] S.wave n u - S.wave n (Q u) := by
      have hNeg : S.wave n (-(Q u)) =ᵐ[volume] -S.wave n (Q u) := by
        simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) (Q u)
      rw [sub_eq_add_neg u (Q u)]
      filter_upwards [S.wave_add n u (-(Q u)), hNeg] with k ha hs
      change S.wave n (u + -(Q u)) k = S.wave n u k - S.wave n (Q u) k
      rw [ha, Pi.add_apply, hs, Pi.neg_apply, sub_eq_add_neg]
    filter_upwards [hSub, F.count (Ioi (a - 1)) measurableSet_Ioi n u] with k h₁ h₂
    change S.wave n (u - Q u) k = 0
    have he : S.wave n (Q u) k = S.wave n u k := by
      change F.wave n (Q u) k = F.wave n u k
      simpa [Q, hn] using h₂
    simpa only [Pi.sub_apply, he, sub_self] using h₁
  have hHigh (v : H.E) (n : ℕ) (hn : (n : ℝ) ≤ a) : S.wave n (P v) =ᵐ[volume] 0 := by
    change F.wave n (P v) =ᵐ[volume] 0
    filter_upwards [F.count (Ioi a) measurableSet_Ioi n v] with k hk
    simpa [P, not_lt.mpr hn] using hk
  change P y = P y'
  rw [← sub_eq_zero, ← map_sub]
  apply ext_inner_left ℂ
  intro v
  have hAdj : P.adjoint = P := (F.number.symm _ measurableSet_Ioi).adjoint_eq
  have hMove := ContinuousLinearMap.adjoint_inner_left P (y - y') v
  rw [hAdj] at hMove
  rw [inner_zero_right, ← hMove, hPair hGraph (graphSub hy hy') (P v)]
  rw [normal_eq_zero_of_count_support S (by decide) Kcreate a _ _ (hHigh v) hLow,
    normal_eq_zero_of_count_support S (by decide) Kannihilate a _ _ (hHigh v) hLow]
  ring



private theorem countWindow_powerGraph {H : Hilbert} {h : ℝ} (F : Fock H h)
    (b : Plateau) (j : ℕ) (scale p : ℝ) {v y : H.E}
    (hy : Graph (F.energy.power p) v y) :
    Graph (F.energy.power p) (b.window F.number j scale v) (b.window F.number j scale y) := by
  let T := b.window F.number j scale
  change Graph (F.energy.mult (powerSymbol p)) v y at hy
  change Graph (F.energy.mult (powerSymbol p)) (T v) (T y)
  rw [graphCuts F.energy (powerMeas p)] at hy ⊢
  apply ((T.continuous.tendsto y).comp hy).congr
  intro k
  have hT (U : Set ℝ) (hU : MeasurableSet U) : Commute T (F.energy.P U) :=
    (bounded_commutes_of_events F.number (F.energy.P U)
      (fun _ hB => (fockNumber_event_commutes_energy F hB hU).symm)
      (plateauWindow_borel b j scale)).symm
  exact DFunLike.congr_fun
    (bounded_commutes_of_events F.energy T hT (cutBB (powerMeas p) k)).eq v

/-- A single ordinary Stone insertion loses one energy order. Interpolating
only on its strict input count tail gives the bound on the literal taper defect. -/
theorem ordinaryStone_countPlateau_powerGraph {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    let F := S.fock h
    ∃ C > 0, ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∀ (b : Plateau) (j : ℕ) {scale : ℝ}, 0 < scale → ∀ {u y : H.E},
      Graph (F.energy.power (2 * ((m + 1 : ℕ) : ℝ))) u y →
      ∃ v w, Graph X.operator u v ∧
        Graph (F.energy.power m) (v - b.window F.number j scale v) w ∧
        ‖w‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) *
          Real.sqrt (‖F.number.P (Ioi (scale * b.edge j - 1)) u‖ *
            ‖F.number.P (Ioi (scale * b.edge j - 1)) y‖) := by
  let F := S.fock h
  let E := F.energy
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨C, hC, hPrice⟩ := ordinary_linear_energy_graph S hh m
  refine ⟨C, hC, fun {g} hg hgw {X} hX b j {scale} hs {u y} hy => ?_⟩
  let a := scale * b.edge j
  let P := F.number.P (Ioi a)
  let Q := F.number.P (Ioi (a - 1))
  let T := b.window F.number j scale
  let q : ℝ := ((m + 1 : ℕ) : ℝ)
  have hq : (1 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMid : (0 + 2 * q) / 2 = q := by ring
  obtain ⟨z, hz, _⟩ := powerMono hE (by linarith : q ≤ 2 * q) hy
  obtain ⟨u₁, hu₁, _⟩ := powerMono hE hq hz
  have hyTail : Graph (E.power (2 * q)) (Q u) (Q y) :=
    fockNumber_project_energyPowerGraph F measurableSet_Ioi hy
  obtain ⟨zTail, hzTail, hzNorm⟩ :=
    powerMidpoint hE (by linarith : 0 ≤ 2 * q) ((powerZero E _ _).mpr rfl) hyTail
  rw [hMid] at hzTail
  obtain ⟨L, U, _, _, hU, _, hL, hLU, _⟩ := hPrice hg hgw hX
  let v := L u₁
  let vTail := L (graphInverse E m zTail)
  let wTail := U zTail
  have hv : Graph X.operator u v := by
    have he := (graphInverse_iff hE 1 u u₁).mp (by simpa only [Nat.cast_one] using hu₁)
    rw [he]
    exact hL _
  have hvTail : Graph X.operator (Q u) vTail := by
    have he := (graphInverse_iff hE (m + 1) _ _).mp hzTail
    rw [Nat.add_comm, graphInverse_add hE] at he
    rw [he]
    exact hL _
  have hwTail : Graph (E.power m) vTail wTail := (graphInverse_iff hE m _ _).mpr (hLU _)
  let w := U z
  have hw : Graph (E.power m) v w := by
    have he := (graphInverse_iff hE (m + 1) _ _).mp hz
    rw [Nat.add_comm, graphInverse_add hE] at he
    have hv' : Graph X.operator u (L (graphInverse E m z)) := by
      rw [he]
      exact hL _
    rw [graphUnique hv hv']
    exact (graphInverse_iff hE m _ _).mpr (hLU _)
  have hvProj : P v = P vTail := ordinaryStone_project_strictCountTail S hh m hg hgw hX a hu₁ hv hvTail
  have hwProj : P w = P wTail := by
    have h₁ := fockNumber_project_energyPowerGraph F (D := Ioi a) measurableSet_Ioi hw
    have h₂ := fockNumber_project_energyPowerGraph F (D := Ioi a) measurableSet_Ioi hwTail
    rw [show F.number.P (Ioi a) v = F.number.P (Ioi a) vTail from hvProj] at h₁
    exact graphUnique h₁ h₂
  refine ⟨v, w - T w, hv, graphSub hw (countWindow_powerGraph F b j scale m hw), ?_⟩
  have hLeak : ‖w - T w‖ ≤ ‖P w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (plateau_leak_sq F.number b j hs w).trans_eq
      (F.number.mass w (Ioi a) measurableSet_Ioi)
  have hNorm : ‖zTail‖ ≤ Real.sqrt (‖Q u‖ * ‖Q y‖) :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hzNorm.trans_eq (Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  rw [hwProj] at hLeak
  calc
    _ ≤ ‖P wTail‖ := hLeak
    _ ≤ ‖wTail‖ := (fromSpectral F.number).contract measurableSet_Ioi _
    _ ≤ (C * normAmp (weightAmp (labelWeight (m + 1)) g)) * ‖zTail‖ :=
      (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm
      (mul_nonneg hC.le (Real.sqrt_nonneg _))

private theorem poisson_scaled_shifted_upper_tail (rate : NNReal) {r e η : ℝ}
    (hr : 0 < r) (he : 0 < e) (hη : 0 < η)
    (hMean : (rate : ℝ) ≤ r ^ 2 * (e - η)) :
    ((ProbabilityTheory.poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Ioi (r ^ 2 * e - 1)) ≤
      Real.exp (η / (2 * e) - r ^ 2 * η ^ 2 / (4 * e)) := by
  have hηe : η ≤ e := by
    have h := (NNReal.coe_nonneg rate).trans hMean
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sq_pos_of_pos hr))
  let t := η / (2 * e)
  have ht : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hExp : Real.exp t - 1 ≤ t + t ^ 2 := by
    have h := le_abs_self (Real.exp t - 1 - t)
    have h' := Real.abs_exp_sub_one_sub_id_le (show |t| ≤ 1 by rwa [abs_of_nonneg ht])
    linarith
  refine (poisson_upper_tail rate ht).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (rate : ℝ) * (t + t ^ 2) - t * (r ^ 2 * e - 1) := by gcongr
    _ ≤ r ^ 2 * (e - η) * (t + t ^ 2) - t * (r ^ 2 * e - 1) := by gcongr
    _ ≤ t + (r ^ 2 * e * t ^ 2 - r ^ 2 * η * t) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) hη.le) (sq_nonneg t)]
    _ = _ := by dsimp [t]; field_simp; ring

/-- Positive-order taper leakage on the original native coherent column, with
the exact one-sector Chernoff shift and the active-stage bound. The constant
is uniform in both labels, the plateau, the stage, the margin and the radius. -/
theorem native_ordinaryStone_countPlateau_powerGraph_active {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (w : Field x) (m : ℕ) :
    ∃ C > 0, ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ (b : Plateau) (j : ℕ) {R η : ℝ}, active R j → 0 < η → ∀ {z : Amp},
        Amplitude (r j • dilate (length c (r j)) z) →
      let u := nativeVector (x := x) j z
      rawMean x.F.number u ≤ (r j)^2 * (b.edge j - η) →
      b.edge j ≤ r j * η^2 →
      ∀ {y : x.H.E}, Graph (x.F.energy.power (2 * ((m + 1 : ℕ) : ℝ))) u y →
      ∃ v q, Graph (w.freeΦ g).operator u v ∧
        Graph (x.F.energy.power m) (v - b.window x.F.number j ((r j)^2) v) q ∧
        ‖q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) * Real.sqrt ‖y‖ *
          Real.exp (η / (8 * b.edge j) - (r j)^2 * η^2 / (16 * b.edge j)) ∧
        ‖q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) * Real.sqrt ‖y‖ *
          Real.exp (η / (8 * b.edge j) - R / 64) := by
  obtain ⟨C, hC, hGraph⟩ := ordinaryStone_countPlateau_powerGraph S c.quantum m
  refine ⟨C, hC, ?_⟩
  intro g hg hgw b j R η ha hη z hz u hMean hMargin y hy
  have hD : x.F.D = S.displacement := by rw [hF]; rfl
  have hStone : Stone (w.freeΦ g) (fun t => S.displacement (t • g)) := by
    simpa only [hD] using w.ordinary g hg
  have hr : 0 < r j := by unfold r; positivity
  have he : 0 < b.edge j := (b.smooth j).1
  let a := (r j)^2 * b.edge j
  let P := x.F.number.P (Ioi (a - 1))
  have hLaw := coherent_count_law x.F hz
  have hCount : rawMean x.F.number u = (countRate (r j • dilate (length c (r j)) z) : ℝ) := by
    unfold rawMean ScalarModel.firstMoment
    change (∫ e, e ∂x.F.number.law u) = _
    rw [show x.F.number.law u = _ from hLaw]
    exact poisson_count_mean _
  have hTail : ‖P u‖ ^ 2 ≤ Real.exp (η / (2 * b.edge j) -
      (r j)^2 * η^2 / (4 * b.edge j)) := by
    rw [← x.F.number.mass u (Ioi (a - 1)) measurableSet_Ioi,
      show x.F.number.law u = _ from hLaw]
    exact poisson_scaled_shifted_upper_tail _ hr he hη (hCount ▸ hMean)
  let B := η / (8 * b.edge j) - (r j)^2 * η^2 / (16 * b.edge j)
  have hHilbert : ‖P u‖ ≤ Real.exp (2 * B) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
    convert hTail using 1
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    dsimp [B]
    ring
  have hy' : Graph ((S.fock c.hbar).energy.power (2 * ((m + 1 : ℕ) : ℝ))) u y := by
    rwa [hF] at hy
  obtain ⟨v, q, hv, hq, hNorm⟩ := hGraph hg hgw hStone b j (sq_pos_of_pos hr) hy'
  rw [← hF] at hq hNorm
  have hP : ‖P y‖ ≤ ‖y‖ := (fromSpectral x.F.number).contract measurableSet_Ioi _
  have hSqrt : Real.sqrt (‖P u‖ * ‖P y‖) ≤ Real.sqrt ‖y‖ * Real.exp B := by
    rw [mul_comm (Real.sqrt ‖y‖), ← Real.sqrt_sq (Real.exp_nonneg B), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (mul_le_mul ?_ hP (norm_nonneg _) (sq_nonneg _))
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hHilbert
  have hPrice : 0 ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) :=
    mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hExact : ‖q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) *
      Real.sqrt ‖y‖ * Real.exp B := by
    rw [mul_assoc]
    exact hNorm.trans (mul_le_mul_of_nonneg_left hSqrt hPrice)
  have hMarginBound : r j ≤ (r j)^2 * η^2 / b.edge j := by
    apply (le_div_iff₀ he).mpr
    exact (mul_le_mul_of_nonneg_left hMargin hr.le).trans_eq (by ring)
  have hStage : R / 64 ≤ (r j)^2 * η^2 / (16 * b.edge j) := by
    calc
      R / 64 ≤ r j / 16 := by linarith [ha.1]
      _ ≤ ((r j)^2 * η^2 / b.edge j) / 16 := by linarith
      _ = _ := by ring
  refine ⟨v, q, hv, hq, hExact, hExact.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hPrice (Real.sqrt_nonneg _))
  dsimp [B]
  linarith

/-- A weighted coherent label supplies the higher graph of the same native
column by the polynomial ordinary Weyl bound on the normalized Fock vacuum. -/
theorem native_coherent_powerGraph_of_weightedLabel {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (k : ℕ) :
    ∃ D > 0, ∀ (j : ℕ) {z : Amp},
      let f := r j • dilate (length c (r j)) z
      Amplitude f → Amplitude (weightAmp (labelWeight (k + 2)) f) →
      let N := normAmp (weightAmp (labelWeight (k + 2)) f)
      x.F.energy.graphBound k (nativeVector (x := x) j z) ((1 + D * N + c.hbar * N^2)^k) := by
  let F := S.fock c.hbar
  let E := F.energy
  have hE := (S.energyScale c.quantum).nonnegative
  have hFirst : Graph (E.power 1) F.o F.o := by
    simpa only [zero_add] using (powerOne E F.o 0).mpr (vacuum_energy F)
  have hIterate (n : ℕ) : iteratedGraph (E.power 1) n F.o F.o := by
    induction n with
    | zero => rfl
    | succ n hn => exact ⟨F.o, hFirst, hn⟩
  have hVac : Graph (E.power k) F.o F.o := (powerNat hE k _ _).mpr (hIterate k)
  have hNorm : ‖F.o‖ = 1 := by
    have hn := congrArg Complex.re (vacuum_unit F)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)
  obtain ⟨D, hD, hBound⟩ := ordinaryDisplacement_powerPolynomial c.quantum S k
  refine ⟨D, hD, ?_⟩
  intro j z f hf hw N
  have hDisplacement : x.F.D = S.displacement := by rw [hF]; rfl
  change x.F.energy.graphBound k (x.F.D f x.F.o) ((1 + D * N + c.hbar * N^2)^k)
  rw [hDisplacement]
  have hVacuum : x.F.o = F.o := congrArg Fock.o hF
  rw [hVacuum]
  change x.F.energy.graphBound k (S.displacement f F.o) _
  rw [hF]
  simpa only [hNorm, mul_one] using hBound hf hw hVac

end QG.Scalar.Integration
