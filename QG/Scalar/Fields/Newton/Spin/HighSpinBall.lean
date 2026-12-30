import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadCompression

/-! Graph bounds for a symmetric spin coefficient on an incident energy ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private cubic_power_dyad_price from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower

set_option autoImplicit false
set_option maxHeartbeats 1300000

private def spin_ball_dyad (R : ℝ) (j : ℕ) : Set ℝ :=
  disjointed (fun i : ℕ => Iic (R*(2:ℝ)^i)) j

private theorem spin_ball_dyad_measurable (R : ℝ) (j : ℕ) :
    MeasurableSet (spin_ball_dyad R j) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Iic) j

private theorem spin_ball_dyad_sum {H : Hilbert} (E : Spectrum H) {R : ℝ}
    (hR : 0 < R) (v : H.E) : HasSum (fun j => E.P (spin_ball_dyad R j) v) v := by
  have hUnion : (⋃ j, spin_ball_dyad R j) = univ := by
    unfold spin_ball_dyad
    rw [iUnion_disjointed, eq_univ_iff_forall]
    intro e
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (e/R) (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨j, (div_le_iff₀' hR).mp hj.le⟩
  simpa only [hUnion, E.unit, one_apply_eq_self] using
    spectral_hasSum E (spin_ball_dyad R) (spin_ball_dyad_measurable R)
      (fun _ _ h => disjoint_disjointed _ h) v

private theorem spin_ball_dyad_norm {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {R D : ℝ} (hR : 1 ≤ R) (j p : ℕ) {v y : H.E}
    (hv : ‖v‖ ≤ D) (hy : Graph (E.power (p:ℝ)) v y) (hyN : ‖y‖ ≤ 2*D*R^p) :
    ‖E.P (spin_ball_dyad R j) v‖ ≤ ((2:ℝ)^p / ((2:ℝ)^j)^p) * (2*D) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hD := (norm_nonneg _).trans hv
  have hBand := spin_ball_dyad_measurable R j
  cases j with
  | zero =>
    simp only [pow_zero, one_pow, div_one]
    exact ((fromSpectral E).toEvents.contract hBand v).trans (hv.trans (calc
      _ ≤ 2*D := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
  | succ j =>
    let b := (2:ℝ)^(j+1)
    let a := R*b
    have ha : 0 < a := by dsimp [a, b]; positivity
    obtain ⟨z, hz, hzN⟩ := graphOfDomination (indBB hBand).1 (powerMeas (p:ℝ)) hy
      (C := (2:ℝ)^p / a^p) (by positivity) (by
        filter_upwards [positiveAE hE v] with e he
        rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        by_cases h : e ∈ spin_ball_dyad R (j+1)
        · have hAbove := h
          rw [spin_ball_dyad, disjointed_eq_inter_compl] at hAbove
          have hPrev : e ∈ (Iic (R*(2:ℝ)^j))ᶜ :=
            mem_iInter.mp (mem_iInter.mp hAbove.2 j) (Nat.lt_succ_self j)
          have hEdge : R*(2:ℝ)^j < e := not_le.mp hPrev
          have hLower : a/2 ≤ 1+e := by
            dsimp only [a,b]
            rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
            linarith
          have hPow := pow_le_pow_left₀ (show 0 ≤ a/2 by positivity) hLower p
          rw [div_pow] at hPow
          simp only [ind, indicator_of_mem h, Pi.one_apply, norm_one]
          calc
            1 = ((2:ℝ)^p/a^p)*(a^p/(2:ℝ)^p) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
        · simp only [ind, indicator_of_notMem h, norm_zero]
          positivity)
    rw [graphUnique hz (graphBounded E (indBB hBand) v), boundedInd E hBand] at hzN
    calc
      _ ≤ ((2:ℝ)^p/a^p)*‖y‖ := hzN
      _ ≤ ((2:ℝ)^p/a^p)*(2*D*R^p) := mul_le_mul_of_nonneg_left hyN (by positivity)
      _ = _ := by
        change ((2:ℝ)^p/(R*b)^p)*(2*D*R^p) = ((2:ℝ)^p/b^p)*(2*D)
        rw [mul_pow]
        field_simp

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "J" => S.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "F" => (S.fock c.hbar).energy
local notation "Core" => movingEnergyCore J

private theorem spin_ball_dyad_core {E : Spectrum H} (hE : E = J ∨ E = F)
    {B : Set ℝ} (hB : MeasurableSet B) (v : Core) :
    E.P B v.val ∈ Core := by
  apply (Submodule.mem_iInf _).mpr
  intro r
  have hv := movingCorePower_graph J r v
  rcases hE with h | h
  · subst E
    exact (projectionGraph hB (powerMeas r) hv).1
  · subst E
    let P := (F).P B
    have hComm (A : Set ℝ) (hA : MeasurableSet A) : Commute P ((J).P A) := by
      dsimp only [P]
      rw [(S.fock c.hbar).totalEnergy B hB]
      exact shell_commute S (ShellObservable.charge c.hbar) (shellEnergy c.hbar 1)
        (measurable_fst hB) hA
    refine graphExists.mpr ⟨P (movingCorePower J r v), ?_⟩
    change Graph ((J).mult (powerSymbol r)) v.val (movingCorePower J r v) at hv
    change Graph ((J).mult (powerSymbol r)) (P v.val) (P (movingCorePower J r v))
    rw [graphCuts J (powerMeas r)] at hv ⊢
    apply ((P.continuous.tendsto _).comp hv).congr
    intro n
    exact DFunLike.congr_fun (bounded_commutes_of_events J P hComm (cutBB (powerMeas r) n)).eq _

/-- On an incident ball of radius `R`, a symmetric degree-`k` spin
coefficient costs `R^m * sqrt (R^k)` in the order-`m` graph. -/
theorem high_spin_ball (m k : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C ≥ (0:ℝ), ∀ {K : ℝ}, 0 ≤ K → ∀ T : Module.End ℂ Core,
      (∀ u v, ⟪(T u).val,v.val⟫_ℂ = ⟪u.val,(T v).val⟫_ℂ) →
      ∀ E : Spectrum H, E = J ∨ E = F →
      (∀ b : ℝ, 0 ≤ b → ∀ v : Core, E.P (Iic b) v.val = v.val →
        E.P (Iic (b+d)) (T v).val = (T v).val ∧ ‖(T v).val‖ ≤
          K*Real.sqrt ((1+b)^k)*‖v.val‖) →
      ∀ {R D : ℝ}, 1 ≤ R → ∀ v : Core, ‖v.val‖ ≤ D →
      E.graphBound ((m+k+2:ℕ):ℝ) v.val (2*D*R^(m+k+2)) →
      E.graphBound m (T v).val (C*K*D*R^m*Real.sqrt (R^k)) := by
  let p := m+k+2
  let A := (2:ℝ)^(p+1)*2^k*(2+d)^m
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A/(1-1/4), by positivity, ?_⟩
  intro K hK T hSym E hSpectrum hCap R D hR v hv hGraph
  obtain ⟨y, hy, hyN⟩ := hGraph
  have hR₀ := zero_lt_one.trans_le hR
  have hD := (norm_nonneg _).trans hv
  have hJ : (J).nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hE : E.nonnegative := by
    rcases hSpectrum with h | h
    · rwa [h]
    · rw [h]; exact (S.energyScale c.quantum).nonnegative
  let band (j : ℕ) : Core :=
    ⟨E.P (spin_ball_dyad R j) v.val,
      spin_ball_dyad_core S c hSpectrum (spin_ball_dyad_measurable R j) v⟩
  let scale := R^m * Real.sqrt (R^k)
  have hScale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hRows (j : ℕ) : E.graphBound m (T (band j)).val ((A*K*D*scale)*(1/4:ℝ)^j) := by
    let b := (2:ℝ)^j
    let a := R*b
    have hb : 1 ≤ b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have ha : 0 ≤ a := by dsimp [a,b]; positivity
    have hFixed : E.P (Iic a) (band j).val = (band j).val := by
      have hSub : spin_ball_dyad R j ⊆ Iic a :=
        disjointed_subset (fun i : ℕ => Iic (R*(2:ℝ)^i)) j
      change (E.P (Iic a) * E.P (spin_ball_dyad R j)) v.val = _
      rw [← E.inter _ _ measurableSet_Iic (spin_ball_dyad_measurable R j),
        inter_eq_right.mpr hSub]
    obtain ⟨hTransfer, hNorm⟩ := hCap a ha (band j) hFixed
    obtain ⟨z, hz, hzN⟩ := reached_wait_capped_power E hE
      (add_nonneg ha (zero_le_one.trans hd)) (Nat.cast_nonneg m) hTransfer
    have hBand := spin_ball_dyad_norm E hE hR j p hv hy hyN
    have hRadius : 1+a+d ≤ R*(1+b+d) := by
      have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ 1+d by positivity)
      dsimp only [a]
      nlinarith only [h]
    have hSqrt : Real.sqrt ((1+a)^k) ≤ Real.sqrt (R^k)*(1+b)^k := by
      have hRad : 1+a ≤ R*(1+b) := by dsimp only [a]; nlinarith only [hR]
      have hPow := pow_le_pow_left₀ (show 0 ≤ 1+a by positivity) hRad k
      rw [mul_pow] at hPow
      refine (Real.sqrt_le_sqrt hPow).trans ?_
      rw [Real.sqrt_mul (pow_nonneg hR₀.le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ (by linarith : 1 ≤ 1+b))))
        (Real.sqrt_nonneg _)
    have hPrice := cubic_power_dyad_price m k j hd hK (show 0 ≤ 2*D by positivity)
    refine ⟨z, hz, hzN.trans ?_⟩
    rw [Real.rpow_natCast, ← add_assoc]
    calc
      _ ≤ (1+a+d)^m * (K*Real.sqrt ((1+a)^k)*‖(band j).val‖) := by
        exact mul_le_mul_of_nonneg_left hNorm (by positivity)
      _ ≤ (R*(1+b+d))^m * (K*(Real.sqrt (R^k)*(1+b)^k)*((2:ℝ)^p/b^p*(2*D))) := by
        gcongr
      _ = scale * ((1+b+d)^m * (K*(1+b)^k*((2:ℝ)^p/b^p*(2*D)))) := by
        rw [mul_pow]
        dsimp only [scale]
        ring
      _ ≤ scale * (((2:ℝ)^p*2^k*(2+d)^m*K*(2*D))*(1/4:ℝ)^j) :=
        mul_le_mul_of_nonneg_left hPrice hScale
      _ = _ := by dsimp only [A]; rw [pow_succ]; ring
  obtain ⟨u, hu, z, hz, hzN⟩ := response_graph_geometric_series E hE
    (Nat.cast_nonneg m) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) _ hRows
  have hTest (x : Core) : ⟪x.val,u⟫_ℂ = ⟪x.val,(T v).val⟫_ℂ := by
    have hLeft := hu.mapL (innerSL ℂ x.val)
    have hRight := (spin_ball_dyad_sum E hR₀ v.val).mapL (innerSL ℂ (T x).val)
    simp only [innerSL_apply_apply] at hLeft hRight
    rw [← hSym x v]
    exact hLeft.unique (hRight.congr_fun fun j => (hSym x (band j)).symm)
  have hEq : u = (T v).val := by
    apply ext_inner_left ℂ
    intro x
    let X (n : ℕ) := broadCutCore hJ n x
    have ht : Tendsto (fun n => (X n).val) atTop (𝓝 x) := spectrum_Iic_tendsto J x
    have hLeft := ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))
    have hRight := ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (T v).val))
    exact tendsto_nhds_unique hLeft (hRight.congr fun n => (hTest (X n)).symm)
  refine ⟨z, hEq ▸ hz, hzN.trans_eq ?_⟩
  dsimp only [scale]
  ring

end QG.Scalar.Fields
