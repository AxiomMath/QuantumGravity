import QG.Scalar.Laboratory.Communication.Controllers.ChargeGraphs
import QG.Scalar.Laboratory.Communication.Controllers.InterpolatePrice
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.Laboratory.Controls.LabFrameCarrierGuard
import QG.Scalar.Laboratory.Controls.LabMomentumLaw

/-! Centered true charge estimates for the projected clock column and
the residual in the actual signed cost comparison. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral
open private QG.Scalar.Measurements.Laboratory.bareColumn_read
  QG.Scalar.Measurements.Laboratory.bareColumn_mass
  QG.Scalar.Measurements.Laboratory.split_twoFlags_mass from QG.Scalar.Laboratory.Communication.Controllers.OutputPrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

def radialBand (R : ℝ) : Set Four := {p | ‖p.2‖ ≤ R}

private theorem measurable_radialBand (R : ℝ) : MeasurableSet (radialBand R) :=
  measurable_snd.norm measurableSet_Iic

private theorem centered_energy_of_trueEnergy {v y : x.H.E} (E : ℝ)
    (hy : Graph x.D.energy.operator v y) :
    Graph (trueCenteredEnergy x E) v (y - E • v) := by
  rw [jointEnergy] at hy
  have h := graphAdd (Complex.measurable_ofReal.comp measurable_fst) measurable_const hy
    (graphConst x.C.charge v (-(E : ℂ)))
  have he : (fun p : Four => ((p.1 - E : ℝ) : ℂ)) =
      (Complex.ofReal ∘ (Prod.fst : Four → ℝ)) + fun _ => -(E : ℂ) := by
    funext p
    exact Complex.ofReal_sub _ _
  rw [trueCenteredEnergy, he]
  simpa only [← Complex.coe_smul, neg_smul, sub_eq_add_neg] using h

/-- The fitted projected column pays the generator error and the actual
compressed kernel norm, with the factor 1 / physicalS j. -/
theorem projected_centeredEnergy_of_fit {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j : ℕ} {ε : ℝ} (U : Canonical.Timing.StockBand A j ε) (v : x.H.E) :
    ∃ e, Graph (trueCenteredEnergy x (c.mass * baseMass j)) (x.J (U.P v)) e ∧
      ‖e‖ ≤ c.mass * (Real.exp (-physicalS j) + ‖U.kernel‖ / physicalS j) * ‖U.P v‖ := by
  obtain ⟨y, hy, hFit⟩ := (U.fit v).1
  let E := c.mass * baseMass j
  let S := physicalS j
  have hS : 0 < S := by unfold S physicalS; positivity
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  have hPP : U.P (U.P v) = U.P v := DFunLike.congr_fun U.support.2.1 v
  let b := U.P (U.kernel (U.P v))
  have hb : ‖b‖ ≤ ‖U.kernel‖ * ‖U.P v‖ :=
    ((U.P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)).trans
      (U.kernel.le_opNorm _)
  have hCompressed : c.mass • compressed j U.P U.kernel (U.P v) =
      E • U.P v + (c.mass * S⁻¹) • b := by
    simp only [compressed, add_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, hPP, smul_add, smul_smul, b, E, S]
  refine ⟨y - E • x.J (U.P v), centered_energy_of_trueEnergy E hy, ?_⟩
  rw [← x.J.symm.norm_map, map_sub, map_real_smul x.J.symm x.J.symm.continuous,
    x.J.symm_apply_apply]
  have hSplit : x.J.symm y - E • U.P v =
      (x.J.symm y - c.mass • compressed j U.P U.kernel (U.P v)) + (c.mass * S⁻¹) • b := by
    rw [hCompressed]
    abel
  calc
    _ ≤ ‖x.J.symm y - c.mass • compressed j U.P U.kernel (U.P v)‖ +
      ‖(c.mass * S⁻¹) • b‖ := by rw [hSplit]; exact norm_add_le _ _
    _ ≤ c.mass * Real.exp (-S) * ‖U.P v‖ + (c.mass * S⁻¹) * (‖U.kernel‖ * ‖U.P v‖) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hMass (inv_nonneg.mpr hS.le))]
      exact add_le_add hFit (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by change _ = c.mass * (Real.exp (-S) + ‖U.kernel‖ / S) * ‖U.P v‖; ring

/-- A radial support estimate in the spectral coordinates of the physical
column gives the true radial graph with the same cap. -/
theorem trueRadialMomentum_of_spectral_support {R : ℝ} (hR : 0 ≤ R) {v : x.H.E}
    (h : x.F.charge.P (radialBand R) (x.energyMap v) = x.energyMap v) :
    ∃ m, Graph (trueRadialMomentum x) v m ∧ ‖m‖ ≤ R * ‖v‖ := by
  have hP : x.C.charge.P (radialBand R) v = v := by
    apply x.energyMap.injective
    rw [x.Q.charges _ (measurable_radialBand R), h]
  have hLaw := projLaw x.C.charge (measurable_radialBand R) v
  rw [hP] at hLaw
  have hAE : ∀ᵐ p ∂x.C.charge.law v, p ∈ radialBand R :=
    hLaw.symm ▸ ae_restrict_mem (measurable_radialBand R)
  exact graphOfDomination (by fun_prop) measurable_const (graphOne x.C.charge v) hR
    (hAE.mono fun p hp => by
      change ‖(‖p.2‖ : ℂ)‖ ≤ R * ‖(1 : ℂ)‖
      simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p.2), norm_one, mul_one]
        using (show ‖p.2‖ ≤ R from hp))

private theorem freeEnergyPower_joint {v z : x.H.E} (hz : Graph (x.F.energy.power 1) v z) :
    Graph (x.F.charge.mult (powerSymbol 1 ∘ Prod.fst)) v z := by
  have h := transportMarginal (A := x.F.charge) (D := x.F.energy)
    (U := LinearIsometryEquiv.refl ℂ x.H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op x.H => T u) (x.F.totalEnergy s hs).symm)
  exact (marginalGraph _ measurable_fst (powerMeas 1) v z).mp
    ((transportGraph h (powerMeas 1) v z).mpr hz)

private theorem chargeGraphs_of_spectral_energyPower (E : ℝ) {v z : x.H.E}
    (hz : Graph (x.F.energy.power 1) (x.energyMap v) z) :
    ∃ e m, Graph (trueCenteredEnergy x E) v e ∧ Graph (trueRadialMomentum x) v m ∧
      ‖e‖ ≤ (1 + |E|) * ‖z‖ ∧ ‖m‖ ≤ ‖z‖ := by
  let f (p : Four) := ((p.1 - E : ℝ) : ℂ)
  let g (p : Four) := (‖p.2‖ : ℂ)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  let k : Four → ℂ := powerSymbol 1 ∘ Prod.fst
  have hk : Measurable k := (powerMeas 1).comp measurable_fst
  have hK := freeEnergyPower_joint hz
  have hKNorm (p : Four) (hp : 0 ≤ p.1) : ‖k p‖ = 1 + p.1 := by
    simp only [k, Function.comp_apply, powerSymbol, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg zero_le_one hp)]
  have hCone := QG.Scalar.Laboratory.LabTriangle.PositionPacket.chargeLaw_cone_ae x (x.energyMap v)
  obtain ⟨e, he, heb⟩ := graphOfDomination hf hk hK (by positivity : 0 ≤ 1 + |E|) (by
    filter_upwards [hCone] with p hp
    have hp₀ := (norm_nonneg p.2).trans hp
    rw [hKNorm p hp₀]
    change ‖((p.1 - E : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ p.1 + |E| := by simpa only [abs_of_nonneg hp₀] using abs_sub (p.1) E
      _ ≤ _ := by nlinarith [mul_nonneg hp₀ (abs_nonneg E)])
  obtain ⟨m, hm, hmb⟩ := graphOfDomination hg hk hK zero_le_one (by
    filter_upwards [hCone] with p hp
    rw [hKNorm p ((norm_nonneg p.2).trans hp), one_mul]
    change ‖(‖p.2‖ : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p.2)]
    linarith)
  have he' := (transportGraph x.Q.charges hf v (x.energyMap.symm e)).mpr
    (by simpa only [LinearIsometryEquiv.apply_symm_apply] using he)
  have hm' := (transportGraph x.Q.charges hg v (x.energyMap.symm m)).mpr
    (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hm)
  exact ⟨_, _, he', hm', by simpa only [LinearIsometryEquiv.norm_map] using heb,
    by simpa only [LinearIsometryEquiv.norm_map, one_mul] using hmb⟩

/-- Square graph budget for residual columns specified in the field coordinates. -/
def ChargeResidualBound (x : Realized c) (m : ℕ) (K : ℝ) : Prop :=
  ∀ (E : ℝ) (z : ℕ → x.H.E) {B : ℝ},
    (∑' i, priceSq x m (z i)) ≤ ENNReal.ofReal (B^2) →
    ∃ e p : ℕ → x.H.E,
      (∀ i, Graph (trueCenteredEnergy x E) (x.J (z i)) (e i)) ∧
      (∀ i, Graph (trueRadialMomentum x) (x.J (z i)) (p i)) ∧
      (∑' i, ENNReal.ofReal (‖e i‖^2 + ‖p i‖^2)) ≤
        ENNReal.ofReal (((1 + |E|)^2 + 1) * (K * B)^2)

/-- The installed joint-order bound transports the residual from the field
coordinates of priceSq to the spectral coordinates of the true charge.
The integer price order and constant are independent of the center and columns. -/
theorem residual_chargeGraphs_of_priceSq (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ (m : ℕ) (K : ℝ), 0 < K ∧ ChargeResidualBound x m K := by
  have hJoint : QG.Scalar.Integration.JointOrders (S.fock c.hbar) (x.J.trans x.energyMap) := hF ▸ orders.joint
  obtain ⟨q, C, _, hC, hOrder⟩ := (hJoint.sum c.quantum).1 1 zero_le_one
  obtain ⟨m, hm⟩ := exists_nat_ge q
  let M := (max 1 c.mass)^m
  let K := C * M
  have hK : 0 < K := mul_pos hC (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  refine ⟨m, K, hK, fun E z B hPrice => ?_⟩
  obtain ⟨y, hy, hySum, hyBound⟩ := jointGraphs_of_priceSq S hF hm hPrice
  have hPoint (i : ℕ) : ∃ e p, Graph (trueCenteredEnergy x E) (x.J (z i)) e ∧
      Graph (trueRadialMomentum x) (x.J (z i)) p ∧
      ‖e‖ ≤ (1 + |E|) * (C * ‖y i‖) ∧ ‖p‖ ≤ C * ‖y i‖ := by
    obtain ⟨u, hu, hub⟩ := hOrder ⟨z i, (hy i).choose⟩
    rw [graphValue (hy i) _] at hub
    obtain ⟨a, ha, hab⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum zero_le_one hu).2
    rw [← hF] at ha
    obtain ⟨e, p, he, hp, heb, hpb⟩ := chargeGraphs_of_spectral_energyPower E ha
    exact ⟨e, p, he, hp, heb.trans (mul_le_mul_of_nonneg_left (hab.trans hub) (by positivity)),
      hpb.trans (hab.trans hub)⟩
  choose e p he hp heb hpb using hPoint
  refine ⟨e, p, he, hp, ?_⟩
  let L := ((1 + |E|)^2 + 1) * C^2
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ∑' i, ENNReal.ofReal L * ENNReal.ofReal (‖y i‖^2) := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← ENNReal.ofReal_mul hL]
      apply ENNReal.ofReal_le_ofReal
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (heb i) 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hpb i) 2
      refine (add_le_add h₁ h₂).trans_eq ?_
      unfold L
      ring
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal ((M * B)^2) := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hySum]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hyBound)
    _ = _ := by rw [← ENNReal.ofReal_mul hL]; congr 1; unfold L K; ring

/-- The remaining momentum estimate is on the true projected synthesis
columns, with a joint square budget over all density indices. -/
def ProjectedRadialBudget {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ} {ε : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (u : ℕ → Forty → x.H.E) (D : ℝ) : Prop :=
  ∀ b : ℕ → x.H.E, (∀ i, highColumn U.labels (u i) (b i)) →
    ∃ p : ℕ → x.H.E,
      (∀ i, Graph (trueRadialMomentum x) (x.J (U.P (b i))) (p i)) ∧
      (∑' i, ENNReal.ofReal (‖p i‖^2)) ≤ ENNReal.ofReal D

/-- Square budget on a signed cost comparison with physical Hilbert
mass bounded by B², projected radial budget D, and residual constant K. -/
def costChargeBudget {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ} {ε : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (q : ℕ) (B D K : ℝ) : ℝ :=
  2 * ((c.mass * (Real.exp (-physicalS j) + ‖U.kernel‖ / physicalS j))^2 * (2 * (B^2 + 1)) +
    D + ((1 + |c.mass * baseMass j|)^2 + 1) * K^2 * (j : ℝ)^(-2 * (q : ℤ)))

private theorem graph_add_inputs {T : PartialOp x.H} {v w y z : x.H.E}
    (h : Graph T v y) (k : Graph T w z) : Graph T (v + w) (y + z) :=
  graphMem.mpr (T.graph.add_mem (graphMem.mp h) (graphMem.mp k))

private theorem graph_smul_input {T : PartialOp x.H} {v y : x.H.E}
    (h : Graph T v y) (φ : ℂ) : Graph T (φ • v) (φ • y) :=
  graphMem.mpr (T.graph.smul_mem φ (graphMem.mp h))

private theorem sq_norm_add_le (v w : x.H.E) : ‖v + w‖^2 ≤ 2 * (‖v‖^2 + ‖w‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
    (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])

/-- The exact costThrough residual and clock fit give the two true
graphs on the actual signed columns once their projected momentum is
controlled. The graph budget still retains the actual kernel norm. -/
theorem chargeGraphs_of_costThrough {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j q m : ℕ} {ε a B D K : ℝ} (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    (hm : m ≤ q) (hD : 0 ≤ D) (hResidual : ChargeResidualBound x m K)
    {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hCost : Canonical.Timing.costThrough U q a v u)
    (hMass : (∑' i, ENNReal.ofReal (‖v i‖^2)) ≤ ENNReal.ofReal (B^2))
    (hMomentum : ProjectedRadialBudget U u D) :
    ∃ e p : ℕ → x.H.E,
      (∀ i, Graph (trueCenteredEnergy x (c.mass * baseMass j)) (v i) (e i)) ∧
      (∀ i, Graph (trueRadialMomentum x) (v i) (p i)) ∧
      (∑' i, ENNReal.ofReal (‖e i‖^2 + ‖p i‖^2)) ≤ ENNReal.ofReal (costChargeBudget U q B D K) := by
  obtain ⟨b, hb, _, _, hCost⟩ := hCost
  let φ := cis (-baseMass j * (a + physicalS j))
  let s (i : ℕ) := φ • U.P (b i)
  let z (i : ℕ) := x.J.symm (v i) - s i
  let rate := (j : ℝ)^(-2 * (q : ℤ))
  let E := c.mass * baseMass j
  let κ := c.mass * (Real.exp (-physicalS j) + ‖U.kernel‖ / physicalS j)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hRate₀ : 0 ≤ rate := zpow_nonneg (zero_le_one.trans hj₁) _
  have hRate₁ : rate ≤ 1 := zpow_le_one_of_nonpos₀ hj₁
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Int.natCast_nonneg q))
  have hφ : ‖φ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hZ : (∑' i, priceSq x m (z i)) ≤ ENNReal.ofReal ((Real.sqrt rate)^2) := by
    rw [Real.sq_sqrt hRate₀]
    exact hCost m hm
  obtain ⟨ez, pz, hez, hpz, hZSq⟩ := hResidual E z hZ
  have hv (i : ℕ) : x.J (s i) + x.J (z i) = v i := by
    rw [← map_add, show s i + z i = x.J.symm (v i) by simp [z], x.J.apply_symm_apply]
  have hSMass : (∑' i, ENNReal.ofReal (‖s i‖^2)) ≤ ENNReal.ofReal (2 * (B^2 + 1)) := by
    have hZMass : (∑' i, priceSq x 0 (z i)) ≤ ENNReal.ofReal (1 : ℝ) :=
      (hCost 0 (Nat.zero_le q)).trans (ENNReal.ofReal_le_ofReal hRate₁)
    have hVMass : (∑' i, priceSq x 0 (x.J.symm (v i))) ≤ ENNReal.ofReal (B^2) := by
      simpa only [QG.Scalar.Laboratory.labPriceSq_zero, LinearIsometryEquiv.norm_map] using hMass
    calc
      _ ≤ ∑' i, 2 * (priceSq x 0 (x.J.symm (v i)) + priceSq x 0 (z i)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← QG.Scalar.Laboratory.labPriceSq_zero x, show s i = x.J.symm (v i) - z i by simp [z]]
        exact priceSq_sub_le x 0 _ _
      _ ≤ 2 * (ENNReal.ofReal (B^2) + ENNReal.ofReal 1) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        exact mul_le_mul' le_rfl (add_le_add hVMass hZMass)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_add (sq_nonneg B) zero_le_one, ENNReal.ofReal_ofNat]
  have hE (i : ℕ) : ∃ e, Graph (trueCenteredEnergy x E) (x.J (s i)) e ∧ ‖e‖ ≤ κ * ‖s i‖ := by
    obtain ⟨e, he, heb⟩ := projected_centeredEnergy_of_fit U (φ • b i)
    refine ⟨e, ?_, ?_⟩
    · simpa only [map_smul, s] using he
    · simpa only [map_smul, s] using heb
  choose es hes heb using hE
  obtain ⟨p, hp, hPSq⟩ := hMomentum b hb
  let ps (i : ℕ) := φ • p i
  have hps (i : ℕ) : Graph (trueRadialMomentum x) (x.J (s i)) (ps i) := by
    simpa only [s, ps, map_smul] using graph_smul_input (hp i) φ
  have hSSqE : (∑' i, ENNReal.ofReal (‖es i‖^2)) ≤ ENNReal.ofReal (κ^2 * (2 * (B^2 + 1))) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal (κ^2) * ENNReal.ofReal (‖s i‖^2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ENNReal.ofReal_mul (sq_nonneg κ), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (heb i) 2)
      _ ≤ ENNReal.ofReal (κ^2 * (2 * (B^2 + 1))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (sq_nonneg κ)]
        exact mul_le_mul' le_rfl hSMass
  refine ⟨fun i => es i + ez i, fun i => ps i + pz i, ?_, ?_, ?_⟩
  · intro i
    rw [← hv i]
    exact graph_add_inputs (hes i) (hez i)
  · intro i
    rw [← hv i]
    exact graph_add_inputs (hps i) (hpz i)
  let F := κ^2 * (2 * (B^2 + 1))
  let G := ((1 + |E|)^2 + 1) * (K * Real.sqrt rate)^2
  calc
    _ ≤ ∑' i, 2 * (ENNReal.ofReal (‖es i‖^2) + ENNReal.ofReal (‖p i‖^2) +
        ENNReal.ofReal (‖ez i‖^2 + ‖pz i‖^2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hpNorm : ‖ps i‖ = ‖p i‖ := by simp only [ps, norm_smul, hφ, one_mul]
      rw [← ENNReal.ofReal_add (sq_nonneg (‖es i‖)) (sq_nonneg (‖p i‖)),
        ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      have h₁ := sq_norm_add_le (es i) (ez i)
      have h₂ := sq_norm_add_le (ps i) (pz i)
      rw [hpNorm] at h₂
      linarith
    _ ≤ 2 * (ENNReal.ofReal F + ENNReal.ofReal D + ENNReal.ofReal G) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add]
      exact mul_le_mul' le_rfl (add_le_add (add_le_add hSSqE hPSq) hZSq)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by unfold F; positivity) hD,
        ← ENNReal.ofReal_add (add_nonneg (by unfold F; positivity) hD) (by unfold G; positivity),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      unfold costChargeBudget F G
      rw [mul_pow K (Real.sqrt rate) 2, Real.sq_sqrt hRate₀, mul_assoc ((1 + |E|)^2 + 1)]

/-- The signed bare history gives the charge bound on each reduced
field presentation, including the two endpoint dates. -/
theorem before_chargeError_of_costThrough {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j q m : ℕ} {ε a t D K r : ℝ} (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) (hD : 0 ≤ D) (hResidual : ChargeResidualBound x m K)
    {ρ τ σ : State x.H} (hBefore : Canonical.Timing.before U q t ρ τ)
    (ha : a ∈ Set.Icc (-physicalS j) t)
    (hOut : Reduced (waitMap x ((a + physicalS j) * c.length)) ρ σ)
    (hMomentum : ProjectedRadialBudget U (Canonical.Timing.lowColumn U τ a) D)
    (hRadius : costChargeBudget U q 1 D K ≤ r^2) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  have hMass : (∑' i, ENNReal.ofReal (‖bareColumn ρ j a i‖^2)) ≤ ENNReal.ofReal ((1 : ℝ)^2) := by
    rw [QG.Scalar.Measurements.Laboratory.bareColumn_mass]
    norm_num
  obtain ⟨e, p, he, hp, hSq⟩ :=
    chargeGraphs_of_costThrough U hj hm hD hResidual (hBefore a ha) hMass hMomentum
  exact chargeError_of_centeredGraphs
    (fun T => (QG.Scalar.Measurements.Laboratory.bareColumn_read hOut T).symm)
    he hp (hSq.trans (ENNReal.ofReal_le_ofReal hRadius))

/-- The two signed branch cost comparisons bound the physical field
charge for every reduced presentation and every mixed register input. -/
theorem flagged_chargeError_of_costThrough {w : Field x} {ι β : Type} [Fintype β]
    {A : OscFrame w ι} {H : Hilbert} {j q m : ℕ} {ε a t D₀ D₁ K r : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j) (hm : m ≤ q)
    (h₀ : 0 ≤ D₀) (h₁ : 0 ≤ D₁) (hResidual : ChargeResidualBound x m K)
    (supply : Supply β x.H H) (J : Split x.H (Register (Option β)) H)
    (b : Bool → β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v =
      J.pair (b false l v) (ket none) + J.pair (b true l v) (ket (some l)))
    {ρ σ : State x.H} {input : State (Register β)}
    (hStock : Reduced (waitMap x ((t + physicalS j)*c.length)) ρ supply.stock)
    (hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length*(a-t))) input σ)
    (hHistory : ∀ (d : Bool) (l : β), ∃ u,
      Canonical.Timing.costThrough U q a
        (fun i => x.wait (c.length*(a-t)) (b d l (bareColumn ρ j t i))) u ∧
      ProjectedRadialBudget U u (if d then D₁ else D₀))
    (hRadius : (Fintype.card β : ℝ) *
      (costChargeBudget U q 1 D₀ K + costChargeBudget U q 1 D₁ K) ≤ r^2) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  let v (d : Bool) (l : β) (i : ℕ) := x.wait (c.length*(a-t)) (b d l (bareColumn ρ j t i))
  have hMass (d : Bool) (l : β) : (∑' i, ENNReal.ofReal (‖v d l i‖^2)) ≤ ENNReal.ofReal ((1 : ℝ)^2) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal (‖bareColumn ρ j t i‖^2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply ENNReal.ofReal_le_ofReal
        simp only [v, LinearIsometryEquiv.norm_map]
        have h := QG.Scalar.Measurements.Laboratory.split_twoFlags_mass supply J l _ _ _ (hEnter l (bareColumn ρ j t i))
        cases d
        · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h
        · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h
      _ = _ := by
        rw [QG.Scalar.Measurements.Laboratory.bareColumn_mass]
        norm_num
  let P₀ := costChargeBudget U q 1 D₀ K
  let P₁ := costChargeBudget U q 1 D₁ K
  have hGraphs (d : Bool) (l : β) : ∃ e p : ℕ → x.H.E,
      (∀ i, Graph (trueCenteredEnergy x (c.mass * baseMass j)) (v d l i) (e i)) ∧
      (∀ i, Graph (trueRadialMomentum x) (v d l i) (p i)) ∧
      (∑' i, ENNReal.ofReal (‖e i‖^2 + ‖p i‖^2)) ≤ ENNReal.ofReal (if d then P₁ else P₀) := by
    obtain ⟨u, hu, hMomentum⟩ := hHistory d l
    have hD : 0 ≤ if d then D₁ else D₀ := by cases d <;> assumption
    obtain ⟨e, p, he, hp, hSq⟩ := chargeGraphs_of_costThrough U hj hm hD hResidual hu (hMass d l) hMomentum
    exact ⟨e, p, he, hp, by cases d <;> exact hSq⟩
  choose e p he hp hSq using hGraphs
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀, costChargeBudget]; positivity
  have hP₁ : 0 ≤ P₁ := by dsimp [P₁, costChargeBudget]; positivity
  exact flagged_chargeError_of_centeredGraphs supply J b hEnter hStock hOut hP₀ hP₁ hRadius he hp hSq

/-- The polynomial higher price and rapid square Hilbert error used
to produce costThrough also give the true charge graphs. -/
theorem chargeGraphs_of_rapid_mass {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j q m L : ℕ} {ε a B D K : ℝ} (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    (hm : m ≤ q) (hD : 0 ≤ D) (hResidual : ChargeResidualBound x m K)
    {v b : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hHigh : ∀ i, highColumn U.labels (u i) (b i))
    (hLeak : ∀ i, ‖U.P (b i) - b i‖ ≤ (physicalS j)^(-2 : ℤ))
    (hLeakSum : (∑' i, ENNReal.ofReal (‖U.P (b i) - b i‖^2)) ≤
      ENNReal.ofReal ((physicalS j)^(-4 : ℤ)))
    (hMass : (∑' i, ENNReal.ofReal (‖v i‖^2)) ≤ ENNReal.ofReal (B^2))
    (hMomentum : ProjectedRadialBudget U u D) :
    let z (i : ℕ) := x.J.symm (v i) - cis (-baseMass j*(a+physicalS j)) • U.P (b i)
    (∑' i, priceSq x (2*q) (z i)) ≤ ENNReal.ofReal ((j : ℝ)^L) →
    (∑' i, ENNReal.ofReal (‖z i‖^2)) ≤ ENNReal.ofReal ((j : ℝ)^(-2*(L : ℤ)-6*(q : ℤ)-4)) →
    ∃ e p : ℕ → x.H.E,
      (∀ i, Graph (trueCenteredEnergy x (c.mass * baseMass j)) (v i) (e i)) ∧
      (∀ i, Graph (trueRadialMomentum x) (v i) (p i)) ∧
      (∑' i, ENNReal.ofReal (‖e i‖^2 + ‖p i‖^2)) ≤ ENNReal.ofReal (costChargeBudget U q B D K) := by
  intro z hPrice hRapid
  exact chargeGraphs_of_costThrough U hj hm hD hResidual
    (costThrough_of_rapid_mass U hj hHigh hLeak hLeakSum hPrice hRapid) hMass hMomentum

/-- The main opening charge bound for a physical field presentation of
the actual output at the specified date. -/
theorem operated_chargeError_of_costThrough {w : Field x} {ι : Type}
    {A : OscFrame w ι} {L : Pilot ι} {o : Opening A} {W : Dials A L} {j q m n : ℕ}
    {ε a t stop D₀ D₁ K r : ℝ} {tag : ℤ}
    (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j) (hm : m ≤ q)
    (h₀ : 0 ≤ D₀) (h₁ : 0 ≤ D₁) (hResidual : ChargeResidualBound x m K)
    {ρ τ σ : State x.H} {input : State (Register ScalarModel.Lab.Letter)}
    {E : Compared U.D o W n (physicalS j) tag t}
    (hOperated : Canonical.Timing.operated U q stop ρ τ E)
    (ha : a ∈ Set.Icc t stop)
    (hStock : Reduced (waitMap x ((t + physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.localOutput (a-t)) input σ)
    (hMomentum : ∀ (d : Bool) (l : ScalarModel.Lab.Letter), ProjectedRadialBudget U
      (fun i X => Canonical.Timing.lowWait U X (a-t)
        (E.row l (if d then some l else none) (Canonical.Timing.lowColumn U τ t i X)))
      (if d then D₁ else D₀))
    (hRadius : (Fintype.card ScalarModel.Lab.Letter : ℝ) *
      (costChargeBudget U q 1 D₀ K + costChargeBudget U q 1 D₁ K) ≤ r^2) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  have hOut' : Reduced
      (o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (c.length*(a-t))) input σ := by
    simpa only [Opening.localOutput, mul_comm c.length] using hOut
  refine flagged_chargeError_of_costThrough U hj hm h₀ h₁ hResidual o.supply o.split
    (fun d l => branch o l (if d then some l else none)) (fun l v => ?_) hStock hOut'
    (fun d l => ⟨_, (hOperated l (if d then some l else none) a ha).1, hMomentum d l⟩) hRadius
  simpa [branch] using o.branches l v

/-- The selected trial charge bound, including both branches and every
mixed register input at the specified date. -/
theorem trialOperated_chargeError_of_costThrough {w : Field x} {ι β : Type} [Fintype β]
    {A : OscFrame w ι} {L : Pilot ι} {press : β → (ι → ℕ) → ι → ℕ}
    {o : Canonical.Timing.Fresh A press} {W : Dials A L} {j q m n : ℕ}
    {ε a t stop D₀ D₁ K r : ℝ} {tag : ℤ}
    (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j) (hm : m ≤ q)
    (h₀ : 0 ≤ D₀) (h₁ : 0 ≤ D₁) (hResidual : ChargeResidualBound x m K)
    {ρ τ σ : State x.H} {input : State (Register β)}
    {E : Canonical.Timing.ComparedTrial U.D o W n (physicalS j) tag t}
    (hOperated : Canonical.Timing.trialOperated U q stop ρ τ E)
    (ha : a ∈ Set.Icc t stop)
    (hStock : Reduced (waitMap x ((t + physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.output (a-t)) input σ)
    (hMomentum : ∀ (d : Bool) (l : β), ProjectedRadialBudget U
      (fun i X => Canonical.Timing.lowWait U X (a-t)
        (E.row l (if d then some l else none) (Canonical.Timing.lowColumn U τ t i X)))
      (if d then D₁ else D₀))
    (hRadius : (Fintype.card β : ℝ) *
      (costChargeBudget U q 1 D₀ K + costChargeBudget U q 1 D₁ K) ≤ r^2) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  refine flagged_chargeError_of_costThrough U hj hm h₀ h₁ hResidual o.supply o.split
    (fun d l => Canonical.Timing.freshBranch o l (if d then some l else none)) (fun l v => ?_)
    hStock hOut (fun d l => ⟨_, (hOperated l (if d then some l else none) a ha).1, hMomentum d l⟩) hRadius
  simpa [Canonical.Timing.freshBranch] using o.offer l v

end QG.Scalar.Measurements.Laboratory
