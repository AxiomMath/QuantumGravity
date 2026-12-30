import QG.Scalar.Dynamics.Einstein.Opening.RelativePlane
import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredFitPrice

/-! The tiny-strength radial energy comparison on the actual particle column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private outgoing_complement_column from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInstalledSplit
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- Moving the scale from the column to the multiplier is exact. -/
private theorem tiny_scaled_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {a : ℝ → ℂ} (ha : Measurable a) (v z : x.H.E) :
    Graph (x.F.energy.mult (fun t => a (L*t))) (x.F.scaling L v) (x.F.scaling L z) ↔
      Graph (x.F.energy.mult a) v z := by
  let E := x.F.energy
  let V := x.F.scaling L
  let k (t : ℝ) := L*t
  have hk : Measurable k := measurable_const.mul measurable_id
  let M := (marginal E hk).spectral
  have hLaw (u : x.H.E) : E.law (V.symm u) = M.law u := by
    change x.F.energy.law ((x.F.scaling L).symm u) = (x.F.energy.law u).map k
    rw [hF]
    exact moving_free_energy_dilation_law c S hL u
  exact (marginalGraph E hk ha (V v) (V z)).symm.trans (by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using (transferGraph hLaw ha (V v) (V z)))

private theorem tiny_energy_scale (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {v z : x.H.E} (hz : Graph x.F.energy.operator v z) :
    Graph x.F.energy.operator (x.F.scaling L v) (L⁻¹ • x.F.scaling L z) := by
  have h := (tiny_scaled_graph S hF hL freqMeas v z).mpr hz
  have hm : Measurable (fun t => freq (L*t)) := freqMeas.comp (by fun_prop)
  have hs := graphSmul hm h ((L⁻¹ : ℝ) : ℂ)
  have he : ((L⁻¹ : ℝ) : ℂ) • (fun t => freq (L*t)) = freq := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, freq, ← Complex.ofReal_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  rw [he, Complex.coe_smul] at hs
  exact hs

private theorem tiny_energy_unscale (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {v z : x.H.E} (hz : Graph x.F.energy.operator v z) :
    Graph x.F.energy.operator ((x.F.scaling L).symm v) (L • (x.F.scaling L).symm z) := by
  have hs := graphSmul freqMeas hz (L : ℂ)
  have he : (L : ℂ) • freq = fun t => freq (L*t) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, freq, Complex.ofReal_mul]
  rw [he, Complex.coe_smul] at hs
  apply (tiny_scaled_graph S hF hL freqMeas _ _).mp
  rw [← Complex.coe_smul, LinearIsometryEquiv.apply_symm_apply,
    map_smul, LinearIsometryEquiv.apply_symm_apply, Complex.coe_smul]
  exact hs

private theorem tiny_marked_energy_nonneg (S : Sectors x.H) (v : x.H.E) :
    ∀ᵐ q ∂((markedEnergyOccupation c.hbar).spectral S).law v, 0 ≤ q.1 := by
  let M := (markedEnergyOccupation c.hbar).spectral S
  let D : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hD : MeasurableSet D := measurableSet_le measurable_const measurable_fst
  have hZero : M.P Dᶜ v = 0 := by
    apply S.ext
    intro n
    have hz : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
    filter_upwards [(markedEnergyOccupation c.hbar).spectral_event S Dᶜ hD.compl n v, hz]
      with k hk hz'
    have hk₀ : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)
    rw [hk, hz']
    exact ite_eq_right (not_not_intro hk₀)
  change D ∈ ae (M.law v)
  simpa only [compl_compl] using compl_mem_ae_iff.mpr ((lawZero M hD.compl v).mpr hZero)

private theorem tiny_lower_weight (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {v z : x.H.E}
    (hz : Graph (x.F.energy.mult (fun t => powerSymbol 3 (L*t))) v z) :
    ∃ y, Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun q => ((q.1^(5/2 : ℝ) : ℝ) : ℂ))) v y ∧
      ‖y‖ ≤ (L⁻¹)^(5/2 : ℝ)*‖z‖ := by
  let A := markedEnergyOccupation c.hbar
  let g (q : ℝ × ℝ) := powerSymbol 3 (L*q.1)
  let f (q : ℝ × ℝ) : ℂ := ((q.1^(5/2 : ℝ) : ℝ) : ℂ)
  have hg : Measurable g := (powerMeas 3).comp (by fun_prop)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  rw [hF] at hz
  have hG : Graph ((A.spectral S).mult g) v z := by
    apply (A.spectral_graph S hg _ _).mpr
    exact (S.energy_graph (hbar := c.hbar) ((powerMeas 3).comp (by fun_prop)) _ _).mp hz
  refine graphOfDomination hf hg hG (by positivity) ?_
  filter_upwards [tiny_marked_energy_nonneg S v] with q hq
  have hx : 0 ≤ L*q.1 := mul_nonneg hL.le hq
  have hbase : 1 ≤ 1+L*q.1 := by linarith
  rw [show ‖f q‖ = q.1^(5/2 : ℝ) by
        simp [f, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq _)],
      show ‖g q‖ = (1+L*q.1)^(3 : ℝ) from by
        change ‖(((1+L*q.1)^(3 : ℝ) : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]]
  calc
    _ = (L⁻¹)^(5/2 : ℝ)*(L*q.1)^(5/2 : ℝ) := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hL.le) hx, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    _ ≤ (L⁻¹)^(5/2 : ℝ)*(1+L*q.1)^(5/2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (by linarith) (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)) (by positivity)

variable {pack : Packets x} {collision : CollisionData} {f : Factors x}

private theorem tiny_lower_column (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hGain : AppliedLowerGain R S (1/2 : ℝ) 0 0) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v y z : x.H.E},
      x.F.energy.P (Iio (c.mass*R.M.B)) v = v → Graph x.F.energy.operator v y →
      Graph (x.F.energy.mult (fun t => powerSymbol 3 (L*t))) v z →
      ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
        ‖e‖ ≤ C*((L⁻¹)^(5/2 : ℝ)*‖z‖) := by
  obtain ⟨C, _, hC, _, _, hRaw⟩ := hGain
  refine ⟨C, hC, fun {L} hL {v y z} hv hy hz => ?_⟩
  obtain ⟨w, hw, hwN⟩ := tiny_lower_weight S hF hL hz
  have hw' : Graph (((markedEnergyOccupation c.hbar).spectral S).mult
      (fun q => ((q.1^(3-(1/2 : ℝ))/(1+q.2)^ (0 : ℕ) : ℝ) : ℂ))) v w := by
    simpa only [show (3 : ℝ)-1/2 = 5/2 by norm_num, pow_zero, div_one] using hw
  obtain ⟨a, ha, haN⟩ := hRaw hv (i := 0) le_rfl (by simpa using hw')
  simp only [pow_zero, Complex.ofReal_one] at ha
  rw [graphUnique ha (graphOne x.F.energy _)] at haN
  obtain ⟨hY, hRadial, _⟩ := rareReturn_closing_radial_lower_column R R.low.shifts.small.1 hv
  let T := coarseFreeEnergy x (c.mass*R.M.B/32)
  let e := R.low.apply.symm (T (R.low.apply v)) - T v
  have hTransport : Transported (Witness.carriedPVM f.radial.symm x.F.energy).spectral
      x.F.energy f.radial := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried f.radial.symm x.F.energy)
  have hGraph := (transportGraph hTransport freqMeas _ _).mp hRadial
  change Graph x.F.energy.operator (f.radial v) (f.radial (T v + e)) at hGraph
  rw [map_add, graphUnique hY hy] at hGraph
  refine ⟨f.radial e, hGraph, ?_⟩
  rw [f.radial.norm_map]
  exact haN.trans (mul_le_mul_of_nonneg_left hwN hC)

private theorem tiny_upper_weight {B L : ℝ} (hB : 0 < B) (hL : 1 ≤ L)
    (m : ℕ) {v z : x.H.E} (hv : x.F.energy.P (Ici B) v = v)
    (hz : Graph (x.F.energy.mult (fun t => powerSymbol (m+3 : ℕ) (L*t))) v z) :
    x.F.energy.graphBound m v ((L*B)⁻¹^3*‖z‖) := by
  let E := x.F.energy
  have hSupport : ∀ᵐ t ∂E.law v, B ≤ t := by
    conv in E.law v => rw [← hv, projLaw E measurableSet_Ici]
    exact ae_restrict_mem measurableSet_Ici
  refine graphOfDomination (powerMeas m) ((powerMeas (m+3 : ℕ)).comp (by fun_prop)) hz
    (by positivity [zero_lt_one.trans_le hL]) ?_
  filter_upwards [hSupport] with t ht
  have ht₀ : 0 ≤ t := hB.le.trans ht
  have hL₀ := zero_lt_one.trans_le hL
  have hLT : 0 < L*B := mul_pos hL₀ hB
  have hlt : L*B ≤ 1+L*t := by linarith [mul_le_mul_of_nonneg_left ht hL₀.le]
  have hle : 1+t ≤ 1+L*t := by linarith [le_mul_of_one_le_left ht₀ hL]
  have hPos : 0 ≤ 1+L*t := by positivity
  change ‖powerSymbol m t‖ ≤ (L*B)⁻¹^3*‖powerSymbol (m+3 : ℕ) (L*t)‖
  simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (show 0 ≤ 1+t by positivity) _),
    Real.norm_of_nonneg (pow_nonneg hPos _)]
  rw [pow_add]
  calc
    (1+t)^m ≤ (1+L*t)^m := pow_le_pow_left₀ (by positivity) hle m
    _ ≤ (1+L*t)^m * ((L*B)⁻¹^3 * (1+L*t)^3) := by
      apply le_mul_of_one_le_right (by positivity)
      rw [← mul_pow, ← one_pow (3 : ℕ)]
      exact pow_le_pow_left₀ zero_le_one (by
        rw [← div_eq_inv_mul, le_div_iff₀ hLT, one_mul]
        simpa only [one_pow] using hlt) _
    _ = _ := by ring

/-- After the physical lower/upper split and inverse dilation, the
radial first-energy defect loses at most a fixed incident power and is
uniformly bounded by one inverse scale. -/
theorem tiny_radial_graph_defect (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hGain : AppliedLowerGain R S (1/2 : ℝ) 0 0)
    (hRadial : GraphControl x.F.energy f.radial) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v e z₀ z₁ : x.H.E},
      let V := x.F.scaling L
      let U := (V.trans f.radial).trans V.symm
      Graph x.F.energy.operator v e →
      Graph (x.F.energy.power 3) v z₀ → Graph (x.F.energy.power m) v z₁ →
      ∃ k, Graph x.F.energy.operator (U v) k ∧
        ‖U.symm k-e‖ ≤ K/L*(‖z₀‖+‖z₁‖) := by
  obtain ⟨C, hC, hSmall⟩ := tiny_lower_column R S hF hGain
  obtain ⟨m, D, hD, hLarge⟩ := outgoing_complement_column f.radial hRadial
  let B := c.mass*R.M.B
  have hB : 0 < B := R.low.shifts.small.1
  let K := C + D*(B⁻¹)^3
  refine ⟨m+3, by omega, K, by dsimp only [K]; positivity [hB.le], ?_⟩
  intro L hL v e z₀ z₁ V U he hz₀ hz₁
  have hL₀ := zero_lt_one.trans_le hL
  let E := x.F.energy
  let P := E.P (Iio B)
  let Q := E.P (Ici B)
  let y := L⁻¹ • V e
  have hy : Graph E.operator (V v) y := tiny_energy_scale S hF hL₀ he
  have hScaled₀ := (tiny_scaled_graph S hF hL₀ (powerMeas 3) v z₀).mpr hz₀
  have hScaled₁ := (tiny_scaled_graph S hF hL₀ (powerMeas (m+3 : ℕ)) v z₁).mpr hz₁
  have hPfix (u : x.H.E) : P (P u) = P u := by
    change (P * P) u = P u
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hQfix (u : x.H.E) : Q (Q u) = Q u := by
    change (Q * Q) u = Q u
    dsimp only [Q]
    rw [← E.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
  have hSplit (u : x.H.E) : P u + Q u = u := by
    simpa only [E, P, Q, compl_Iio] using response_projection_complement
      (x := x) (Iio B) measurableSet_Iio u
  obtain ⟨e₀, he₀, he₀N⟩ := hSmall hL₀ (hPfix (V v))
    (projectionGraph measurableSet_Iio freqMeas hy)
    (projectionGraph measurableSet_Iio ((powerMeas 3).comp (by fun_prop)) hScaled₀)
  obtain ⟨a, ha, haN⟩ := tiny_upper_weight hB hL m (hQfix (V v))
    (projectionGraph measurableSet_Ici ((powerMeas (m+3 : ℕ)).comp (by fun_prop)) hScaled₁)
  obtain ⟨e₁, he₁, he₁N⟩ := hLarge (projectionGraph measurableSet_Ici freqMeas hy) ha
  have heJoin := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp he₀) (graphMem.mp he₁))
  change Graph E.operator (f.radial (P (V v)) + f.radial (Q (V v)))
    ((f.radial (P y) + e₀) + (f.radial (Q y) + e₁)) at heJoin
  have heAff : (f.radial (P y) + e₀) + (f.radial (Q y) + e₁) =
      f.radial (P y + Q y) + (e₀ + e₁) := by rw [map_add]; abel
  rw [heAff, hSplit, ← map_add, hSplit] at heJoin
  let k := L • V.symm (f.radial y + (e₀+e₁))
  have hk : Graph E.operator (U v) k := tiny_energy_unscale S hF hL₀ heJoin
  have hkEq : k = U e + L • V.symm (e₀+e₁) := by
    simp only [k, y, U, LinearIsometryEquiv.trans_apply, map_add, map_smul,
      ← Complex.coe_smul, smul_add, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hL₀.ne', Complex.ofReal_one, one_smul]
  have hDef : ‖U.symm k-e‖ = L*‖e₀+e₁‖ := by
    rw [hkEq, map_add, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_left,
      LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hL₀,
      LinearIsometryEquiv.norm_map]
  have hNorm₀ : ‖P (V z₀)‖ ≤ ‖z₀‖ := by
    simpa only [P, E, LinearIsometryEquiv.norm_map] using
      response_projection_contract E measurableSet_Iio (V z₀)
  have hNorm₁ : ‖Q (V z₁)‖ ≤ ‖z₁‖ := by
    simpa only [Q, E, LinearIsometryEquiv.norm_map] using
      response_projection_contract E measurableSet_Ici (V z₁)
  have hLo : L*‖e₀‖ ≤ C/L*‖z₀‖ := by
    have hPow : (L⁻¹)^(5/2 : ℝ) ≤ (L⁻¹)^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hL₀)
        ((inv_le_one₀ hL₀).mpr hL) (by norm_num)
    calc
      _ ≤ L*(C*((L⁻¹)^(5/2 : ℝ)*‖P (V z₀)‖)) := mul_le_mul_of_nonneg_left he₀N hL₀.le
      _ ≤ L*(C*((L⁻¹)^2*‖z₀‖)) := by gcongr
      _ = _ := by field_simp
  have hHi : L*‖e₁‖ ≤ (D*(B⁻¹)^3)/L*‖z₁‖ := by
    calc
      _ ≤ L*(D*(((L*B)⁻¹)^3*‖Q (V z₁)‖)) :=
        mul_le_mul_of_nonneg_left (he₁N.trans (mul_le_mul_of_nonneg_left haN hD.le)) hL₀.le
      _ ≤ L*(D*(((L*B)⁻¹)^3*‖z₁‖)) := by gcongr
      _ = (D*(B⁻¹)^3)/(L^2)*‖z₁‖ := by field_simp
      _ ≤ _ := by
        have hLL : L ≤ L^2 := by nlinarith only [mul_le_mul_of_nonneg_right hL hL₀.le]
        gcongr
  refine ⟨k, hk, ?_⟩
  rw [hDef]
  calc
    _ ≤ L*‖e₀‖ + L*‖e₁‖ := by rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ C/L*‖z₀‖ + (D*(B⁻¹)^3)/L*‖z₁‖ := add_le_add hLo hHi
    _ ≤ K/L*(‖z₀‖+‖z₁‖) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right
          (by positivity [hB.le] : 0 ≤ D*(B⁻¹)^3)) hL₀.le) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) hL₀.le)
          (norm_nonneg _))

private theorem tiny_band_power {η L b : ℝ} (hη : 0 ≤ η) (hL : 1 ≤ L) (hb : 0 < b)
    (hbη : b ≤ L^(η-1)) (p : ℕ) (hp : η * p ≤ 1/8) :
    (1+L*b)^p ≤ 2^p * L^(1/8 : ℝ) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hScale : L*L^(η-1) = L^η := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀, show 1 + (η-1) = η by ring]
  have hStrength : L*b ≤ L^η :=
    (mul_le_mul_of_nonneg_left hbη hL₀.le).trans_eq hScale
  calc
    (1+L*b)^p ≤ (2*L^η)^p := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.one_le_rpow hL hη]) _
    _ = 2^p * L^(η * p) := by
      rw [mul_pow, ← Real.rpow_natCast (L^η), ← Real.rpow_mul hL₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hp) (by positivity)

section Slab
open Witness QG.Approximation QG.Geometry

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {orders : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P orders) (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o

/-- One uniformly controlled shifted free-energy power of the actual
vacuum-subtracted particle column supplies the radial scalar comparison.
The estimate includes arbitrarily small positive strengths. -/
theorem tiny_radial_form_on_slab {pack₀ : Packets (QG.Scalar.Integration.finalCut F p o)}
    {collision₀ : CollisionData} (R : RadialProduct.Data pack₀ collision₀ (QG.Scalar.Integration.registeredFactors F p o))
    (hGain : AppliedLowerGain R completedSectors (1/2 : ℝ) 0 0)
    {n : ℕ} (z : Fin n → Label) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hMoments : ∀ m : ℕ, ∃ q : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η₀-1) → smallData D.s (b • a) →
        let v := ((X₀).F.scaling L).symm ((D.factors F p o).particle.symm (launch W (b • a) L))
        (X₀).F.energy.graphBound m (v - (X₀).o) (C*(L*b)*(1+L*b)^q*L^(1/8 : ℝ))) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η ≤ η₀ ∧ ∀ τ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η-1) → smallData D.s (b • a) →
        let V := (X₀).F.scaling L
        let f := D.factors F p o
        let v := V.symm (f.particle.symm (launch W (b • a) L))
        let U := (V.trans f.radial).trans V.symm
        ∃ e k, Graph (X₀).F.energy.operator (v - (X₀).o) e ∧
          Graph (X₀).F.energy.operator (U (v - (X₀).o)) k ∧
          ‖v - (X₀).o‖ * ‖U.symm k - e‖ ≤ τ*(L*b)^2 := by
  obtain ⟨m, hm, K, hK, hDefect⟩ := tiny_radial_graph_defect R completedSectors rfl hGain F.radial.forward
  obtain ⟨q, C, hC, hMoment⟩ := hMoments m
  let η := min η₀ (1 / (8*((q : ℝ)+1)))
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηLe : η ≤ 1 / (8*((q : ℝ)+1)) := min_le_right _ _
  have hηCap : η ≤ 1/8 := hηLe.trans (by
    gcongr
    linarith only [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q])
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hηq : η*q ≤ 1/8 := by
    calc
      η*q ≤ η*((q : ℝ)+1) := by gcongr; linarith
      _ ≤ (1 / (8*((q : ℝ)+1)))*((q : ℝ)+1) :=
        mul_le_mul_of_nonneg_right hηLe (by positivity)
      _ = _ := by field_simp
  let A := C*2^q
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨η, ⟨hη, hηCap.trans_lt (by norm_num)⟩, hη₀', ?_⟩
  intro τ hτ
  have hDecay : Tendsto (fun L : ℝ => (2*K*A^2)*L^(-(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul (2*K*A^2)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hMoment, hDecay.eventually_le_const hτ]
    with L hL hM hτL a ha hFree b hb hbη hs
  have hLp := zero_lt_one.trans_le hL
  let V := (X₀).F.scaling L
  let f := D.factors F p o
  let v := V.symm (f.particle.symm (launch W (b • a) L))
  let U := (V.trans f.radial).trans V.symm
  let w := v - (X₀).o
  obtain ⟨s, hsm, hsNorm⟩ := hM a ha hFree b hb
    (hbη.trans (Real.rpow_le_rpow_of_exponent_le hL (sub_le_sub_right hη₀' _))) hs
  have hs' : ‖s‖ ≤ A*(L*b)*L^(1/4 : ℝ) := by
    refine hsNorm.trans ?_
    calc
      _ ≤ C*(L*b)*(2^q * L^(1/8 : ℝ))*L^(1/8 : ℝ) := by
        gcongr
        exact tiny_band_power hη.le hL hb hbη q hηq
      _ = _ := by
        have hSquare : L^(1/8 : ℝ)*L^(1/8 : ℝ) = L^(1/4 : ℝ) := by
          rw [← Real.rpow_add hLp]; norm_num
        unfold A
        rw [← hSquare]
        ring
  let E := (X₀).F.energy
  have hPos := (freeOrbit (X₀).F c.quantum).positive
  obtain ⟨s₃, hs₃, hs₃Norm⟩ := powerMono hPos (show (3 : ℝ) ≤ m by exact_mod_cast hm) hsm
  obtain ⟨s₁, hs₁, _⟩ := powerMono hPos (show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)) hsm
  obtain ⟨s₀, hs₀, hs₀Norm⟩ := powerMono hPos (Nat.cast_nonneg m) hsm
  have hw : ‖w‖ ≤ ‖s‖ := by rwa [(powerZero E w s₀).mp hs₀]
  let e := s₁ - w
  have he : Graph E.operator w e := (powerOne E w e).mp (by rwa [sub_add_cancel])
  obtain ⟨k, hk, hkCost⟩ := hDefect hL he hs₃ hsm
  refine ⟨e, k, he, hk, ?_⟩
  change ‖w‖ * ‖U.symm k-e‖ ≤ τ*(L*b)^2
  calc
    _ ≤ ‖s‖ * (K/L*(‖s₃‖+‖s‖)) := mul_le_mul hw hkCost (norm_nonneg _) (norm_nonneg _)
    _ ≤ (A*(L*b)*L^(1/4 : ℝ)) * (K/L*(A*(L*b)*L^(1/4 : ℝ)+A*(L*b)*L^(1/4 : ℝ))) := by
      gcongr
      exact hs₃Norm.trans hs'
    _ = ((2*K*A^2)*L^(-(1/2 : ℝ)))*(L*b)^2 := by
      have hPow : L^(1/4 : ℝ)*L^(1/4 : ℝ)/L = L^(-(1/2 : ℝ)) := by
        rw [← Real.rpow_add hLp]
        conv_lhs => rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hLp]
        norm_num
      rw [← hPow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hτL (sq_nonneg _)

end Slab

end QG.Scalar.Dynamics.Einstein
