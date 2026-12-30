import QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalChargeBand
import QG.Scalar.Fields.Returns.Laws.ChargeForm
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! Complementary energy and weighted charge estimates for the actual return. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral MeasureTheory Filter

/-- The complement of the physical low band is paid by one higher
comoving energy power. Positivity discards the negative part of the
complement without changing the cutoff used in the low estimate. -/
theorem rareReturn_complement_power {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {R p q K : ℝ} (hR : 0 ≤ R) (hpq : p ≤ q)
    {v : H.E} (hv : E.graphBound q v K) :
    E.graphBound p (E.P (Set.Icc 0 R)ᶜ v) ((1+R)^(p-q) * K) := by
  let S := (Set.Icc (0 : ℝ) R)ᶜ
  have hS : MeasurableSet S := measurableSet_Icc.compl
  obtain ⟨w, hw, hwK⟩ := hv
  have hB : 0 ≤ (1+R)^(p-q) := Real.rpow_nonneg (by positivity) _
  have hdom : ∀ᵐ e ∂E.law v,
      ‖(powerSymbol p * ind S) e‖ ≤ (1+R)^(p-q) * ‖powerSymbol q e‖ := by
    filter_upwards [positiveAE hE v] with e he
    have he₁ : 0 < 1+e := by positivity
    by_cases hs : e ∈ S
    · have hRe : R < e := by
        by_contra! hle
        exact hs ⟨he, hle⟩
      have hRatio : (1+e)^(p-q) ≤ (1+R)^(p-q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hpq)
      have hprod : (1+e)^(p-q) * (1+e)^q = (1+e)^p := by
        rw [← Real.rpow_add he₁, sub_add_cancel]
      rw [Pi.mul_apply, show ind S e = 1 by simp [ind, hs], mul_one, powerSymbol, powerSymbol,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he₁.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg he₁.le _), ← hprod]
      exact mul_le_mul_of_nonneg_right hRatio (Real.rpow_nonneg he₁.le _)
    · simp only [Pi.mul_apply, show ind S e = 0 by simp [ind, hs], mul_zero, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  obtain ⟨y, hy, hyn⟩ := graphOfDomination ((powerMeas p).mul (indBB hS).1) (powerMeas q)
    hw hB hdom
  have hp : Graph (E.mult (ind S)) v (E.P S v) := by
    rw [← boundedInd E hS]
    exact graphBounded E (indBB hS) v
  exact ⟨y, (graphProduct (indBB hS).1 (powerMeas p) hp).mpr hy,
    hyn.trans (mul_le_mul_of_nonneg_left hwK hB)⟩

/-- Reconstitute the full maximal graph using the low-band estimate and
a higher energy graph of the same column. -/
theorem rareReturn_power_of_low_and_high {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {R p q D K : ℝ} (hR : 0 ≤ R) (hpq : p ≤ q)
    {v : H.E} (hLow : E.graphBound p (E.P (Set.Icc 0 R) v) D)
    (hHigh : E.graphBound q v K) :
    E.graphBound p v (D + (1+R)^(p-q) * K) := by
  let S := Set.Icc (0 : ℝ) R
  have hS : MeasurableSet S := measurableSet_Icc
  obtain ⟨u, hu, huD⟩ := hLow
  obtain ⟨w, hw, hwK⟩ := rareReturn_complement_power E hE hR hpq hHigh
  have hProj (T : Set ℝ) (hT : MeasurableSet T) : Graph (E.mult (ind T)) v (E.P T v) := by
    rw [← boundedInd E hT]
    exact graphBounded E (indBB hT) v
  have h₁ := (graphProduct (indBB hS).1 (powerMeas p) (hProj S hS)).mp hu
  have h₂ := (graphProduct (indBB hS.compl).1 (powerMeas p) (hProj Sᶜ hS.compl)).mp hw
  have hsum := graphAdd ((powerMeas p).mul (indBB hS).1)
    ((powerMeas p).mul (indBB hS.compl).1) h₁ h₂
  have hSym : powerSymbol p * ind S + powerSymbol p * ind Sᶜ = powerSymbol p := by
    funext e
    by_cases he : e ∈ S <;> simp [ind, he]
  rw [hSym] at hsum
  exact ⟨u+w, hsum, (norm_add_le _ _).trans (add_le_add huD hwK)⟩

/-- Balance the low and complementary upper bounds by choosing a common
cutoff from the ratio of the high-order bound and the low-band prefactor. -/
theorem rareReturn_power_interpolate_split {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {p q B K : ℝ} (hq : 0 < q) (hpq : p ≤ q)
    (hB : 0 < B) (hBK : B ≤ K) {v : H.E}
    (hLow : ∀ R ≥ (0 : ℝ), E.graphBound p (E.P (Set.Icc 0 R) v) ((1+R)^p * B))
    (hHigh : E.graphBound q v K) :
    E.graphBound p v (2 * B * (K/B)^(p/q)) := by
  let M := K/B
  have hK : 0 < K := hB.trans_le hBK
  have hM : 0 < M := div_pos hK hB
  have hM₁ : 1 ≤ M := (le_div_iff₀ hB).mpr (by simpa only [one_mul] using hBK)
  let U := M^(q⁻¹)
  have hU₁ : 1 ≤ U := Real.one_le_rpow hM₁ (inv_nonneg.mpr hq.le)
  have hU : 0 < U := zero_lt_one.trans_le hU₁
  let R := U-1
  have hR : 0 ≤ R := sub_nonneg.mpr hU₁
  have hEq : 1+R = U := by dsimp [R]; ring
  obtain ⟨y, hy, hNorm⟩ := rareReturn_power_of_low_and_high E hE hR hpq (hLow R hR) hHigh
  refine ⟨y, hy, hNorm.trans_eq ?_⟩
  have hUq : U^q = M := by
    dsimp only [U]
    rw [← Real.rpow_mul hM.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hUp : U^p = M^(p/q) := by
    dsimp only [U]
    rw [← Real.rpow_mul hM.le, div_eq_mul_inv, mul_comm]
  rw [hEq, Real.rpow_sub hU, hUq, hUp]
  dsimp [M]
  field_simp
  ring

private theorem restrict_sub_vacuum_law {H : Hilbert} {h : ℝ} (F : Fock H h) (v : H.E) :
    (F.charge.law v).restrict ({0} : Set Four)ᶜ =
      (F.charge.law (v-F.o)).restrict ({0} : Set Four)ᶜ := by
  let A := F.charge
  let Z := ({0} : Set Four)ᶜ
  have hZ : MeasurableSet Z := (measurableSet_singleton _).compl
  let := A.finite v
  let := A.finite (v-F.o)
  apply finiteMeasureExt
  intro s hs
  have hz : A.P (s ∩ Z) F.o = 0 := by
    apply (lawZero A (hs.inter hZ) F.o).mp
    apply measure_mono_null Set.inter_subset_right
    change A.law F.o {p | ¬ p = 0} = 0
    rw [← ae_iff]
    exact vacuum_charge_ae F
  rw [measureReal_def, measureReal_def, Measure.restrict_apply hs, Measure.restrict_apply hs,
    ← measureReal_def, ← measureReal_def, A.mass _ _ (hs.inter hZ),
    A.mass _ _ (hs.inter hZ), map_sub, hz, sub_zero]

/-- A Borel test vanishing at zero sees only the physical exit difference
from vacuum. Its integral is quadratic in the half-order charge graph. -/
theorem rareReturn_offVacuum_test_bound {H : Hilbert} {h j D : ℝ} (F : Fock H h)
    (hh : 0 < h) {v : H.E}
    (hGraph : F.energy.graphBound (j/2) (v-F.o) D)
    {a : Four → ℂ} (ha : BorelWeight j a) (ha₀ : a 0 = 0) :
    Integrable a (F.charge.law v) ∧ ‖∫ p, a p ∂F.charge.law v‖ ≤ D^2 := by
  let E := F.energy
  let A := F.charge
  let Z := ({0} : Set Four)ᶜ
  have hZ : MeasurableSet Z := (measurableSet_singleton _).compl
  have haI : Z.indicator a = a := by
    funext p
    by_cases hp : p = 0 <;> simp [Z, hp, ha₀]
  have hLaw := restrict_sub_vacuum_law F v
  obtain ⟨u, hu, huD⟩ := hGraph
  have hZero : Graph (E.power (j/2)) (0 : H.E) 0 := by
    exact graphMem.mpr (E.power (j/2)).graph.zero_mem
  have hu' : Graph (E.power (j/2)) (v-F.o-0) u := by simpa only [sub_zero] using hu
  obtain ⟨hi, _, hbound⟩ := charge_difference_half F hh hZero hu' ha
  have hI : Integrable a (A.law (v-F.o)) := hi
  have hRestricted : IntegrableOn a Z (A.law (v-F.o)) := hI.integrableOn
  change Integrable a ((A.law (v-F.o)).restrict Z) at hRestricted
  rw [← hLaw] at hRestricted
  have hExit : Integrable a (A.law v) := by
    rw [← haI]
    exact (integrable_indicator_iff hZ).mpr hRestricted
  have he : (∫ p, a p ∂A.law v) = ∫ p, a p ∂A.law (v-F.o) := by
    calc
      _ = ∫ p, a p ∂(A.law v).restrict Z := by rw [← integral_indicator hZ, haI]
      _ = ∫ p, a p ∂(A.law (v-F.o)).restrict Z := by rw [hLaw]
      _ = _ := by rw [← integral_indicator hZ, haI]
  refine ⟨hExit, ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans huD
  rw [he]
  have hzero : A.law (0 : H.E) = 0 := by
    let := A.finite (0 : H.E)
    apply finiteMeasureExt
    intro s hs
    rw [A.mass _ _ hs]
    simp
  rw [hzero, integral_zero_measure, sub_zero, norm_zero, mul_zero, add_zero] at hbound
  exact hbound.trans (by simpa only [pow_two] using mul_le_mul huD huD (norm_nonneg _) hD)

private theorem assigned_spectral_vacuum {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) : x.energyMap x.o = x.F.o := by
  have hVac : x.o = x.F.o := x.Q.vacuum
  have hP := (f.symmetries f.particle (by simp)).1
  have hR := (f.symmetries f.radial (by simp)).1
  rw [hf.1, hVac, LinearIsometryEquiv.trans_apply,
    f.particle.symm_apply_eq.mpr hP.symm, hR]

set_option maxHeartbeats 1100000 in
/-- A higher graph in the actual laboratory energy resolution suffices
for a weighted estimate of the exact scaled joint-charge law off zero.
The displayed low-band contribution retains the two installed chart
defects. The laboratory-to-comoving loss is explicit. -/
theorem rareReturn_twoKick_offVacuum_of_physical_high {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z))
    {L : ℝ} (hL : 0 < L) (T b : ℝ) {j q R K : ℝ}
    (hj : 0 ≤ j) (hq : j/2 ≤ q) (hR : 0 ≤ R)
    (hHigh : x.D.energy.graphBound q (exitRun w (closingPulse c T z hz) L b x.o - x.o) K)
    {a : Four → ℂ} (ha : BorelWeight j a) (ha₀ : a 0 = 0) :
    let d := closingPulse c T z hz
    let g := (L*b) • dilate L (amplitude c.hbar z)
    let f₂ := freeFlight (L*T) g
    let U := x.J.trans x.energyMap
    let v := S.displacement g S.vac - S.vac
    let v₂ := S.displacement f₂ S.vac - S.vac
    let C := (Real.sqrt ((A.form (shift g)).moment B) +
        Real.sqrt ((A.form (shift f₂)).moment B)) * |(-1 : ℝ)/c.hbar| +
      ‖U v-v‖ + ‖U v₂-v₂‖
    Integrable a (scaledLaw w d L b) ∧
      ‖∫ p, a p ∂scaledLaw w d L b‖ ≤
        ((1+R)^(j/2) * C + (1+R)^(j/2-q) * ((max 1 L)^q * K))^2 := by
  let d := closingPulse c T z hz
  let V := x.energyMap.trans (x.F.scaling L).symm
  let u := exitRun w d L b x.o
  let err := u - x.o
  have hF : x.F = S.fock c.hbar := by rw [show x.F = x.θ.boundary.fock from rfl, hx]; rfl
  have hVac : V x.o = x.F.o := by
    change (x.F.scaling L).symm (x.energyMap x.o) = x.F.o
    rw [assigned_spectral_vacuum hAssigned]
    apply (x.F.scaling L).symm_apply_eq.mpr
    have h := scaling_vacuum x hL
    rwa [show x.o = x.F.o from x.Q.vacuum, eq_comm] at h
  obtain ⟨y, hy, hyn⟩ := hHigh
  have hLab : Graph (x.F.energy.power q) (x.energyMap err) (x.energyMap y) :=
    (transportPower (sharpReturn_energy_transport x) q _ _).mp hy
  have hj₂ : 0 ≤ j/2 := div_nonneg hj (by norm_num)
  have hComov : x.F.energy.graphBound q (V err) ((max 1 L)^q * K) := by
    have hq₀ : 0 ≤ q := hj₂.trans hq
    change x.F.energy.graphBound q ((x.F.scaling L).symm (x.energyMap err)) _
    rw [hF] at hLab ⊢
    obtain ⟨z', hz', hz'n⟩ := sharpReturn_inverseScaling_power c S hL hq₀ hLab
    refine ⟨z', hz', hz'n.trans ?_⟩
    rw [x.energyMap.norm_map]
    exact mul_le_mul_of_nonneg_left hyn (Real.rpow_nonneg (by positivity) _)
  have hLow := rareReturn_twoKick_energyBand_wick_bound hAssigned w A S B hx z hz T hL b
    hj₂ hR
  have hPower := rareReturn_power_of_low_and_high x.F.energy (freeOrbit x.F c.quantum).positive
    hR hq hLow hComov
  have he : V err = V u - x.F.o := by rw [map_sub, hVac]
  rw [he] at hPower
  have h := rareReturn_offVacuum_test_bound x.F c.quantum hPower ha ha₀
  have hLaw : scaledLaw w d L b = x.F.charge.law (V u) :=
    scaled_exit_law w d S hF hL b
  rw [← hLaw] at h
  exact h

end QG.Scalar.Fields
