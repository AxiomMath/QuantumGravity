import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtract
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy

/-! A single uncompressed shell on a vector at an adjustable energy scale.
The dyadic ratio four leaves a geometric series after two input powers. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private idealColourCut_energy_interval
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy

variable {H : Hilbert} {c : Constants} {S : Sectors H}

theorem pulse_scaled_energy_graph (S : Sectors H) (c : Constants) (l p : ℝ) (u y : H.E) :
    Graph ((S.fock (l*c.hbar)).energy.power p) u y ↔
      Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol p (l*e)) u y := by
  have h : Measurable (fun e : ℝ => powerSymbol p (l*e)) := (powerMeas p).comp (by fun_prop)
  change Graph ((S.fock (l*c.hbar)).energy.mult (powerSymbol p)) u y ↔ _
  rw [S.energy_graph (powerMeas p), S.energy_graph h]
  simp only [freeTotal_time, Finset.mul_sum, mul_assoc]

private theorem pulse_contact_truncation (E : Spectrum H) (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) (v : H.E) :
    Tendsto (fun k => E.P (Iic (a k)) v) atTop (𝓝 v) := by
  have h := boundedTendsto E (l := (atTop : Filter ℕ)) (u := fun n => ind (Iic (a n)))
    (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
  rw [boundedOne E v] at h
  simp_rw [boundedInd E measurableSet_Iic] at h
  refine h (Eventually.of_forall fun n => ae_of_all _ fun e => ?_) (ae_of_all _ fun e => ?_)
  · by_cases he : e ∈ Iic (a n) <;> simp [ind, he]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually_ge_atTop e] with k hk
    simp [ind, hk]

/-- Truncation at increasing physical energies approximates every column
of the uncompressed graph, simultaneously in the two indicated norms. -/
theorem IdealColourGraphBound.truncation
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} (hT : IdealColourGraphBound S c T)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (v : (idealColourEnergyPower S c).domain) :
    ∃ V : ℕ → (idealColourEnergyPower S c).domain,
      (∀ n, (V n : H.E) = (S.fock c.hbar).energy.P (Iic (a n)) v) ∧
      Tendsto (fun n => T (V n)) atTop (𝓝 (T v)) := by
  let E := (S.fock c.hbar).energy
  let z := idealColourEnergyPower S c v
  have hz : Graph (E.power 253) (v : H.E) z := ⟨v.property,rfl⟩
  have hPart (n : ℕ) := projectionGraph (measurableSet_Iic (a := a n)) (powerMeas 253) hz
  let V (n : ℕ) : (E.power 253).domain := ⟨_, (hPart n).1⟩
  refine ⟨V, fun _ => rfl, ?_⟩
  have hV (n : ℕ) : (E.power 253).toFun (V n) = E.P (Iic (a n)) z := (hPart n).2
  obtain ⟨C,_,hBound⟩ := hT
  have hTop : Tendsto (fun n => C * (‖E.P (Iic (a n)) v - (v : H.E)‖ +
      ‖E.P (Iic (a n)) z - z‖)) atTop (𝓝 0) := by
    have hu := tendsto_iff_norm_sub_tendsto_zero.mp (pulse_contact_truncation E a ha v)
    have hw := tendsto_iff_norm_sub_tendsto_zero.mp (pulse_contact_truncation E a ha z)
    simpa only [add_zero,mul_zero] using (hu.add hw).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [← map_sub]
  refine (hBound (V n-v)).trans_eq ?_
  change C * (‖((V n-v : (E.power 253).domain) : H.E)‖ + ‖(E.power 253).toFun (V n - v)‖) = _
  rw [map_sub,hV]
  rfl

private theorem pulse_contact_piece {l : ℝ} (hl : 0 < l)
    {v z : H.E} (hz : Graph ((S.fock (l*c.hbar)).energy.power 2) v z)
    {a d : ℝ} (ha : 0 < a) :
    ‖(S.fock c.hbar).energy.P (Ioc (a^2/l) d) v‖ ≤ (a^4)⁻¹ * ‖z‖ := by
  let I := Ioc (a^2/l) d
  have hm : Measurable (fun e : ℝ => powerSymbol 2 (l*e)) := (powerMeas 2).comp (by fun_prop)
  have hv := (pulse_scaled_energy_graph S c l 2 _ _).mp hz
  have hBound (e : ℝ) : ‖ind I e‖ ≤ (a^4)⁻¹ * ‖powerSymbol 2 (l*e)‖ := by
    by_cases he : e ∈ I
    · have hA : a^2 ≤ l*e := by rw [mul_comm]; exact (div_le_iff₀ hl).mp he.1.le
      have h : 0 ≤ 1+l*e := by linarith [sq_nonneg a]
      rw [show ind I e = 1 by simp [ind,he], norm_one, powerSymbol, Real.rpow_two,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div]
      refine (one_le_div (by positivity)).mpr ?_
      rw [show a^4 = (a^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg a) (by linarith) _
    · rw [show ind I e = 0 by simp [ind, he], norm_zero]
      positivity
  obtain ⟨u,hu,hn⟩ := graphOfDomination (indBB (measurableSet_Ioc (a := a^2/l) (b := d))).1
    hm hv (by positivity : 0 ≤ (a^4)⁻¹) (ae_of_all _ hBound)
  rw [graphUnique hu (graphBounded _ (indBB measurableSet_Ioc) v), boundedInd _ measurableSet_Ioc] at hn
  exact hn

/-- The constant A includes the inverse shell radius and stage cost. -/
def PulseContactCap (S : Sectors H) (c : Constants)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (r A : ℝ) : Prop :=
  ∀ {D : ℝ}, 1 ≤ D → ∀ v : (idealColourEnergyPower S c).domain,
    (S.fock c.hbar).energy.P (Iic (D/r)) v = (v : H.E) →
    ‖T v‖ ≤ A * D^(3/2:ℝ) * ‖(v : H.E)‖

private theorem contact_dyad_power {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    (d*((2:ℝ)^n)^2)^(3/2:ℝ) = d^(3/2:ℝ)*((2:ℝ)^n)^3 := by
  rw [Real.mul_rpow hd (sq_nonneg _), ← Real.rpow_natCast ((2:ℝ)^n) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

set_option maxHeartbeats 1100000 in
/-- Restrict the input to successively larger energy bands at scale l.
This bound is uniform even when the shell radius r is much larger than l. -/
theorem PulseContactCap.ball
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {r A l : ℝ}
    (h : PulseContactCap S c T r A) (hT : IdealColourGraphBound S c T)
    (hl : 0 < l) (hr : l ≤ r) (hA : 0 ≤ A)
    (v : (idealColourEnergyPower S c).domain) {B : ℝ}
    (hv : (S.fock (l*c.hbar)).energy.graphBound 2 v B) :
    ‖T v‖ ≤ 17 * A * (r/l)^(3/2:ℝ) * B := by
  let E := (S.fock c.hbar).energy
  have hr₀ := hl.trans_le hr
  let d := r/l
  have hd : 1 ≤ d := (one_le_div hl).mpr hr
  have hd₀ := zero_le_one.trans hd
  let a (n : ℕ) := ((2:ℝ)^n)^2/l
  have ha : Tendsto a atTop atTop := by
    have hN : Tendsto (fun n : ℕ => (4:ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have he (n : ℕ) : a n = (4:ℝ)^n/l := by
      dsimp only [a]
      rw [← pow_mul, mul_comm n, pow_mul]
      norm_num
    simp_rw [show a = _ from funext he]
    exact hN.atTop_div_const hl
  obtain ⟨V,hV,hLim⟩ := hT.truncation a ha v
  obtain ⟨z,hz,hn⟩ := hv
  have hvN := (powerExpansive (S.energyScale (mul_pos hl c.quantum)).nonnegative
    (by norm_num : (0:ℝ) ≤ 2) hz).trans hn
  have hB := (norm_nonneg _).trans hn
  let K := A * d^(3/2:ℝ) * B
  have hK : 0 ≤ K := by unfold K; positivity
  have hCut (n : ℕ) (u : (idealColourEnergyPower S c).domain)
      (hu : E.P (Iic (a n)) u = (u : H.E)) :
      ‖T u‖ ≤ A * (d^(3/2:ℝ)*((2:ℝ)^n)^3) * ‖(u:H.E)‖ := by
    rw [← contact_dyad_power hd₀]
    refine h (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (one_le_pow₀ (by norm_num)))) u ?_
    rwa [show d*((2:ℝ)^n)^2/r = a n by dsimp only [d,a]; field_simp]
  have h0 : ‖T (V 0)‖ ≤ K := by
    have hFirst : E.P (Iic (a 0)) (V 0) = (V 0 : H.E) := by
      rw [hV]
      change (E.P (Iic (a 0)) * E.P (Iic (a 0))) v = _
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    refine (hCut 0 _ hFirst).trans ?_
    simp only [pow_zero,one_pow,mul_one,hV]
    exact mul_le_mul_of_nonneg_left ((reached_projection_contract E measurableSet_Iic _).trans hvN)
      (by positivity)
  have hStep (n : ℕ) : ‖T (V (n+1)) - T (V n)‖ ≤ 8*K*(1/2:ℝ)^n := by
    let I := Ioc (a n) (a (n+1))
    have hmono : a n ≤ a (n+1) := by unfold a; gcongr; norm_num; omega
    have hDif : ((V (n+1)-V n : (idealColourEnergyPower S c).domain) : H.E) = E.P I v := by
      rw [Submodule.coe_sub,hV,hV,← idealColourCut_energy_interval E hmono]
      abel
    have hCutV : E.P (Iic (a (n+1))) (V (n+1)-V n : (idealColourEnergyPower S c).domain) =
        ((V (n+1)-V n : (idealColourEnergyPower S c).domain) : H.E) := by
      rw [hDif]
      change (E.P (Iic (a (n+1))) * E.P I) v = _
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Ioc,
        inter_eq_right.mpr (show I ⊆ Iic (a (n+1)) from fun _ he => he.2)]
    have hPart := hCut (n+1) _ hCutV
    rw [map_sub,hDif] at hPart
    have hn' : ‖E.P I v‖ ≤ (((2:ℝ)^n)^4)⁻¹*B :=
      (pulse_contact_piece hl hz (by positivity : (0:ℝ) < 2^n)).trans
        (mul_le_mul_of_nonneg_left hn (by positivity))
    refine hPart.trans ((mul_le_mul_of_nonneg_left hn' (by positivity)).trans_eq ?_)
    rw [pow_succ, one_div, inv_pow]
    dsimp only [K]
    have ht : (2:ℝ)^n ≠ 0 := by positivity
    field_simp
    ring
  have hFin (n : ℕ) : ‖T (V n)‖ ≤ K + 16*K*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add (hStep n) ih).trans_eq (by
        rw [pow_succ]; ring))
  apply le_of_tendsto hLim.norm
  refine Eventually.of_forall fun n => (hFin n).trans ?_
  change _ ≤ 17*A*d^(3/2:ℝ)*B
  calc
    _ ≤ K + 16*K*1 := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by unfold K; ring

end QG.Scalar.Dynamics.Radiation
