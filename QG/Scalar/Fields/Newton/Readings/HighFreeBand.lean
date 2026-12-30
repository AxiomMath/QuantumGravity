import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut

/-! The free graph and reciprocal weights on a moving incident band.
Only powers of the free energy are charged on the incoming column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private orbit_lab_moment from QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem high_band_graph {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {B : Set ℝ} (hB : MeasurableSet B) {u v z : H.E}
    (hv : Graph (E.power 2) u v) (hz : E.P B z = z) :
    ∃ w, Graph E.operator u w ∧ ‖w - E.P B w‖ ^ 2 ≤ ‖u-z‖ * ‖v‖ := by
  let P := E.P Bᶜ
  have hOff : P z = 0 := by
    have h := newton_projection_compl E hB z
    rw [hz, add_eq_left] at h
    exact h
  have hCost (x : H.E) : ‖P x‖ ≤ ‖x‖ :=
    (fromSpectral E).toEvents.contract hB.compl x
  have hu : ‖P u‖ ≤ ‖u-z‖ := by
    simpa only [map_sub, hOff, sub_zero] using hCost (u-z)
  have hSecond : Graph (E.power 2) (P u) (P v) := by
    unfold P
    rw [← boundedInd E hB.compl]
    exact boundedPreserves (powerMeas 2) (indBB hB.compl) hv
  obtain ⟨x, hx, hxN⟩ := powerMidpoint hE (by norm_num : (0:ℝ) ≤ 2)
    ((powerZero E (P u) (P u)).mpr rfl) hSecond
  rw [show ((0:ℝ)+2)/2 = 1 by norm_num] at hx
  have hWeight : ∀ᵐ e ∂E.law (P u), ‖freq e‖ ≤ 1 * ‖powerSymbol 1 e‖ := by
    filter_upwards [positiveAE hE (P u)] with e he
    simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, one_mul,
      Real.norm_of_nonneg he, Real.norm_of_nonneg (add_nonneg zero_le_one he)]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨a, ha, haN⟩ := graphOfDomination freqMeas (powerMeas 1) hx zero_le_one hWeight
  obtain ⟨w, hw, _⟩ := powerMono hE (by norm_num : (1:ℝ) ≤ 2) hv
  have hw' : Graph E.operator u (w-u) := (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have hPw : Graph E.operator (P u) (P (w-u)) := by
    unfold P
    rw [← boundedInd E hB.compl]
    exact boundedPreserves freqMeas (indBB hB.compl) hw'
  refine ⟨w-u, hw', ?_⟩
  have heq : w-u - E.P B (w-u) = P (w-u) :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (newton_projection_compl E hB _).symm)
  rw [heq, graphUnique hPw ha]
  rw [one_mul] at haN
  exact (pow_le_pow_left₀ (norm_nonneg _) haN 2).trans
    (hxN.trans (mul_le_mul hu (hCost _) (norm_nonneg _) (norm_nonneg _)))

private theorem high_band_inverse {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {u z : H.E} {d : ℝ} (hd : 0 ≤ d) (hz : E.P (Icc (d/2) (2*d)) z = z) (k : ℕ) :
    ∃ a, Graph (E.mult fun e => (((1+e)^k)⁻¹ : ℝ)) u a ∧
      ‖a‖ ≤ ‖u-z‖ + ((1+d/2)^k)⁻¹ * ‖z‖ := by
  let g (e : ℝ) : ℂ := (((1+e)^k)⁻¹ : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  have apply {x : H.E} {s : ℝ} (hs : 0 ≤ s) (hx : ∀ᵐ e ∂E.law x, s ≤ e) :
      ∃ y, Graph (E.mult g) x y ∧ ‖y‖ ≤ ((1+s)^k)⁻¹ * ‖x‖ := by
    refine graphOfDomination hg bbOne.1 (graphOne E x) (by positivity) ?_
    filter_upwards [hx] with e he
    have he' : 0 ≤ 1+e := by linarith
    simp only [g, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg he' k)),
      Pi.one_apply, norm_one, mul_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have hlaw : ∀ᵐ e ∂E.law z, d/2 ≤ e := by
    rw [← hz, projLaw E measurableSet_Icc]
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ he => he.1
  obtain ⟨a, ha, haN⟩ := apply le_rfl (positiveAE hE (u-z))
  obtain ⟨b, hb, hbN⟩ := apply (by positivity) hlaw
  simp only [add_zero, one_pow, inv_one, one_mul] at haN
  have h : Graph (E.mult g) (u-z+z) (a+b) :=
    graphMem.mpr ((E.mult g).graph.add_mem (graphMem.mp ha) (graphMem.mp hb))
  rw [sub_add_cancel] at h
  exact ⟨a+b,h,(norm_add_le _ _).trans (add_le_add haN hbN)⟩

private theorem high_band_width :
    ∀ᶠ l : ℝ in atTop, ∀ d : ℝ, l^(99/100:ℝ)/4 ≤ d →
      l^(9/10:ℝ) ≤ d/2 ∧ l ≤ (1+d/2)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 9/100 by norm_num)).eventually_ge_atTop 8]
    with l hl hLarge d hd
  have hl₀ := zero_lt_one.trans_le hl
  have hWidth : l^(9/10:ℝ) ≤ d/2 := by
    have h := mul_le_mul_of_nonneg_left hLarge (Real.rpow_nonneg hl₀.le (9/10))
    rw [← Real.rpow_add hl₀, show (9/10:ℝ)+9/100 = 99/100 by norm_num] at h
    linarith only [h,hd]
  refine ⟨hWidth, ?_⟩
  calc
    l = l^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ l^((9/10:ℝ)*↑(2:ℕ)) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(9/10:ℝ))^2 := Real.rpow_mul_natCast hl₀.le _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hWidth]) _

private theorem high_band_cost {l d C D : ℝ} (hl : 2 ≤ l) (hC : C ≤ l)
    (hD : 0 ≤ D) (hd : l ≤ (1+d/2)^2) (k : ℕ) :
    let t := 2*(k+2)
    ((l^t)⁻¹ * D) * (C*D*l^2) ≤ ((l^k)⁻¹ * D)^2 ∧
    (l^t)⁻¹ * D + ((1+d/2)^(2*(k+1)))⁻¹ * D ≤ (l^k)⁻¹ * D := by
  intro t
  have h₁ : 1 ≤ l := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  constructor
  · calc
      _ ≤ ((l^t)⁻¹ * D) * (l^2 * D * l^2) := by
        have hC₂ := hC.trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
        gcongr
      _ = _ := by
        rw [show t = k*2+4 by unfold t; omega, pow_add, pow_mul, mul_inv_rev]
        field_simp
  · have hA : (l^t)⁻¹ ≤ (l^(k+1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by dsimp [t]; omega))
    have hB : ((1+d/2)^(2*(k+1)))⁻¹ ≤ (l^(k+1))⁻¹ := by
      rw [pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h₀.le hd _)
    calc
      _ ≤ (l^(k+1))⁻¹ * D + (l^(k+1))⁻¹ * D := by gcongr
      _ = 2 * ((l^(k+1))⁻¹ * D) := (two_mul _).symm
      _ ≤ l * ((l^(k+1))⁻¹ * D) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by
        rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h₀.ne', one_mul]

/-- The centred laboratory band pays both the remote-shell graph
and the free weight required for the two roundings of the trial.
The order of the inverse can increase with the requested precision. -/
theorem high_free_band {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      (L n)^(99/100:ℝ)/4 ≤ d →
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let E := (base c).F.energy
      (∃ w, Graph E.operator u w ∧
        ‖w - E.P (Icc (d/2) (2*d)) w‖ ≤ ((L n)^k)⁻¹ * D n) ∧
      ∃ a, Graph (E.mult fun e => (((1+e)^(2*(k+1)))⁻¹ : ℝ)) u a ∧
        ‖a‖ ≤ ((L n)^k)⁻¹ * D n := by
  let t := 2*(k+2)
  have ht : 0 < (t : ℝ) := by unfold t; positivity
  obtain ⟨C,_,moment⟩ := orbit_lab_moment completedSectors rfl hL hy h 2
  filter_upwards [orbit_lab_band hL hy h ht, h.1, moment, hL.eventually high_band_width,
    hL.eventually_ge_atTop 2, hL.eventually_ge_atTop C] with n band hv graph width hl hc
  intro d hd u E
  have hl₀ : 0 < L n := by linarith
  have hd₀ : 0 ≤ d := (by positivity : 0 ≤ L n^(99/100:ℝ)/4).trans hd
  have hD := (norm_nonneg _).trans hv.2.2
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  obtain ⟨z, close, small, fix⟩ := band
  rw [Real.rpow_neg hl₀.le, Real.rpow_natCast] at close
  obtain ⟨w, hw, hwN⟩ := graph
  norm_num only [Nat.cast_ofNat] at hw
  obtain ⟨hwidth, hscale⟩ := width d hd
  let B := Icc (d/2) (2*d)
  let I := Icc (d - L n^(9/10:ℝ)) (d + L n^(9/10:ℝ))
  have hSub : I ⊆ B := Icc_subset_Icc (by linarith only [hwidth]) (by linarith only [hwidth,hd₀])
  have fixed : E.P B z = z := by
    change E.P I z = z at fix
    calc
      _ = (E.P B * E.P I) z := by change _ = E.P B (E.P I z); rw [fix]
      _ = _ := by rw [← E.inter _ _ measurableSet_Icc measurableSet_Icc, inter_eq_right.mpr hSub, fix]
  obtain ⟨h₁,h₂⟩ := high_band_cost hl hc hD hscale k
  obtain ⟨g, hg, hOff⟩ := high_band_graph hE measurableSet_Icc hw fixed
  obtain ⟨a, ha, hInv⟩ := high_band_inverse hE hd₀ fixed (2*(k+1))
  refine ⟨⟨g,hg,le_of_sq_le_sq (hOff.trans ?_) (by positivity)⟩, a,ha,hInv.trans ?_⟩
  · exact (mul_le_mul close hwN (norm_nonneg _) (by positivity)).trans h₁
  · exact (add_le_add close (mul_le_mul_of_nonneg_left small (by positivity))).trans h₂

end QG.Scalar.Fields
