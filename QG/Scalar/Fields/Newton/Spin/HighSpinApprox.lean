import QG.Scalar.Fields.Newton.Spin.HighSpinRemove
import QG.Scalar.Fields.Newton.Spin.HighSpinFinite

/-! Truncate the moving polynomial at a fixed degree on the
original column. Only the ordinary free-energy radius is charged. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (OrbitLabels)
open Scattering.RadialRegistration (base)
open private sqrt_pow_nn from QG.Scalar.Scattering.Collision.Occupation.DysonWeights

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem high_spin_error (k : ℕ) {l D R ξ : ℝ}
    (hl : 1 ≤ l) (hD : 0 ≤ D) (hR : 1 ≤ R) (hLarge : (k:ℝ)+3 ≤ l^(ξ/2)) :
    l*((l^(k+1))⁻¹*D) + ((l^k)⁻¹*D +
      (l^(ξ/2)*(l⁻¹)^k*Real.sqrt (R^k)*D + k*l*((l^(k+1))⁻¹*D))) ≤
      l^ξ * (l⁻¹*Real.sqrt R)^k*D := by
  have hl₀ := zero_lt_one.trans_le hl
  let b := (l⁻¹)^k*D
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg (inv_nonneg.mpr hl₀.le) _) hD
  have hRoot : 1 ≤ Real.sqrt (R^k) := Real.one_le_sqrt.mpr (one_le_pow₀ hR)
  have hSmall : l*((l^(k+1))⁻¹*D) = b := by
    dsimp only [b]
    rw [pow_succ,inv_pow]
    field_simp
  have hCost : (k:ℝ)+2+l^(ξ/2) ≤ l^ξ := by
    have hTwo : l^(ξ/2) * l^(ξ/2) = l^ξ := by rw [← Real.rpow_add hl₀,add_halves]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hSmall,mul_assoc (k:ℝ) l,hSmall,← inv_pow,mul_pow,← sqrt_pow_nn (zero_le_one.trans hR)]
  calc
    _ = ((k:ℝ)+2)*b + l^(ξ/2)*(Real.sqrt (R^k)*b) := by dsimp only [b]; ring
    _ ≤ ((k:ℝ)+2)*(Real.sqrt (R^k)*b) + l^(ξ/2)*(Real.sqrt (R^k)*b) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb hRoot) (by positivity)) le_rfl
    _ = ((k:ℝ)+2+l^(ξ/2))*(Real.sqrt (R^k)*b) := (add_mul ..).symm
    _ ≤ l^ξ*(Real.sqrt (R^k)*b) := mul_le_mul_of_nonneg_right hCost (by positivity)
    _ = _ := by dsimp only [b]; ring

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {L R D a C d : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → Amp}
    {Z : ℕ → Op completedHilbert}

set_option quotPrecheck false in
local notation "lab(" n ")" =>
  (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) :
    Unitary completedHilbert completedHilbert)
set_option quotPrecheck false in
local notation "cut(" n ")" => (E).P (Iic (a n))

/-- The coefficient at degree k is the first omitted term. The
constant in the estimate can be any positive power of L. -/
theorem high_spin_approx {A : ℕ → ℕ → EndJ} {v : ℕ → Core} (hL : Tendsto L atTop atTop)
    (hy : OrbitLabels c L y) (hv : BroadInputs (base c) L R D (fun n => (v n).val))
    (hEdge : ∀ᶠ n in atTop, L n*xNorm 0 (y n)^2 + L n^(9/10:ℝ) ≤ a n)
    (hBound : ∀ᶠ n in atTop, ‖Z n‖ ≤ L n)
    (hA : ∀ᶠ n in atTop, ∀ q ≤ N n, ∀ b : ℝ, 0 ≤ b → ∀ w : Core,
      (E).P (Iic b) w.val = w.val →
      (E).P (Iic (b+d n)) (A n q w).val = (A n q w).val ∧
        ‖(A n q w).val‖ ≤ C n*Real.sqrt ((1+b)^q)*‖w.val‖)
    (hZero : ∀ᶠ n in atTop, ∀ q > N n, A n q = 0)
    (hNonneg : ∀ᶠ n in atTop, 0 ≤ d n ∧ 0 ≤ C n)
    (hd : ∀ η > (0:ℝ), ∀ᶠ n in atTop, d n ≤ (L n)^η)
    (hC : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ((N n:ℝ)+1)*C n ≤ (L n)^η)
    (hEval : ∀ᶠ n in atTop, ∀ w : Core,
      cut(n) (Z n (lab(n) w.val)) = cut(n) (lab(n)
        ((∑ q ∈ Finset.range (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q) w).val))
    (k : ℕ)
    (hLow : ∀ᶠ n in atTop, ∀ q < k, ∀ {B : ℝ}, ∀ w : Core,
      HighBall E (q+2) (R n) B w.val →
        HighBall E 0 (R n) (L n * Real.sqrt (R n^q) * B) (A n q w).val)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop,
      let B := ∑ q ∈ Finset.range k, (((L n)⁻¹:ℝ):ℂ)^q • A n q
      let V : Unitary completedHilbert completedHilbert := lab(n)
      ‖(cut(n)*Z n*cut(n)) (V (v n).val) - V (B (v n)).val‖ ≤
        (L n)^ξ * ((L n)⁻¹*Real.sqrt (R n))^k * D n := by
  obtain ⟨w,hw,hCap,hErr⟩ := high_incident_ball hL hv
  obtain ⟨hFull,hTail⟩ := high_spin_remove (A := A) (v := w) hL hy hw hCap hEdge hBound
    hA hNonneg hd hC hEval
  have hGrowth := ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop ((k:ℝ)+3)
  filter_upwards [hL.eventually_ge_atTop 1,hGrowth,hv.1,hBound,hErr (k+1) (k+2),
    hFull k,(hTail k (ξ/2) (half_pos hξ)).1,hLow,hZero] with n hl hg hin hb he hx ht hp h0
  intro B V
  let P := cut(n)
  let T := P*Z n*P
  let F := ∑ q ∈ Finset.range (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q
  have hR := hin.1
  have hD := (norm_nonneg _).trans hin.2.2
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_le_one.trans hR
  have hRad : (L n)⁻¹*Real.sqrt (R n) ≤ 1 := by
    rw [inv_mul_le_iff₀ hl₀,mul_one,Real.sqrt_le_left hl₀.le]
    exact hin.2.1.trans (by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hDiff : ‖T (V (v n).val) - T (V (w n).val)‖ ≤ L n * (((L n)^(k+1))⁻¹ * D n) := by
    rw [← map_sub,← map_sub]
    have hPr (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
      (fromSpectral E).toEvents.contract measurableSet_Iic u
    exact (hPr _).trans (((Z n).le_of_opNorm_le hb _).trans
      (mul_le_mul_of_nonneg_left ((hPr _).trans ((V.norm_map _).trans_le he.norm)) hl₀.le))
  have hFullN : ‖T (V (w n).val) - V (F (w n)).val‖ ≤ ((L n)^k)⁻¹ * D n := by
    simpa only [Nat.Ico_zero_eq_range] using! hx
  have hRest : ‖V (F (w n)).val - V (B (w n)).val‖ ≤
      (L n)^(ξ/2) * ((L n)⁻¹)^k * Real.sqrt ((R n)^k) * D n := by
    rw [← map_sub,V.norm_map]
    dsimp only [F]
    rw [high_spin_split (A n) (L n)⁻¹ (N n) k h0,LinearMap.add_apply,Submodule.coe_add,
      add_sub_cancel_left]
    exact ht.2.2
  have hKept : ‖V (B (w n)).val - V (B (v n)).val‖ ≤
      (k:ℝ) * L n * (((L n)^(k+1))⁻¹ * D n) := by
    rw [norm_sub_rev,← map_sub,V.norm_map,← Submodule.coe_sub,← map_sub]
    have hP := high_spin_finite (G := E) (A n) (inv_nonneg.mpr hl₀.le) hl₀.le hR hRad 0 k 0
      (v n-w n) ((norm_nonneg _).trans he.norm)
      (fun q hq => hp q hq _ (he.lower (by omega)))
    simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using hP.norm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T (V (w n).val)) _).trans
    ((add_le_add hDiff ((norm_sub_le_norm_sub_add_norm_sub _ (V (F (w n)).val) _).trans
      (add_le_add hFullN ((norm_sub_le_norm_sub_add_norm_sub _ (V (B (w n)).val) _).trans
        (add_le_add hRest hKept))))).trans ?_)
  exact high_spin_error k hl hD hR hg

end QG.Scalar.Fields
