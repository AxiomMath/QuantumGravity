import QG.Scalar.Fields.Newton.Cubic.NewtonKicks
import QG.Scalar.Fields.Newton.Cubic.ShortPathOpeningPower
import QG.Scalar.Laboratory.Paths.PathOpeningGraph

/-! The centered charge on each of the four actual load charts. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral
open private newton_second_graph from QG.Scalar.Fields.Newton.Cubic.NewtonKicks
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {c : Constants} {x : Realized c}

/-- The chart in the reset has the same opening as the zero-error column,
on arbitrary incident vectors of the indicated joint order. -/
theorem short_path_opening_face {F : Factors x} (hF : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    (l : Layout) (r : ℝ)
    (hsmall : ∀ i : Path, xNorm 6 (energyData c (jointLoad l r i)) < e.small) (p : ℕ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (i : Path) v y,
      Graph ((S.jointEnergy c.hbar 1).power (2*(p+1) : ℕ)) v y →
        ‖QG.Scalar.Laboratory.pathResetLoadChart S w l r ℓ i v - newtonUnplaced F A S B ℓ (jointLoad l r i) v‖ ≤
          (ℓ^p)⁻¹ * ‖y‖ := by
  apply eventually_all.mpr
  intro i
  let z := jointLoad l r i
  have hGood : Canonical.GoodFamily e ((fun u : Label => [(u,(0:ℝ))]) '' {z}) := by
    simpa only [image_singleton, zero_smul, add_zero] using
      newton_opening_strict_family e z 0 {0} isCompact_singleton
        (fun u _ => by simpa only [smul_zero, add_zero] using hsmall i)
  filter_upwards [newton_unplaced_error hF w e A S B hx hp hl {z} isCompact_singleton hGood p]
    with ℓ hℓ v y hy
  have hzero : momentumPulse 0 = 0 := by simp [momentumPulse]
  have hDil (f : Amp) : dilate ℓ (ℓ • f) = ℓ • dilate ℓ f := dilate_smul_amp ℓ ℓ f
  simpa only [QG.Scalar.Laboratory.pathResetLoadChart, LinearIsometryEquiv.trans_apply, load, Pi.zero_apply,
    hzero, add_zero, amplitude_smul_label, hDil, z] using hℓ z rfl v y hy

set_option maxHeartbeats 700000 in
private theorem short_path_opening_pair {H : Hilbert} {D : Spectrum H} (hD : D.nonnegative)
    {u v d : H.E} {ℓ b N : ℝ} (hℓ : 1 ≤ ℓ) (hLarge : 5 ≤ ℓ^(1/8 : ℝ))
    (hN : 0 < N) (hb : |b| ≤ ℓ^2)
    (hPow : D.graphBound 2 u (ℓ^5 * N))
    (hFace : ‖u-v‖ ≤ (ℓ^8)⁻¹ * N)
    (hd : Graph D.operator v d) (hPrice : ‖d-b • v‖ ≤ ℓ^(1/8 : ℝ)*N) :
    ∃ a, Graph D.operator u a ∧ ‖a-b • u‖ ≤ Real.sqrt (Real.sqrt ℓ) * N := by
  have hℓ₀ := zero_lt_one.trans_le hℓ
  let s := ℓ^(1/8 : ℝ)
  have hs : 5 ≤ s := hLarge
  have hRoot : Real.sqrt (Real.sqrt ℓ) = s^2 := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ₀.le,
      ← Real.rpow_mul_natCast hℓ₀.le]
    norm_num
  rw [hRoot]
  obtain ⟨g,k,hg,hk,hgN,hkN⟩ := newton_second_graph hD hPow
  have hr : rms D u b (s^2*N) := by
    apply newton_rms_of_pairing hg hk hd (mul_pos (pow_pos (by linarith : 0 < s) _) hN)
    · have hErr : |b| * ‖u-v‖ ≤ N := calc
        _ ≤ ℓ^8 * ((ℓ^8)⁻¹ * N) :=
          mul_le_mul (hb.trans (pow_le_pow_right₀ hℓ (by decide))) hFace
            (norm_nonneg _) (by positivity)
        _ = N := by field_simp
      refine (add_le_add hPrice hErr).trans_lt ?_
      change s*N+N < _
      rw [← add_one_mul, ← div_mul_eq_mul_div]
      exact mul_lt_mul_of_pos_right (by nlinarith) hN
    · have hCharge : ‖k‖ + |b| * ‖g‖ ≤ 6*ℓ^8*N := by
        refine (add_le_add hkN (mul_le_mul hb hgN (norm_nonneg _) (by positivity))).trans ?_
        calc
          _ = (4*ℓ^5 + 2*ℓ^7)*N := by ring
          _ ≤ (4*ℓ^8 + 2*ℓ^8)*N := by gcongr <;> norm_num
          _ = _ := by ring
      calc
        _ ≤ 6*ℓ^8*N * ((ℓ^8)⁻¹*N) :=
          mul_le_mul hCharge hFace (norm_nonneg _) (by positivity)
        _ = 6*N^2 := by field_simp
        _ ≤ (s^2*N)^2/2 := by
          rw [mul_pow, ← div_mul_eq_mul_div]
          have hs₂ : 25 ≤ s^2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨a,ha,haN⟩ := hr
  exact ⟨a, ha, haN.le⟩

/-- A single unplaced generator estimate suffices for the perturbed reset. The order 18
pays for both the eighth-order face and the actual second energy graph. The center is
shared by all residuals of a fixed path. -/
theorem short_path_opening_graph {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (A : Shear c) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {J : ℝ} (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    (l : Layout) (r : ℝ)
    (hsmall : ∀ i : Path, xNorm 6 (energyData c (jointLoad l r i)) < e.small)
    (hEntry : ∀ i : Path, ∃ m : ℕ, ∀ᶠ ℓ : ℝ in atTop, ∃ a : ℝ, |a| ≤ ℓ^2 ∧
      ∀ v y, Graph ((S.jointEnergy c.hbar 1).power m) v y →
        let P := newtonUnplaced F A S B ℓ (jointLoad l r i)
        ∃ z, Graph x.D.energy.operator (P v) z ∧ ‖z - a • P v‖ ≤ ℓ^(1/8 : ℝ) * ‖y‖) :
    QG.Scalar.Laboratory.PathOpeningGraph w S l r := by
  intro i
  obtain ⟨m,hm⟩ := hEntry i
  let E := S.jointEnergy c.hbar 1
  have hE := S.joint_nonnegative c.quantum zero_le_one
  refine ⟨max m 18, ?_⟩
  filter_upwards [hm, short_path_opening_face hF w e S A B hx hp hl l r hsmall 8,
    short_path_opening_power w S A B hx ho l r, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < (1/8:ℝ) by norm_num)).eventually_ge_atTop 5]
    with ℓ hStep hFace hPower hℓ hLarge
  obtain ⟨a,ha,hEntry⟩ := hStep
  refine ⟨a, fun v y hy => ?_⟩
  by_cases hN : 0 < ‖y‖
  · have h₁ : (m:ℝ) ≤ (↑(max m 18) : ℝ) := by exact_mod_cast le_max_left m 18
    have h₂ : (18:ℝ) ≤ (↑(max m 18) : ℝ) := by exact_mod_cast le_max_right m 18
    obtain ⟨b,hb,hbN⟩ := powerMono hE h₁ hy
    obtain ⟨d,hd,hdN⟩ := powerMono hE h₂ hy
    obtain ⟨j,hj,hjN⟩ := powerMono hE (by norm_num : (2:ℝ) ≤ 18) hd
    obtain ⟨z,hz,hzN⟩ := hEntry v b hb
    obtain ⟨k,hk,hkN⟩ := hPower i v j hj
    have hd' : Graph (E.power ((2*(8+1) : ℕ) : ℝ)) v d := by norm_num; exact hd
    exact short_path_opening_pair (sharpReturn_trueEnergy_nonnegative x) hℓ hLarge hN ha
      ⟨k,hk,hkN.trans (mul_le_mul_of_nonneg_left (hjN.trans hdN) (by positivity))⟩
      ((hFace i v d hd').trans (mul_le_mul_of_nonneg_left hdN (by positivity)))
      hz (hzN.trans (mul_le_mul_of_nonneg_left hbN (by positivity)))
  · have hv : v = 0 := norm_le_zero_iff.mp
      ((powerExpansive hE (Nat.cast_nonneg _) hy).trans (not_lt.mp hN))
    have hZero : Graph x.D.energy.operator 0 0 := graphMem.mpr x.D.energy.operator.graph.zero_mem
    refine ⟨0, ?_, ?_⟩
    · simpa only [hv, map_zero] using hZero
    · simp only [hv, map_zero, smul_zero, sub_zero, norm_zero]
      positivity

end QG.Scalar.Fields
