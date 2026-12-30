import QG.Scalar.BlackHoles.Barriers.Apertures.FiniteBandsReduction
import QG.Scalar.BlackHoles.Barriers.Apertures.AngularTail
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHigh
import QG.Scalar.BlackHoles.Barriers.Apertures.LowEntropy
import QG.Scalar.BlackHoles.Barriers.Apertures.MonopoleTail
import QG.Scalar.BlackHoles.Barriers.Apertures.DipoleTail
import QG.Scalar.BlackHoles.Barriers.Apertures.QuadrupoleTail

/-! The complete power and entropy rates lie in explicit one-sided enclosures
above their common finite-band approximations. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Classical ENNReal

namespace QG.Scalar.Barriers

private theorem ofReal_sum_five {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d + ENNReal.ofReal e =
      ENNReal.ofReal (a+b+c+d+e) := by
  rw [ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add (by positivity) hd,
    ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add ha hb]

private theorem finiteBand_bounds_aux (F : Barrier) (φ : ℝ → ℝ → ℝ)
    {c₀ c₁ c₂ : ℝ} (h₀ : finiteBandCut 0 ≤ c₀) (h₁ : finiteBandCut 1 ≤ c₁)
    (h₂ : finiteBandCut 2 ≤ c₂) {e₀ e₁ e₂ e₃ e₄ E : ℝ}
    (hmono : integrated (fun i z => if i = monopole ∧ z ≤ c₀ then φ z (occupation F i z) else 0)
      ≤ ENNReal.ofReal e₀)
    (hdip : integrated (fun i z => if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ c₁ then
      φ z (occupation F i z) else 0) ≤ ENNReal.ofReal e₁)
    (hquad : integrated (fun i z => if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ c₂ then
      φ z (occupation F i z) else 0) ≤ ENNReal.ofReal e₂)
    (hang : integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12 then
      φ z (occupation F i z) else 0) ≤ ENNReal.ofReal e₃)
    (hhigh : integrated (fun i z => if 3/2 ≤ z ∧ (i.degree : ℝ) ≤ 12*z then
      φ z (occupation F i z) else 0) ≤ ENNReal.ofReal e₄)
    (hbudget : ENNReal.ofReal e₀ + ENNReal.ofReal e₁ + ENNReal.ofReal e₂ +
      ENNReal.ofReal e₃ + ENNReal.ofReal e₄ ≤ ENNReal.ofReal E) :
    finiteBandRate F φ ≤ integrated (fun i z => φ z (occupation F i z)) ∧
    integrated (fun i z => φ z (occupation F i z)) ≤ finiteBandRate F φ + ENNReal.ofReal E := by
  refine ⟨finiteBandRate_le_integrated F φ, (integrated_le_finiteBand_add_tails F φ h₀ h₁ h₂).trans ?_⟩
  calc
    _ ≤ finiteBandRate F φ + ENNReal.ofReal e₀ + ENNReal.ofReal e₁ + ENNReal.ofReal e₂ +
        ENNReal.ofReal e₃ + ENNReal.ofReal e₄ :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hmono) hdip) hquad) hang) hhigh
    _ = finiteBandRate F φ + (ENNReal.ofReal e₀ + ENNReal.ofReal e₁ + ENNReal.ofReal e₂ +
        ENNReal.ofReal e₃ + ENNReal.ofReal e₄) := by simp only [add_assoc]
    _ ≤ _ := add_le_add le_rfl hbudget

/-- The finite band encloses the full extended-real power up to `31/10^15`. -/
theorem integrated_power_finiteBand_bounds (F : Barrier) :
    finiteBandRate F (fun z r => z*r) ≤ integrated (fun i z => z*occupation F i z) ∧
    integrated (fun i z => z*occupation F i z) ≤
      finiteBandRate F (fun z r => z*r) + ENNReal.ofReal (31/10^15) := by
  refine finiteBand_bounds_aux F (fun z r => z*r)
    (by norm_num [finiteBandCut]) (by norm_num [finiteBandCut]) (by norm_num [finiteBandCut])
    (integrated_monopole_low_power_lt F).le (integrated_dipole_low_power_lt F).le
    (integrated_quadrupole_low_power_lt F).le (integrated_angular_tail_power_lt F).le
    (integrated_high_power_lt F).le ?_
  rw [ofReal_sum_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The finite band encloses the full extended-real entropy up to `66/10^13`. -/
theorem integrated_entropy_finiteBand_bounds (F : Barrier) :
    finiteBandRate F (fun _ r => boson r) ≤ integrated (fun i z => boson (occupation F i z)) ∧
    integrated (fun i z => boson (occupation F i z)) ≤
      finiteBandRate F (fun _ r => boson r) + ENNReal.ofReal (66/10^13) := by
  refine finiteBand_bounds_aux F (fun _ r => boson r)
    (by norm_num [finiteBandCut]) (by norm_num [finiteBandCut]) (by norm_num [finiteBandCut])
    (integrated_monopole_low_entropy_lt F).le (integrated_dipole_low_entropy_lt F).le
    (integrated_quadrupole_low_entropy_lt F).le (integrated_angular_tail_entropy_lt F).le
    (integrated_high_entropy_lt F).le ?_
  rw [ofReal_sum_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem toReal_finiteBand_bounds {B T : ℝ≥0∞} {e : ℝ} (hT : T < ⊤) (he : 0 ≤ e)
    (hB : B ≤ T) (h : T ≤ B+ENNReal.ofReal e) : B.toReal ≤ T.toReal ∧ T.toReal ≤ B.toReal+e := by
  have hB₀ := (hB.trans_lt hT).ne
  have hsum : B+ENNReal.ofReal e ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hB₀, ENNReal.ofReal_ne_top⟩
  exact ⟨ENNReal.toReal_mono hT.ne hB, by
    simpa only [ENNReal.toReal_add hB₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] using
      ENNReal.toReal_mono hsum h⟩

/-- The real power contribution of the retained band. -/
def finiteAlpha (F : Barrier) : ℝ := (finiteBandRate F (fun z r => z*r)).toReal

/-- The real entropy contribution of the retained band. -/
def finiteSigmaRate (F : Barrier) : ℝ := (finiteBandRate F (fun _ r => boson r)).toReal

theorem alpha_finiteBand_bounds (F : Barrier) :
    finiteAlpha F ≤ alpha F ∧ alpha F ≤ finiteAlpha F + 31/10^15 := by
  have h := integrated_power_finiteBand_bounds F
  exact toReal_finiteBand_bounds (rates F).1.2 (by norm_num) h.1 h.2

theorem sigmaRate_finiteBand_bounds (F : Barrier) :
    finiteSigmaRate F ≤ sigmaRate F ∧ sigmaRate F ≤ finiteSigmaRate F + 66/10^13 := by
  have h := integrated_entropy_finiteBand_bounds F
  exact toReal_finiteBand_bounds (rates F).2.2 (by norm_num) h.1 h.2

end QG.Scalar.Barriers
