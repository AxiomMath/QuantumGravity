import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAdmission
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSelectedEntrance
import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedStationaryFamily

/-! Full ordered admission in the signed selection. The same identity
chart tests every admitted direction and is used to prove the launch
estimate. All original, reflected and supplemental tests precede the
draw. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Live entry)
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Evaporation.TerminalSignedMenu

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalShapeDemand
open TerminalAdmission TerminalSelectedEntrance

set_option autoImplicit false

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The measured tests at the original ordered entrance. Use every
level up to and including entry. The supplemental costs are single-test
Haar bounds, with a polynomial count at this fixed stage. -/
structure Tests (B : QG.Canonical.BH.System w f J F) (k : ℕ)
    {s : IdleLaw.Setting} (d : Mesh s) where
  entrance : Entrance B d
  positive : 0 < entrance.orient
  admitted : entrance.orient ≤ admissionSize F k s
  fibre : ClockTest → Hilbert
  Supplement : Type u
  [finiteSupplement : Fintype Supplement]
  menu : OriginalMenu (fun m : Finset.range (entry d B + 1) => dimension d m.val)
    (r s.1) entrance.frames.μ fibre Supplement
  accuracy : 3 ≤ menu.accuracy
  width : ℕ
  size : (Fintype.card Supplement : ℝ≥0∞) ≤ ENNReal.ofReal (r s.1) ^ width
  cost : ∀ a, menu.budget a ≤ selectionAllowance (ENNReal.ofReal (r s.1)) width menu.accuracy

attribute [instance] Tests.finiteSupplement

variable {k : ℕ} {l : Live B} {d : Mesh l.val}

/-- The two half-net tests run on the *whole* occupied orientation.
The identity chart has a right inverse for every original input. -/
def Tests.ordered (T : Tests B k d) (hσ : sigmaRate F ≤ 0.0036)
    (hgap : l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2) :
    OrderedStageMenu B d (1/16) where
  entrance := T.entrance
  space := Dits T.entrance.orient
  nontrivialSpace := by
    let _ : NeZero T.entrance.orient := ⟨T.positive.ne'⟩
    exact inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Fin T.entrance.orient)))
  enter := LinearIsometry.id
  entropy := l.val.2.1 ^ 2
  rank := by
    have hsize := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (admissionSize_pos F k l.val))).mp
      (log_admissionSize_le l k hσ)
    simpa only [Dits, finrank_euclideanSpace_fin] using (Nat.cast_le.mpr T.admitted).trans hsize
  rankGap := hgap
  levels := Finset.range (entry d B + 1)
  upper m := Finset.mem_range.mpr (Nat.lt_succ_of_le m.property.1)
  fibre := T.fibre
  Supplement := T.Supplement
  menu := T.menu
  accuracy := T.accuracy

/-- The original and reflected mixers must pass the same tests. The
identity of the entrance is part of the certificate, so the comparison
can be used on the selected physical columns. -/
def Tests.passed {L : LivePartnerLayout B.clock.s l.val} {D : StageDesign}
    (T : Tests B k (D.mesh L k)) (E : RoundedContact B l L k D) : Prop :=
  E.entrance = T.entrance ∧
    let U := E.menuMixer (Finset.range (entry (D.mesh L k) B + 1))
    U ∈ T.menu.signedAccepts ∧ conjugateMixerTuple U ∈ T.menu.signedAccepts

variable {j : ℕ} [Fintype (LiveKey B j)]

/-- The supplement costs at most a further 1/32 over the whole live dyad. Together with the
scalar and clock charges this fits the one-eighth signed budget, on precisely the original
tuple space. -/
theorem signed_budget (hR : 8 ≤ r j) (hζ : 0 < B.clock.s.ζ j)
    (hstep : 1/2 ≤ B.clock.s.ζ j * r j)
    {d : ∀ a : LiveKey B j, Mesh a.val.val} (T : ∀ a, Tests B k (d a)) :
    (∑ a, (T a).menu.signedRejection) ≤ 1/8 := by
  apply liveDyad_signedRejection_le_eighth hR hζ hstep (fun a => (T a).menu)
    (fun a => (T a).accuracy)
  have hr : 0 < r j := by linarith
  have hr₁ : (1 : ℝ≥0∞) < ENNReal.ofReal (r j) := by
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r j)).mpr
      (show 1 < r j by linarith)
  have hlocal (a : LiveKey B j) :
      (∑ b, (T a).menu.budget b) ≤ ENNReal.ofReal ((r j ^ 5)⁻¹) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun b _ => (T a).cost b
    have hkey : 1 < ENNReal.ofReal (r a.val.val.1) := by rw [a.property]; exact hr₁
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le]
    refine hh.trans ((sum_selectionAllowance _ hkey ENNReal.ofReal_ne_top _ _ (T a).size).trans ?_)
    apply ENNReal.inv_le_inv.mpr
    calc
      _ = ENNReal.ofReal (r a.val.val.1) ^ 5 := by rw [a.property]
      _ ≤ _ := pow_le_pow_right₀ hkey.le (by have := (T a).accuracy; omega)
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR 3
  calc
    _ ≤ ∑ _ : LiveKey B j, ENNReal.ofReal ((r j ^ 5)⁻¹) :=
      Finset.sum_le_sum fun a _ => hlocal a
    _ = ENNReal.ofReal ((Fintype.card (LiveKey B j) : ℝ) * (r j ^ 5)⁻¹) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (1/32) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 16 * r j ^ 2 * (r j ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right (liveKey_card_le hζ hstep) (by positivity)
        _ = 16 / r j ^ 3 := by field_simp
        _ ≤ _ := (div_le_iff₀ (pow_pos hr _)).mpr (by linarith)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)

end QG.Scalar.Evaporation.TerminalSignedMenu
