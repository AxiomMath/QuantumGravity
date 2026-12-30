import QG.Scalar.Fields.Newton.Profiles.NewtonColourCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCut
import QG.Scalar.Fields.Newton.Profiles.NewtonColourExclusion
import QG.Scalar.Fields.Newton.Profiles.NewtonColourMultiplier
import QG.Scalar.Scattering.Products.PoleRotation

/-! The two actual occupation profiles and the carrier exclusion on a dyad. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- On the B window both profiles count just the legs of frequency at
most B^(-1/2). The carrier test is on the full list with the extra
small-square threshold. The energy in the last test is in Planck units. -/
def newtonColourGlobal (c : Constants) (W : Windows) (Ec δ a B s j : ℝ) :
    ShellObservable ℝ where
  value n k := if energy c k ≤ s ^ 2 then
      (newtonColourExclusion c W Ec B).value n k * newtonColourCut δ a j
        ((newtonColourCharge c B (1/s)).value n k)
        ((newtonColourCharge c B (j^32/s)).value n k)
    else 0
  measurable n := by
    have h : Measurable (fun k : Shell n => energy c k) :=
      (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n)).div_const c.mass
    exact (((newtonColourExclusion c W Ec B).measurable n).mul
      (newtonColourCut_measurable δ a j ((newtonColourCharge c B (1/s)).measurable n)
        ((newtonColourCharge c B (j^32/s)).measurable n))).ite
          (measurableSet_le h measurable_const) measurable_const
  perm n σ k := by
    have h : energy c (k ∘ σ) = energy c k :=
      congrArg (fun z : Four => z.1 / c.mass) ((ShellObservable.charge c.hbar).perm n σ k)
    simp only [h, ShellObservable.perm]

theorem newtonColourGlobal_bound (c : Constants) (W : Windows) (Ec δ a B s j : ℝ) :
    ∀ n k, |(newtonColourGlobal c W Ec δ a B s j).value n k| ≤ 1 := by
  intro n k
  dsimp only [newtonColourGlobal]
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (newtonColourCut_bound _ _ _ _ _)).trans
      (newtonColourExclusion_bound c W Ec B n k)
  · norm_num

theorem newtonColourGlobal_isometry (c : Constants) (W : Windows) (Ec δ a B s j : ℝ) :
    ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n k,
      (newtonColourGlobal c W Ec δ a B s j).value n (R ∘ k) =
        (newtonColourGlobal c W Ec δ a B s j).value n k := by
  intro R n k
  have hNorm (i : Fin n) : ‖(R ∘ k) i‖ = ‖k i‖ := R.norm_map (k i)
  have hEnergy : energy c (R ∘ k) = energy c k := by
    simp only [energy, freeTotal_time, hNorm]
  simp only [newtonColourGlobal, hEnergy, newtonColourCharge_isometry,
    newtonColourExclusion_isometry]

variable {N : ℕ} {c : Constants}

/-- Keep the action at every radius. Both colours, every energy window
and all input counts use these same multiplication operators. -/
def NewtonColourProfiles (w : SplittingWindows N c) (W : Windows) (Ec δ a : ℝ)
    (B : ℕ → ℕ → Op completedHilbert) : Prop :=
  ∀ j i n (v : completedHilbert.E), ∀ᵐ k ∂volume, completedSectors.wave n (B j i v) k =
    ((newtonColourGlobal c W Ec δ a (r j) (r (w.d+i)) (w.J i)).value n k : ℂ) •
      completedSectors.wave n v k

theorem newton_colour_profiles (w : SplittingWindows N c) (W : Windows) (Ec δ a : ℝ) :
    ∃ B : ℕ → ℕ → Op completedHilbert, (∀ j i, NewtonColourMask c (B j i)) ∧
      NewtonColourProfiles w W Ec δ a B := by
  choose B hB hWave using fun j i : ℕ => newton_colour_multiplier c _
    (newtonColourGlobal_bound c W Ec δ a (r j) (r (w.d+i)) (w.J i))
    (newtonColourGlobal_isometry c W Ec δ a (r j) (r (w.d+i)) (w.J i))
  exact ⟨B,hB,hWave⟩

end QG.Scalar.Fields
