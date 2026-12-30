import QG.Scalar.Fields.Newton.Profiles.NewtonColourDifference
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition
import QG.Scalar.Fields.Newton.Profiles.NewtonColourSandwich

/-! The local positive energy commutator of the full guarded difference. -/

noncomputable section

open Set Filter
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open private guard from QG.Scalar.Integration.LocalTests.RegisteredColourInterior

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The raw annular form on a finite count and an arbitrary energy window.
The same clip occurs on both sides of the generator. -/
def NewtonColourClip (c : Constants) (A : ℕ → Op completedHilbert) (D κ : ℝ) : Prop :=
  let G : Op completedHilbert := (base c).F.energy.bounded (closingColourExpSymbol D 1)
  ∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
    boundedEnergy (base c) D x → boundedEnergy (base c) D y →
    ‖⟪x, G (A n y) - A n (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖

/-- A position test on the actual compressed exterior. The width can be
chosen after the local and global rows at this dyad. -/
def NewtonPositionTransfer (c : Constants) (j : ℕ) (near : Op completedHilbert) (w : ℝ) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  let B := Q * near * Q
  ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
    (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (E.P s).comp (B.comp (E.P t)) = 0

/-- The two occurrences of the position test cost only the width times
the bounded difference. The uncompressed hidden row may be unbounded. -/
theorem newton_colour_interior {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {near T : ℕ → Op completedHilbert} {K A : ℕ → ℕ → Op completedHilbert}
    {C d D κ w : ℝ} (hNear : Position c first near)
    (hT : Difference c visible first stage T C)
    {j : ℕ} (hj : first ≤ j) (hd : 0 < d) (hScale : d/4 ≤ 4 * (c.mass * r j))
    (hD : c.mass * (16 * r j) ≤ D) (hκ : 1 ≤ κ)
    (hw : 0 < w) (hSmall : 24 * w ≤ 1)
    (hPrice : 24 * w * ‖difference c visible stage T j‖ ≤ 1)
    (hTransfer : NewtonPositionTransfer c j (near j) w)
    (hRead : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let M := middle c visible stage j
      difference c visible stage T j v =
        M (A n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0))
    (hA : NewtonColourClip c (fun n => A n j) D κ)
    (hK : ∀ i, visible ≤ i → c.mass * (r j / 16) ≤ c.mass * (10^5 * r i) →
      NewtonColourClip c (fun n => K n i) D κ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := E.bounded (closingColourExpSymbol D 1)
    let U := interior c visible stage near T j
    ∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
      E.P (Icc (d/4) (4*d)) x = x → E.P (Icc (d/4) (4*d)) y = y →
      ‖⟪x, G (U y) - U (G y)⟫_ℂ‖ ≤ 11 * κ * (‖x‖ * ‖G y‖) := by
  intro E G U n x y _ hy hxB hyB
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  let B := Q * near j * Q
  let P := guard c visible stage j
  let Z := difference c visible stage T j
  obtain ⟨hP, _, hpN, hpG⟩ := newton_colour_guard c visible stage j D
  obtain ⟨hB, hbN⟩ := newton_colour_position_bound hNear hj
  have hPnorm (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hκ₀ := zero_le_one.trans hκ
  have hMid := newton_colour_difference c visible first stage T A K j hj hT D hD hκ₀
    hRead hA hK n (B (P y)) (hbN n _ (hpN n _ hy))
  have hCost := newton_colour_sandwich G B Z (P y) (by positivity : 0 ≤ 24 * w) hSmall
    (by positivity : 0 ≤ 2 * κ) hB le_rfl
    (newton_colour_position_commutator hNear hj hw hSmall D hTransfer) hMid
  have hPaid : 4 * (2 * κ) + 3 * (24 * w) * ‖Z‖ ≤ 11 * κ := by
    change 24 * w * ‖Z‖ ≤ 1 at hPrice
    linarith only [hPrice,hκ]
  have hG : ‖G (P y)‖ ≤ ‖G y‖ := by
    have h : P (G y) = G (P y) := hpG y
    rw [← h]
    exact hPnorm _
  rw [newton_colour_position_pair visible stage near T j hd hScale D x y hxB hyB]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hPnorm x) hCost
    (norm_nonneg _) (norm_nonneg _)).trans ?_)
  calc
    _ ≤ ‖x‖ * (11 * κ * ‖G y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hPaid hG (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
