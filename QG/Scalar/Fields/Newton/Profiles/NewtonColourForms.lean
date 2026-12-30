import QG.Scalar.Fields.Newton.Profiles.NewtonColourBound
import QG.Scalar.Fields.Newton.Profiles.NewtonColourExtension
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion

/-! One sequence of spatial widths for both fields and both Newton colours. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {A : Bool → Bool → ℕ → ℕ → Op completedHilbert} {C : ℝ}

private theorem colour_widths (hRaw : ∀ a i, Raw c visible first stage (K i) (A a i) C) :
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹ ∧ 24 * w j ≤ 1) ∧
      ∀ j ≥ first, ∀ a i, ∃ b ≥ (0 : ℝ), 24 * w j * b ≤ 1 ∧
        ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          ‖middleRow c visible stage (K i) (A a i) j n v‖ ≤ b * ‖v‖ := by
  have hWidths (j : ℕ) : ∃ w > (0 : ℝ), w ≤ (r j ^ 500)⁻¹ ∧ 24 * w ≤ 1 ∧
      (first ≤ j → ∀ a i, ∃ b ≥ (0 : ℝ), 24 * w * b ≤ 1 ∧
        ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          ‖middleRow c visible stage (K i) (A a i) j n v‖ ≤ b * ‖v‖) := by
    let δ := min ((r j ^ 500)⁻¹) (1/24)
    have hδ : 0 < δ := by unfold δ r; positivity
    have hδ' : 24 * δ ≤ 1 := by
      linarith only [show δ ≤ 1/24 from min_le_right _ _]
    by_cases hj : first ≤ j
    · choose b hb hRow using fun p : Bool × Bool => (hRaw p.1 p.2).middleBound j hj
      let u := fun p => 1 / (24 * (1 + b p))
      let w := min δ (Finset.univ.inf' Finset.univ_nonempty u)
      have hw : 0 < w :=
        lt_min hδ ((Finset.lt_inf'_iff _).mpr fun p _ => by dsimp only [u]; positivity [hb p])
      have hwδ : w ≤ δ := min_le_left _ _
      refine ⟨w,hw,hwδ.trans (min_le_left _ _),
        (mul_le_mul_of_nonneg_left hwδ (by norm_num : (0 : ℝ) ≤ 24)).trans hδ',?_⟩
      intro _ a i
      refine ⟨b (a,i), hb _, ?_, hRow (a,i)⟩
      have hwq : w ≤ 1 / (24 * (1 + b (a,i))) :=
        (min_le_right _ _).trans (Finset.inf'_le u (Finset.mem_univ (a,i)))
      have h := (le_div_iff₀ (by positivity [hb (a,i)] : 0 < 24 * (1 + b (a,i)))).mp hwq
      linarith only [h,hw]
    · exact ⟨δ,hδ,min_le_left _ _,hδ',fun h => (hj h).elim⟩
  choose w h₁ h₂ h₃ h using hWidths
  exact ⟨w,fun j => ⟨h₁ j,h₂ j,h₃ j⟩,h⟩

/-- The four fixed-dyad bounds already required by the registered installation suffice to
choose the transfer widths. The position test can then be enlarged in space before either
field is installed. The result is the raw form on the original rows for every such
installation. -/
theorem newton_colour_forms (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C)
    (hRaw : ∀ a i, Raw c visible first stage (K i) (A a i) C)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let y := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage y = y)
    (hCommon : ∀ i, NewtonColourClips c (K i))
    (hClips : ∀ a i, NewtonColourClips c (A a i)) :
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
      ∀ {near}, Position c first near →
        (∀ᶠ j : ℕ in atTop, NewtonPositionTransfer c j (near j) (w j)) →
        ∀ (a : Bool) {s T B V}, FromRows c s visible first stage K (A a) near T C B V →
        ∀ i, ∀ᶠ d : ℝ in atTop, QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (K i) (A a i) near d := by
  obtain ⟨w,hw,hPrice⟩ := colour_widths hRaw
  refine ⟨w,fun j => ⟨(hw j).1,(hw j).2.1⟩,?_⟩
  intro near hNear hTransfer a s T B V installed i
  obtain ⟨T',hT,hEq,hBound⟩ := newton_colour_extension c visible first stage
    (K i) (A a i) (T i) (hK i) hC (hRaw a i) hFirst hSelect (installed.read i)
  have hRows : ∀ᶠ d : ℝ in atTop, QG.Scalar.Laboratory.NewtonColourRows c s visible first stage (K i) near T' d := by
    refine newton_colour_bound (A := A a i) s ((hK i).double hC) hNear hT ?_ ?_
      (hCommon i) (hClips a i)
    · intro j hj n v hv
      rw [hEq j hj]
      exact installed.read i j hj n v hv
    · filter_upwards [hTransfer, eventually_ge_atTop first] with j hJ hj
      obtain ⟨b,hb,hb',hRow⟩ := hPrice j hj a i
      exact ⟨w j,(hw j).1,(hw j).2.2,
        (mul_le_mul_of_nonneg_left (hBound j hj b hb hRow) (by positivity [(hw j).1])).trans hb',hJ⟩
  filter_upwards [hRows] with d h
  intro σ hσ W n v hv hBand
  rw [← QG.Scalar.Laboratory.newton_colour_read installed hNear i hv]
  exact newton_colour_rows_of_difference_eq hEq h σ hσ n v hv hBand

end QG.Scalar.Fields
