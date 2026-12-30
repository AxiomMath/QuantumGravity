import QG.Scalar.Fields.Newton.Profiles.NewtonColourInterior
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPolarized
import QG.Scalar.Fields.Newton.Profiles.NewtonColourScale
import QG.Scalar.Fields.Newton.Profiles.NewtonColourSigns

/-! Summation of the positive commutator and the two signed Newton estimates. -/

noncomputable section

open Set Filter
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- Uniform decay on the late physical annular sums before the outer tests. -/
def NewtonColourClips (c : Constants) (K : ℕ → ℕ → Op completedHilbert) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, ∀ D ≥ (0 : ℝ),
    NewtonColourClip c (fun n => K n i) D (ε * D)

/-- Both signs of the actual installed series at every sufficiently high energy.
The visible projection is paid once. The subtracted term is paid on the wide
support, including both placements of the narrow window. -/
theorem newton_colour_bound {c : Constants} (s : Schedule) {visible first : ℕ} {stage : ℕ → ℕ}
    {near T : ℕ → Op completedHilbert} {K A : ℕ → ℕ → Op completedHilbert}
    {C : ℝ} (hK : Hidden c visible K C) (hNear : Position c first near)
    (hT : Difference c visible first stage T C)
    (hRead : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let M := middle c visible stage j
      difference c visible stage T j v =
        M (A n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0))
    (hTransfer : ∀ᶠ j : ℕ in atTop, ∃ w > (0 : ℝ), 24 * w ≤ 1 ∧
      24 * w * ‖difference c visible stage T j‖ ≤ 1 ∧ NewtonPositionTransfer c j (near j) w)
    (hHidden : NewtonColourClips c K) (hRaw : NewtonColourClips c A) :
    ∀ᶠ d : ℝ in atTop, QG.Scalar.Laboratory.NewtonColourRows c s visible first stage K near T d := by
  let ε := c.hbar/100000
  have hε : 0 < ε := div_pos c.quantum (by norm_num)
  have hε' : 0 < ε/512 := by positivity
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((hHidden _ hε').and ((hRaw _ hε').and hTransfer))
  filter_upwards [newton_colour_scale c first k hε] with d h
  obtain ⟨hd,hκ,hVis,hSub⟩ := h
  let D := 512*d
  let κ := ε*d
  let E : Spectrum completedHilbert := (base c).F.energy
  let G := E.bounded (closingColourExpSymbol D 1)
  let P := E.P (Icc (d/4) (4*d))
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hD : 4*d ≤ D := by dsimp only [D]; linarith only [hd]
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hEq : ε/512 * D = κ := by dsimp only [D,κ]; ring
  have hEnergy (v : completedHilbert.E) (hv : P v = v) : boundedEnergy (base c) (4*d) v := by
    have hE : boundedEnergy (base c) (4*d) (P v) :=
      projected_energy c measurableSet_Icc (fun _ ht => ht.2) v
    rwa [hv] at hE
  have hK' (i : ℕ) (hi : d/256 ≤ c.mass * (10^5 * r i)) :
      NewtonColourClip c (fun n => K n i) D κ := by
    rw [← hEq]
    exact (hk i (hVis i hi)).1 D hD₀
  refine newton_colour_signs (D := D) s hK hNear hT hd hD ?_
  intro n Y x y hx hy hxP hyP
  let V := visibleSum c visible stage K (commonIndices c visible (4*d)) n
  let I := subtractedIndices c first (4*d)
  let U := interior c visible stage near T
  let Z := ∑ j ∈ I, polarized c s j (U j)
  have hV : ‖⟪x, G (V y) - V (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖ := by
    refine newton_colour_visible c visible stage K _ n (d/4) (4*d) D hκ₀ ?_ x y hx hy hxP hyP
    intro i _ hi a b ha hb haP hbP
    exact hK' i (by linarith only [hd,hi]) n a b ha hb
      (boundedEnergy_mono hD (hEnergy a haP)) (boundedEnergy_mono hD (hEnergy b hbP))
  have hZ : ‖⟪x, G (Z y) - Z (G y)⟫_ℂ‖ ≤ 4 * (11*κ) * (‖x‖ * ‖G y‖) := by
    refine newton_colour_polarized c s I n (d := d) (D := D)
      (by positivity : 0 ≤ 11*κ) U ?_ x y hx hy hxP hyP
    intro j hj hMeet
    have hj' : first ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨hkj,hCap⟩ := hSub j hj hMeet
    obtain ⟨w,hw,hSmall,hPrice,hW⟩ := (hk j hkj).2.2
    have hA : NewtonColourClip c (fun n => A n j) D κ := by
      rw [← hEq]
      exact (hk j hkj).2.1 D hD₀
    exact newton_colour_interior (K := K) (A := A) hNear hT hj' hd hMeet hCap hκ
      hw hSmall hPrice hW (hRead j hj') hA (fun i _ hi =>
        hK' i (by linarith only [hMeet,hi])) n
  have hY (v : completedHilbert.E) (hv : P v = v) : Y v = V v + Z v := by
    dsimp only [Z]
    rw [sum_apply]
    exact newton_colour_series_eq c s visible first stage K near T n (hEnergy v hv)
  have hGy : P (G y) = G y :=
    (wickVertexDyadic_event_multiplier E measurableSet_Icc
      (closingColourExpSymbol_borel D zero_le_one) y).trans (congrArg G hyP)
  change ‖⟪x, G (Y y) - Y (G y)⟫_ℂ‖ ≤ _
  rw [hY y hyP, hY (G y) hGy, map_add, add_sub_add_comm, inner_add_right]
  refine (norm_add_le _ _).trans ((add_le_add hV hZ).trans ?_)
  rw [mul_assoc κ, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp only [κ, ε]
  linarith only [mul_pos c.quantum hd]

end QG.Scalar.Fields
