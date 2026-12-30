import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareBand
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareDifference
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareInterior
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePolarized

/-! Capped square propagation for the entire unmasked generator on
an arbitrary installed interval in the comparable energy band. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "stage" => (fun k => W.stage (r k))
local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

variable {s : Schedule} {first : ℕ} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {B : ℝ} {U : Auto}

/-- Polarize both narrow gates and sum their fourfold overlaps. In the
common part the disjoint visible projections pay the price only once. -/
theorem opening_square_form
    (installed : FromRows c s visible first stage Y.K (Y.A false) near T 1 B U)
    (hNear : Position c first near) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8:ℝ), ∀ i : Bool,
      (∀ j ∈ subtractedIndices c first (4*d), d/4 ≤ 4*(c.mass*r j) →
        ∃ w > (0:ℝ), OpeningSquarePositionTransfer c j (near j) w ∧
          24 * d^(1/4:ℝ) * w ≤ 1 ∧
          24 * d^(1/4:ℝ) * w * ‖difference c visible stage (T i) j‖ ≤ 1) →
      ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Icc (d/4) (4*d) →
      ∀ D : Interval c s visible first stage (Y.K i) near (T i) (2*1) A,
        OpeningSquareForm c D.generator d R := by
  let ε := c.hbar/4096
  have hε : 0 < ε := div_pos c.quantum (by norm_num)
  filter_upwards [opening_square_clips Y hε, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually_ge_atTop (1/ε)]
    with d hClip hd hLarge
  intro R hR i hWidth A hA hSub D
  let θ := d^(1/4:ℝ)
  let κ := ε * (θ*R)
  have hd₀ := zero_lt_one.trans_le hd
  have hθ : 0 ≤ θ := Real.rpow_nonneg hd₀.le _
  have hR₀ := (Real.rpow_pos_of_pos hd₀ _).le.trans hR
  have hκ : 1 ≤ κ := by
    apply (div_le_iff₀' hε).mp
    refine hLarge.trans ?_
    have hh : d^(1/8:ℝ) = θ * d^(-1/8:ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_add hd₀]
      norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hR hθ
  have hκ₀ := zero_le_one.trans hκ
  have hK (l : ℕ) (hl : d / 256 ≤ c.mass * (10^5 * r l)) :
      OpeningSquareClip c (fun m => Y.K i m l) θ R κ :=
    (hClip R hR l hl i).1
  refine opening_square_band hd₀ hR₀ D hA hSub ?_
  intro n v hv hvE F
  let E : Spectrum completedHilbert := (base c).F.energy
  let G := (Sq).bounded (closingColourExpSymbol R θ)
  let I := subtractedIndices c first (4*d)
  let V := visibleSum c visible stage (Y.K i) (commonIndices c visible (4*d)) n
  let H := interior c visible stage near (T i)
  let S := ∑ j ∈ I, polarized c s j (H j)
  have hGv := opening_square_count (R := R) hθ hv
  have hGvE : E.P (Icc (d/4) (4*d)) (G v) = G v :=
    (opening_square_energy hθ measurableSet_Icc v).trans (congrArg G hvE)
  have hV : ‖⟪G v, G (V v) - V (G v)⟫_ℂ‖ ≤ κ * ‖G v‖^2 := by
    have h := opening_square_visible c visible stage (Y.K i) (commonIndices c visible (4*d))
      (d/4) (4*d) (R := R) hθ hκ₀
      (fun l _ hl => hK l (by linarith only [hl,hd])) hv hvE
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
      (by ring))
  have hS : ‖⟪G v, G (S v) - S (G v)⟫_ℂ‖ ≤ 4 * (11*κ) * (‖G v‖ * ‖G v‖) := by
    refine opening_square_polarized c s I n (d := d) (R := R) hθ
      (by positivity : 0 ≤ 11*κ) H ?_ (G v) v hGv hv hGvE hvE
    intro j hj meet
    have hj' : first ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨w,hw,hTransfer,hSmall,hPrice⟩ := hWidth j hj meet
    have hRow := (hClip R hR j (by linarith only [meet,hd]) i).2
    refine opening_square_interior (T := T i) (visible := visible) («stage» := stage)
      hNear hj' hd₀ meet hR₀ hθ hκ
      hw hSmall hPrice hTransfer ?_ n
    exact opening_square_difference (K := Y.K i) (A := Y.A false i) hθ hκ₀
      (installed.read i j hj') hRow (fun l hl => hK l (by linarith only [meet,hl]))
  have hF (x : completedHilbert.E) (hx : E.P (Icc (d/4) (4*d)) x = x) :
      F x = V x + S x := by
    have hx' : boundedEnergy (base c) (4*d) (E.P (Icc (d/4) (4*d)) x) :=
      projected_energy c measurableSet_Icc (fun _ ht => ht.2) x
    rw [hx] at hx'
    dsimp only [S]
    rw [sum_apply]
    exact newton_colour_series_eq c s visible first stage (Y.K i) near (T i) n hx'
  change ‖⟪G v, G (F v) - F (G v)⟫_ℂ‖ ≤ c.hbar * (θ * R) / 64 * ‖G v‖^2
  rw [hF v hvE,hF (G v) hGvE,map_add,add_sub_add_comm,inner_add_right]
  refine (norm_add_le _ _).trans ((add_le_add hV hS).trans ?_)
  rw [← pow_two,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  dsimp only [κ,ε]
  linarith only [mul_nonneg c.quantum.le (mul_nonneg hθ hR₀)]

end QG.Scalar.Dynamics.Einstein
