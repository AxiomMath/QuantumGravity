import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallRaw
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePair
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareExit

/-! `sp:II:dy:restore`. Restore the actual installed correction through both colours below
the exclusion threshold. -/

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
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby (nearTest)
open QG.Geometry (freeEnergy)
open Radiation

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "stage" => (fun k => W.stage (r k))
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {F : Bool → NewtonLocalGroup c}

/-- Below the exclusion threshold both raw products have the same exit.
Apply the two inverse installed products on that exit with the same
distance, energy, number and square projections. -/
theorem opening_square_launch (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hW : TrialOnsets W) (g : Bump) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
    ∀ {s : Schedule} {first : ℕ} {T₀ Tg : Bool → ℕ → Op completedHilbert}
      {B : ℝ} {U₀ Ug : Auto},
    FromRows c s visible first stage Y.K (Y.A false) (nearTest c g space) T₀ 1 B U₀ →
    FromRows c s visible first stage Y.K (Y.A true) (nearTest c g space) Tg 1 B Ug →
    0 < B → (∀ t i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (Y.K i) (Y.A t i) (nearTest c g space) d) →
    ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
      Tendsto L atTop atTop → (∀ n, 0 < L n) → Tendsto b atTop (𝓝 0) →
      (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
      ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
      (∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(23/32:ℝ))) →
      (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
      ∀ᶠ n in atTop, let V : Auto := Z.inner.map.trans (U₀.symm.trans Ug)
        ‖turnLaunch c V (L n) (b n • u n) -
          turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n)‖ ≤ L n^(-7/8:ℝ) := by
  obtain ⟨space₀,test⟩ := opening_square_pair Y hδ ha hW g
  refine ⟨space₀,?_⟩
  intro space hs s first T₀ Tg B U₀ Ug left right hB forms m z L b u j hL hp hb hu ρ hρ hr small hm
  have hStage := W.unbounded.comp ((tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp hL)
  have hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)) := by
    filter_upwards [small,hStage.eventually_ge_atTop 1] with n hn hOne
    exact hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hOne) (by norm_num)) zero_le_two)
  obtain ⟨y,w,hy,rot,hw,raw⟩ := opening_small_exit Y hF hPay hδ ha z hL hp hb hu hρ hr hSmall hm
  have inverse := opening_square_exit rot z hL hb hu hρ hr hy hw small (test space hs left right hB forms)
  filter_upwards [raw,inverse,hL.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp hL).eventually_ge_atTop 13]
    with n hRaw hInv hl hCoeff V
  let last : completedHilbert.E :=
    pulseLabFrame (base c) completedSectors (L n) (L n • y n) (w n)
  let start := turnLaunch c Z.inner.map (L n) (b n • u n)
  have hMid : ‖Ug (U₀.symm start) - last‖ ≤ 6 * L n^(-15/16:ℝ) + (L n)⁻¹ := by
    rw [← Ug.symm.norm_map,map_sub,Ug.symm_apply_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U₀.symm last) _).trans ?_
    rw [← map_sub,U₀.symm.norm_map]
    exact add_le_add hRaw.1 hInv
  refine (norm_sub_le_norm_sub_add_norm_sub _ last _).trans ?_
  rw [norm_sub_rev last]
  refine (add_le_add hMid hRaw.2).trans ?_
  have hPrice : (L n)⁻¹ ≤ L n^(-15/16:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  calc
    _ ≤ 13 * L n^(-15/16:ℝ) := by linarith only [hPrice]
    _ ≤ L n^(1/16:ℝ) * L n^(-15/16:ℝ) :=
      mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (hp n).le _)
    _ = _ := by rw [← Real.rpow_add (hp n)]; norm_num

end QG.Scalar.Dynamics.Einstein
