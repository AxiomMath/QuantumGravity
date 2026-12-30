import QG.Scalar.Dynamics.Einstein.Opening.OpeningGlobalLaunch
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalLaunch
import QG.Scalar.Dynamics.Einstein.Opening.OpeningShearedColumn

/-! `sp:II:dy:subtract`. Restore the actual correcting factors on the normalized finite
plane above the moving count threshold. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open QG.Scalar.Laboratory (NewtonRaySpectators NewtonColourRawForm NewtonLocalRotation NewtonLocalGroup)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

variable {s : Schedule} {near : ℕ → Op completedHilbert}
    {first : ℕ} {T : Bool → ℕ → Op completedHilbert} {V X : Auto} {B J : ℝ}

local notation "stage" => (fun k => W.stage (r k))

variable {F : Bool → NewtonLocalGroup c}

private theorem opening_restoration_cost (L : ℝ) (hL : 1 ≤ L)
    (h : 16 ≤ L^(1/40:ℝ)) :
    2*L^(-9/10:ℝ) + 14*L^(-15/16:ℝ) ≤ L^(-7/8:ℝ) := by
  calc
    _ ≤ 2*L^(-9/10:ℝ) + 14*L^(-9/10:ℝ) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num))
    _ = 16*L^(-9/10:ℝ) := by ring
    _ ≤ L^(1/40:ℝ)*L^(-9/10:ℝ) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (zero_le_one.trans hL) _)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hL)]; norm_num

/-- On the large branch, inversion uses the same first launch as
the two forward colour comparisons. -/
theorem opening_large (hF : NewtonLocalRotation Z F) (g : Bump) (s : Schedule)
    (hSchedule : ∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k))
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (Y.K i n l))
    (spectators : ∀ i, NewtonRaySpectators c visible (Y.K i))
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop, ∀ space ≥ space₀,
      ∀ {B : ℝ} {T₀ Tg : Bool → ℕ → Op completedHilbert}
      {U₀ Ug : Auto},
      FromRows c s visible first stage Y.K (Y.A false) (nearTest c g space) T₀ 1 B U₀ →
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c g space) Tg 1 B Ug →
      0 < B → (∀ t i, ∀ᶠ d : ℝ in atTop,
        NewtonColourRawForm c s visible first stage (Y.K i) (Y.A t i) (nearTest c g space) d) →
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
        Tendsto L atTop atTop → (∀ n, 0 < L n) → Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) →
        ((∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(5/8:ℝ)*(b n)^2) ∨
          (∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))) →
        (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
        ∀ᶠ n in atTop, let V : Auto := Z.inner.map.trans (U₀.symm.trans Ug)
          ‖turnLaunch c V (L n) (b n • u n) - turnLaunch c (openingRaw Y (j n)) (L n)
            (b n • u n)‖ ≤ L n^(-7/8:ℝ) := by
  obtain ⟨d₀,localTurn⟩ := opening_local_launch hF g s Y.hidden acts spectators Y.ray
  obtain ⟨dg,globalTurn⟩ := opening_global_launch Y hF g s hSchedule acts spectators hPay hδ ha
  refine ⟨d₀ ⊔ dg,?_⟩
  filter_upwards [Y.raw] with first raw
  intro space hSpace B T₀ Tg U₀ Ug localRows globalRows hB forms m z L b u j hL hp hb hu ρ hρ hr hs regimes hm
  obtain ⟨v,hv,hNorm,launch⟩ := opening_sheared_column (c := c) z hL hp hb
    (fun n => ⟨(hu n).1,(hu n).2.1⟩)
  let x := fun n => responseLargeKickCenterLabel (lateShear c) (hp n)
    (amplitude c.hbar (b n • u n))
  have hx : MiddleInput b x := middle_shear (lateShear c) z hp hb hu
  have rot : OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)) := by
    refine hx.rotation fun k ε hε => Eventually.of_forall fun n => ?_
    change normAmp (weightAmp (labelWeight k) (x n - x n)) ≤ ε*b n
    rw [weightAmp_sub,sub_self,normAmp_zero]
    exact mul_nonneg hε.le (hu n).2.2.le
  have left := localTurn space (le_trans le_sup_left hSpace) first localRows hB (raw false)
    (forms false) z hL hp hb hu ρ hρ hr hs hx rot v hv (fun n => (hNorm n).le)
  have right := globalTurn space (le_trans le_sup_right hSpace) globalRows hB (raw true)
    (forms true) z hL hp hb hu ρ hρ hr hs regimes hm v hv
  filter_upwards [left,right,hL.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).comp hL).eventually_ge_atTop 16]
    with n hl hr hn hRate V
  let y : completedHilbert.E := frame (L n) (L n • x n) (v n)
  rw [launch,launch]
  let R : Auto := Z.inner.map
  have hCompare : ‖V y - Ug y‖ ≤ 2 * L n^(-9/10:ℝ) := by
    change ‖Ug (U₀.symm (R y)) - Ug y‖ ≤ _
    rw [← map_sub,Ug.norm_map,← U₀.norm_map,map_sub,U₀.apply_symm_apply]
    exact hl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Ug y) _).trans
    ((add_le_add hCompare hr).trans (opening_restoration_cost _ hn hRate))

end QG.Scalar.Dynamics.Einstein
