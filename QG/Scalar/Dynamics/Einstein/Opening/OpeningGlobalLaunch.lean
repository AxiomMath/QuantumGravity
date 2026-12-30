import QG.Scalar.Dynamics.Einstein.Opening.OpeningGlobalArc

/-! `sp:II:dy:hits`. Telescope both physical colours through the same first exit on the
joint scale. -/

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

private theorem opening_two_colours {P Q U V : Auto} {x y z : completedHilbert.E} {ε : ℝ}
    (h : ‖P x - y‖ ≤ 4*ε) (h' : ‖U x - y‖ ≤ 3*ε)
    (k : ‖Q y - z‖ ≤ 4*ε) (k' : ‖V y - z‖ ≤ 3*ε) :
    ‖(P.trans Q) x - (U.trans V) x‖ ≤ 14*ε := by
  change ‖Q (P x) - V (U x)‖ ≤ _
  have left := (norm_sub_le_norm_sub_add_norm_sub (Q (P x)) (Q y) z)
  have right := (norm_sub_le_norm_sub_add_norm_sub (V (U x)) (V y) z)
  rw [← map_sub,LinearIsometryEquiv.norm_map] at left right
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z]
  linarith only [left,right,h,h',k,k']

/-- The true global product at the sheared label, before the occupied
factors. The comparison holds for every incident joint column. -/
theorem opening_global_launch (hF : NewtonLocalRotation Z F) (g : Bump) (s : Schedule)
    (hSchedule : ∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k))
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (Y.K i n l))
    (spectators : ∀ i, NewtonRaySpectators c visible (Y.K i))
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀, ∀ {first : ℕ} {B : ℝ}
      {T : Bool → ℕ → Op completedHilbert} {V : Auto},
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c g space) T 1 B V →
      0 < B → (∀ i, Raw c visible first stage (Y.K i) (Y.A true i) 1) →
      (∀ i, ∀ᶠ d : ℝ in atTop,
        NewtonColourRawForm c s visible first stage (Y.K i) (Y.A true i) (nearTest c g space) d) →
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
        Tendsto L atTop atTop → ∀ hp : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) →
        ((∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(5/8:ℝ)*(b n)^2) ∨
          (∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))) →
        (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
        ∀ v, JointColumn Jc L v → ∀ᶠ n in atTop,
          let x := responseLargeKickCenterLabel (lateShear c) (hp n)
            (amplitude c.hbar (b n • u n))
          let y : completedHilbert.E := frame (L n) (L n • x) (v n)
          ‖V y - openingRaw Y (j n) y‖ ≤ 14 * L n^(-15/16:ℝ) := by
  obtain ⟨space₀,test⟩ := opening_global_arc Y hF g s hSchedule acts spectators hPay hδ ha
  refine ⟨space₀,?_⟩
  intro space hSpace first B T V installed hB raw forms m z L b u j hL hp hb hu ρ hρ hr hs regimes hm v hv
  obtain ⟨X₀,X₁,hV,h₀,h₁⟩ := installed.ordered
  obtain ⟨f,g,hf,hg,_⟩ := opening_raw_transfer Y hF hPay hδ ha z hL hp hb hu hρ hr hm
  let x := fun n => responseLargeKickCenterLabel (lateShear c) (hp n)
    (amplitude c.hbar (b n • u n))
  have hx : MiddleInput b x := middle_shear (lateShear c) z hp hb hu
  have hi : OpeningIntervals c L x := OpeningIntervals.shear c z hp hL hb hu
  have hPos (n : ℕ) := (hu n).2.2
  have rot : OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)) := by
    refine hx.rotation fun k ε hε => Eventually.of_forall fun n => ?_
    change normAmp (weightAmp (labelWeight k) (x n - x n)) ≤ ε*b n
    rw [weightAmp_sub,sub_self,normAmp_zero]
    exact mul_nonneg hε.le (hPos n).le
  have time (_n : ℕ) : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  obtain ⟨w,hw,hFirst⟩ := test space hSpace installed hB raw forms z hL hp hb hu ρ hρ hr hs regimes hm
    hf hx hi rot h₀ v hv
  obtain ⟨w',_,hSecond⟩ := test space hSpace installed hB raw forms z hL hp hb hu ρ hρ hr hs regimes hm
    hg (hf.input hx tendsto_id time)
    (hf.intervals Z.scheduled hL hi tendsto_id time) (hf.rotation hx hPos rot time) h₁ w hw
  filter_upwards [hFirst,hSecond] with n first second
  rw [hV,openingRaw]
  exact opening_two_colours (P := X₀) (Q := X₁)
    (U := (broadRawGroup Y true false (j n)).flow (-1/c.hbar))
    (V := (broadRawGroup Y true true (j n)).flow (-1/c.hbar))
    first.1 first.2 second.1 second.2

end QG.Scalar.Dynamics.Einstein
