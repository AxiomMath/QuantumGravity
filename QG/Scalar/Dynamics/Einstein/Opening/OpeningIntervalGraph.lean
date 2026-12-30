import QG.Scalar.Dynamics.Einstein.Opening.OpeningGeneratorDifference
import QG.Scalar.Dynamics.Einstein.Opening.OpeningColourPhysical
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMeetingCorrection
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion

/-! `sp:II:dy:subtract`. Compare the installed and raw generators on one moving band. The
interval is chosen at entry and stays fixed throughout the colour, including through a slab
boundary. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newtonColourInput newtonColourVisible)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible first : ℕ} {η Ec δ a B : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {s : Schedule}
    {T : Bool → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}

local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "stage" => (fun k => W.stage (r k))

/-- Coherent entrance and count prices at the common meeting scale. -/
structure OpeningBand (c : Constants) (W : Windows) (J L d : ℝ) (f : Amp) : Prop where
  valid : Amplitude f
  weighted : ∀ j, Amplitude (weightAmp (labelWeight j) f)
  energy : Amplitude (toEnergy c f)
  lower : L^(-1/100:ℝ) ≤ normAmp (toEnergy c f)^2
  size : normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ)
  drift : |L * normAmp (toEnergy c f)^2 - d| ≤ d/4000
  load : ∃ A : ℝ, A ≤ 1 ∧
    (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100:ℝ) ≤ A ∧
    (⌈A*L^2⌉₊ : ℝ)+1 ≤ J * openingSubtractionLoad c W d ∧
    (1 ≤ (W.stage (d/(8*c.mass)):ℝ)^(5/8:ℝ) * (d/L) →
      (⌈A*L^2⌉₊ : ℝ)+1 ≤ J * openingGuardLoad c W d)

/-- The two physical placements at every meeting dyad. The fluctuation
v here is on the joint cut, before the displacement. -/
def OpeningGlobalPosition (s : Schedule) (near : ℕ → Op completedHilbert)
    (i : Bool) (j' : ℕ) (L d : ℝ) (f : Amp) (v : completedHilbert.E) : Prop :=
  let w := newtonColourInput c L f v
  let F := Y.A true i ⌈L^4⌉₊ j'
  let R := newtonColourVisible c visible stage (Y.K i) d ⌈L^4⌉₊
  let E : Spectrum completedHilbert := (base c).F.energy
  ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
    let M := E.bounded (fun e => narrow c s j e * narrow c s j e)
    ∀ x, x = w ∨ x = M w →
      ‖near j x - x‖ ≤ (L^7)⁻¹ ∧ ‖near j ((F-R) x) - (F-R) x‖ ≤ L⁻¹/2

/-- Above the exclusion threshold we have equality on the vacuum replacement.
In the transition we estimate the discrepancy before making that replacement. -/
def OpeningRowTest (s : Schedule) (i : Bool) (j' : ℕ) (L d : ℝ)
    (f : Amp) (v : completedHilbert.E) : Prop :=
  1 ≤ (W.stage (d/(8*c.mass)):ℝ)^(5/8:ℝ) * (d/L) ∨
    let w := newtonColourInput c L f v
    ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
      let M := (base c).F.energy.bounded (fun e => narrow c s j e * narrow c s j e)
      ∀ x, x = w ∨ x = M w →
        ‖Y.A true i ⌈L^4⌉₊ j x - Y.A true i ⌈L^4⌉₊ j' x‖ ≤ L⁻¹

variable {V X : Auto} {i : Bool} {J : ℝ}

/-- One physical generator and its signed Stone flow on the entire band. -/
theorem opening_interval_graph (installed : FromRows c s visible first stage Y.K (Y.A true)
      near T 1 B V) (pos : Position c first near) (hB : 0 < B)
    (colour : Installed c s visible first stage (Y.K i) near (T i) (2*1) B X)
    (rows : ∀ᶠ d : ℝ in atTop,
      QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (Y.K i) (Y.A true i) near d)
    (spectators : ∀ k, QG.Scalar.Laboratory.NewtonRaySpectators c visible (Y.K k))
    (raw : ∀ k, Raw c visible first stage (Y.K k) (Y.A true k) 1)
    (hJ : 0 < J) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, L^(99/100:ℝ) ≤ d → d ≤ L →
      ∀ {x : Amp}, OpeningBand c W J L d x →
      ∃ (H : Spectrum completedHilbert) (P : ℝ → Auto), Stone H P ∧
        (∀ {v}, (Jc).graphBound 16 v (L^(1/4:ℝ)) →
          let u := completedSectors.scaling L (completedSectors.displacement (L • x) v)
          ‖X u - P (-1/c.hbar) u‖ ≤ (L^6)⁻¹) ∧
        ∀ {j'}, d/8 ≤ c.mass*r j' ∧ c.mass*r j' ≤ 8*d →
        ∀ {f : Amp}, OpeningBand c W J L d f →
        ∀ {v v' : completedHilbert.E}, (Jc).graphBound 16 v (L^(1/4:ℝ)) →
          (Jc).graphBound 16 v' (L^(1/4:ℝ)) → ‖v-v'‖ ≤ (L^8)⁻¹ →
          (Jc).P (Iic (L^(1/8:ℝ))) v' = v' → ‖v'‖ ≤ L^(1/4:ℝ) →
          OpeningGlobalPosition Y s near i j' L d f v' →
          OpeningRowTest Y s i j' L d f v' →
          let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
          ∃ y z, Graph (broadRawGroup Y true i j').generator.operator u y ∧
            Graph H.operator u z ∧ ‖y-z‖ ≤ 4 * L^(-31/32:ℝ) := by
  have read : ∀ᶠ d : ℝ in atTop,
      QG.Scalar.Laboratory.NewtonColourRows c s visible first stage (Y.K i) near (T i) d := by
    filter_upwards [rows] with d h
    intro σ hσ M n v hv hE
    rw [QG.Scalar.Laboratory.newton_colour_read installed pos i hv]
    exact h σ hσ n v hv hE
  obtain ⟨d₀,hD⟩ := eventually_atTop.mp (read.and (newton_global_energy Z.window))
  have correction := opening_meeting_correction Z s Y.windows Y.masks Y.profiles
    Y.masked spectators zero_le_one Y.hidden pos raw hJ
  filter_upwards [opening_colour_physical colour (by norm_num) hB read,correction,
    opening_generator_difference installed pos zero_le_one zero_le_one,
    opening_colour_input (c := c),eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop d₀]
    with L hSelect hCorrection hCompare hInput hL hLarge
  intro d hd hu x hx
  have hd₀ := (Real.rpow_pos_of_pos hL _).trans_le hd
  obtain ⟨form,energy⟩ := hD d (hLarge.trans hd)
  obtain ⟨_,hA,hMean,_⟩ := hx.load
  obtain ⟨I,D,hI,hIn,hRange,hSlab⟩ := hSelect hx.valid hx.weighted hx.energy hx.lower
    hx.size (hMean.trans hA) hd hx.drift
  refine ⟨D.generator,D.flow,D.stone,fun {_} hv => (hSlab hv).1,?_⟩
  intro j' hMeet f hf v v' hv hv' hErr hCut hNorm test agreement u
  obtain ⟨A,hA,hMean,hLoad,hExact⟩ := hf.load
  have h17 := QG.Scalar.Laboratory.newton_ray_weight hf.valid hf.weighted hf.size (m := 17) (by decide)
  have drift := hf.drift.trans (show d/4000 ≤ d/1000 by linarith only [hd₀])
  have corr := hCorrection hA hf.valid hf.weighted hf.size hMean hCut hv' hNorm
    hd hu hLoad drift i j' hMeet (fun j _ hj _ v hv => by
      obtain ⟨hIn,hOut⟩ := test j hj v hv
      exact ⟨hIn,hOut,agreement.imp hExact fun h => h j hj v hv⟩)
  let w := newtonColourInput c L f v'
  obtain ⟨hw,hCount,_⟩ := hInput hf.valid hf.weighted hf.energy hf.lower h17 hv'
  let E : Spectrum completedHilbert := (base c).F.energy
  have hSub : newtonColourBand (L*normAmp (toEnergy c f)^2) 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨hLo,hHi⟩ := abs_le.mp drift
    exact Icc_subset_Icc (by linarith only [hLo,hd₀]) (by linarith only [hHi,hd₀])
  have hw₃ : E.P (newtonColourBand d 3) w = w :=
    (congrArg (E.P (newtonColourBand d 3)) hw.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub w).trans hw)
  have hOut := (energy (Y.masks j') (Y.masked i j') _ w hCount hw₃).1
  let G := broadRawGroup Y true i j'
  obtain ⟨y,z,hy,hz,hClose⟩ := hCompare hf.valid hf.weighted hf.energy hf.lower h17 hd drift
    hI hIn D (form.form hd₀ D hI hRange) G.generator (fun m => Y.A true i m j')
    (fun m p h => ⟨G.step m p h,((Y.masked i j').step m p h).2⟩)
    hv hv' hErr hOut corr
  exact ⟨y,z,hy,hz,hClose.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.rpow_nonneg hL.le _))⟩

end QG.Scalar.Dynamics.Einstein
