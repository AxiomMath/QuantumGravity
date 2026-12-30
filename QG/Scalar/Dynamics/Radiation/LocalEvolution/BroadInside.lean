import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadExteriorBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadExteriorVisible
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadExteriorGrid
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadWaveOps
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardInput

/-! Fixed interior spectral tests for both signed colour paths. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The common level absorbs a relative drift of 1/4000 before either
the interval grid or the interior date is tested. -/
def broadGridLevel (c : Constants) (l d : ℝ) := l*((d+d/4000)/c.mass)/8

/-- The local colour has no carrier grid. On a global colour one
fixed grid excludes the carrier across the entire enlarged band. -/
def BroadWindowTest (c : Constants) (W : Windows) (Ec l d : ℝ) (t : Bool)
    (I : Finset (Set ℝ)) : Prop :=
  (∀ V ∈ I, MeasurableSet V) ∧ (t = false → I = ∅) ∧
    (t = true → ∀ m (k : Shell m), (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 →
      (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 7*broadGridLevel c l d/4) →
      ¬ Canonical.CellRegion.carrier c W Ec k)

/-- The inner support of the fixed cut. The energy consumed by legs
below the infrared threshold is charged in total, including on the
unbounded occupation tail. -/
def BroadInside (c : Constants) (W : Windows) (l d : ℝ) (I : Finset (Set ℝ))
    (v : completedHilbert.E) : Prop :=
  ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
    (freeTotal c.hbar k).1 ∈ newtonColourBand d (1/2) ∧
    (∀ i, c.hbar*‖k i‖ ≤ l^(-(56/100):ℝ)) ∧
    (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) ≤ d/2000 ∧
    32*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 ∧
    ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ broadGridLevel c l d

variable {l d : ℝ} {I : Finset (Set ℝ)} {v : completedHilbert.E}

theorem BroadInside.restrict (h : BroadInside c W l d I v)
    {w : completedHilbert.E} (hw : ∀ m, ∀ᵐ k ∂volume,
      completedSectors.wave m w k ≠ 0 → completedSectors.wave m v k ≠ 0) :
    BroadInside c W l d I w := by
  intro m
  filter_upwards [h m,hw m] with k hk hs hne
  exact hk (hs hne)

theorem BroadInside.energy (h : BroadInside c W l d I v) :
    (base c).F.energy.P (newtonColourBand d (1/2)) v = v := by
  have mask := broad_wave_energy c
    (show MeasurableSet (newtonColourBand d (1/2)) from measurableSet_Icc)
  apply (broad_wave_ops c mask).2.2.2.1
  exact fun m => (h m).mono fun _ hk hne => (hk hne).1

theorem broad_grid_level_pos (c : Constants) (hl : 0 < l) (hd : 0 < d) :
    0 < broadGridLevel c l d := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  dsimp only [broadGridLevel]
  positivity

/-- The fixed exterior projection acts as the identity on every
inner column, before the raw generator is applied. -/
theorem BroadInside.exterior (h : BroadInside c W l d I v)
    (hl : 1 ≤ l) (hd : 0 < d) (hd' : d ≤ 2*l)
    {q : ℝ} (hq : q = (W.stage (l^5):ℝ)^(-(23/32):ℝ))
    (hq₀ : 0 < q) (hSmall : 4*l*(l^2)⁻¹ ≤ c.mass^2*q) :
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      BroadExterior c l d q (21*broadGridLevel c l d/20) I m k := by
  have hl₀ := zero_lt_one.trans_le hl
  have ht := broad_grid_level_pos c hl₀ hd
  have hEdge : (l^2)⁻¹ ≤ l^(-(19/10):ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_neg hl₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  intro m
  filter_upwards [h m] with k hk hne
  obtain ⟨hE,hLeg,hLow,hSq,hGrid⟩ := hk hne
  change d-(1/2)*(d/1000) ≤ (freeTotal c.hbar k).1 ∧
    (freeTotal c.hbar k).1 ≤ d+(1/2)*(d/1000) at hE
  have hCap : (freeTotal c.hbar k).1 ≤ 4*l := by linarith only [hd,hd',hE.2]
  rw [← hq] at hSq
  refine ⟨fun i => (hLeg i).trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)),?_,
    broad_exterior_square c hl₀ hq₀ hSmall k hCap (by linarith only [hSq,hq₀]),
    broad_grid_exterior c hl₀ I k (fun V hV => (hGrid V hV).trans (by linarith only [ht]))⟩
  have split : (freeTotal c.hbar k).1 ≤
      (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) +
      (∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) := by
    rw [freeTotal_time,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have he := mul_nonneg c.quantum.le (norm_nonneg (k i))
    split_ifs with low high high'
    · exact le_add_of_nonneg_left he
    · exact (add_zero _).symm.le
    · exact (zero_add _).symm.le
    · exact (low ((lt_of_not_ge high').trans_le hEdge)).elim
  linarith only [hd,hE.1,hLow,split]

end QG.Scalar.Dynamics.Radiation
