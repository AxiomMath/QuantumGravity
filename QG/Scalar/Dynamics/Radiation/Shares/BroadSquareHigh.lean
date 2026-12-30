import QG.Scalar.Dynamics.Radiation.Shares.BroadSquareOrdered
import QG.Scalar.Dynamics.Radiation.Shares.BroadSquareIntervals
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareRapid
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

/-! The small-square branch of the installed outer pair, including all infrared multiplicities. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open Recognition Witness
open QG.Scalar.Integration.RegisteredNearby (PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)

variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- Uniformly compare the inverse products above the low-energy floor.
The position requirement precedes the choice of the column and power. -/
theorem broad_square_high (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hL : Tendsto L atTop atTop) :
    ∀ K > (0:ℝ), ∀ p > (0:ℝ), ∀ᶠ n in atTop,
      let l := L n
      let q := c.mass^2*K*(S.design.windows.stage (l^5):ℝ)^(-(23/32):ℝ)
      ∀ y : completedHilbert.E,
        (base c).F.energy.P (Icc (c.mass*l^(2/3:ℝ)) (l^(201/200:ℝ))) y = y →
        ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iic q) y = y →
        ‖Q.U₀.map.symm y - Q.Ug.map.symm y‖ ≤ l^(-p)*‖y‖ := by
  intro K hK p _
  let B := c.mass * r visible / 2
  have hB : 0 < B := half_pos (mul_pos (mass_pos c) (radialDyad_pos _))
  obtain ⟨k,hk⟩ := broad_square_exponents c B p
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp
    (broad_square_intervals Y hδ S.fit.region.a_pos hW S.design.g hSpace
      Q.localRows Q.globalRows k)
  filter_upwards [hL.eventually (hk d₀), broad_pair_high_scale c S.design.windows hK hL,
    hL.eventually_ge_atTop 58] with n hRange hScale hLarge
  intro l q y hy hSq
  obtain ⟨hl,hFloor,hStart,hMin,hMax,hInverse⟩ := hRange
  obtain ⟨hq,hCover⟩ := hScale
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hLoss : 58*l^(-(p+1)) ≤ l^(-p) := calc
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hl₀.ne', show -(p+1)+1 = -p by ring]
  refine le_trans (broad_square_ordered Q.localRows.ordered Q.globalRows.ordered hB
    (hFloor.trans hMin) (Real.rpow_nonneg hl₀.le _) hq (Real.rpow_nonneg hl₀.le _)
    ?_ y hy hSq) (mul_le_mul_of_nonneg_right hLoss (norm_nonneg _))
  intro d hd w hw i U hU hSub X X' t ht v hv
  have hd' := hMin.trans hd.1
  obtain ⟨hLo,hHi⟩ := hCover d ⟨hd',hd.2.trans hMax⟩
  have hCap : 2*w ≤ (S.design.windows.stage (32*d/c.mass):ℝ)^(-11/16:ℝ)/2 := by
    refine le_trans ?_ hHi
    linarith only [hw.2]
  exact (hd₀ d (hStart.trans hd') w (hLo.trans hw.1) hCap i
    hU hSub X X' ht v hv).mono (hInverse d hd')

/-- Both required prices on the broad ball and on every joint column. -/
theorem broad_frequency_pair (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x)
    {H : ℝ} (hH : 0 < H) (hSmall : ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
        H*(S.design.windows.stage ((L n)^5):ℝ)^(-(23/32):ℝ)) :
    let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
    BroadColumnPrice c L (broadFrameLabel c L x) (fun _ w => ‖U w-w‖) := by
  intro U
  apply broadColumnPrice_of_rapid (U := fun _ => U) hL
  intro φ hφ R N v hv
  exact broad_square_rapid Q hFirst (hL.comp hφ) (hb.comp hφ) (hx.subseq hφ)
    hH (hφ.eventually hSmall) (broad_square_high Q hW hδ hSpace (hL.comp hφ)) hv

/-- Specialization at a prescribed local amplitude scale. -/
theorem broad_square_pair (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x)
    (hSmall : ∀ᶠ n in atTop,
      (b n)^2 ≤ 2*(S.design.windows.stage ((L n)^5):ℝ)^(-(23/32):ℝ)) :
    let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
    BroadColumnPrice c L (broadFrameLabel c L x) (fun _ w => ‖U w-w‖) := by
  obtain ⟨K,hK,hFreq⟩ := hx.frequency_size
  apply broad_frequency_pair Q hW hδ hSpace hFirst hL hb hx (H := K*2) (by positivity)
  filter_upwards [hSmall,hFreq] with n hn hF
  rw [mul_assoc]
  exact hF.trans (mul_le_mul_of_nonneg_left hn hK.le)

end QG.Scalar.Dynamics.Radiation
