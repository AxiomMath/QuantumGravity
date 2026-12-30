import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHighCut
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadLowSquare
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadPairFloor
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLegSquare
import QG.Scalar.Dynamics.Radiation.Shares.BroadSquareHigh

/-! Frequency-pair prices for a unit-strength orbit entry. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation Recognition Witness Canonical
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The low energy projection is fixed by the pair, and the high energy
projection is controlled by the supplied comparison on its square cap. -/
private theorem orbit_square_rapid {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ Dg : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    {L : ℕ → ℝ} {x : ℕ → Amp}
    (Q : PhysicalWord S Y motion s first D₀ Dg shell)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    {H : ℝ} (hH : 0 < H) (hSmall : ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
        H*(S.design.windows.stage ((L n)^5) : ℝ)^(-(23/32) : ℝ))
    (high : ∀ K > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      let l := L n
      let r := c.mass^2*K*(S.design.windows.stage (l^5) : ℝ)^(-(23/32) : ℝ)
      ∀ y : completedHilbert.E,
        (base c).F.energy.P (Icc (c.mass*l^(2/3 : ℝ)) (l^(201/200 : ℝ))) y = y →
        ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iic r) y = y →
        ‖Q.U₀.map.symm y - Q.Ug.map.symm y‖ ≤ l^(-p)*‖y‖)
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} (hv : BroadInputs (base c) L R D v) :
    ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ‖Sub.sub (α := completedHilbert.E) ((Q.U₀.map.symm.trans Q.Ug.map) u) u‖ ≤
        (L n)^(-p)*D n := by
  let W := S.design.windows
  let U₀ : Unitary completedHilbert completedHilbert := Q.U₀.map
  let Ug : Unitary completedHilbert completedHilbert := Q.Ug.map
  let U := U₀.symm.trans Ug
  obtain ⟨K, hK, hCut⟩ := orbit_leg_square hx W hL (α := 23/32) (by norm_num) (by norm_num) hH hSmall
  intro p hp
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop (3 : ℝ), hv.1, hCut hv (p+1) hp',
    hL.eventually (broad_low_square c), hL.eventually (broad_pair_floor_cut c W),
    hL.eventually (broad_pair_floor Q hFirst), high K hK (p+1) hp']
    with n hLarge hRange hCut hLow hFloorCut hFloor hHigh
  intro u
  have hL₀ : 0 < L n := (by norm_num : (0 : ℝ) < 3).trans_le hLarge
  obtain ⟨z, hApprox, hNorm, hLeg, hEnergy, hCap, hSupport⟩ := hCut
  have hSquare := fun m => (hSupport m).mono fun _ hk hn => (hk hn).2
  let a : completedHilbert.E := (base c).F.energy.P (Iic (c.mass*(L n)^(2/3 : ℝ))) z
  let y : completedHilbert.E := z-a
  have ha := hFloorCut (hLow hRange.2.1 hLeg hCap)
  have hFix : U a = a := hFloor a ha.1 ha.2
  obtain ⟨hYE, hYSq, hYN⟩ := broad_pair_high_cut c W K (L n) hEnergy hSquare
  have hImage : Ug (U₀.symm y - Ug.symm y) = U y - y :=
    (map_sub Ug _ _).trans
      (congrArg (fun z : completedHilbert.E => Ug (U₀.symm y) - z) (Ug.apply_symm_apply y))
  have hPair : ‖U y - y‖ ≤ (L n)^(-(p+1))*D n := calc
    _ = ‖Ug (U₀.symm y - Ug.symm y)‖ := congrArg norm hImage.symm
    _ = ‖U₀.symm y - Ug.symm y‖ := Ug.norm_map _
    _ ≤ (L n)^(-(p+1))*‖y‖ := hHigh y hYE hYSq
    _ ≤ _ := mul_le_mul_of_nonneg_left (hYN.trans hNorm) (Real.rpow_nonneg hL₀.le _)
  have hDiff : U z - z = U y - y := by
    dsimp only [y]
    rw [map_sub, hFix]
    abel
  have hFixed : ‖U z-z‖ ≤ (L n)^(-(p+1))*D n := by
    rw [hDiff]
    exact hPair
  have hD : 0 ≤ D n := (norm_nonneg z).trans hNorm
  change ‖U u-u‖ ≤ (L n)^(-p)*D n
  calc
    _ ≤ ‖U u-U z‖ + ‖U z-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖U u-U z‖ + (‖U z-z‖ + ‖z-u‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ 3*((L n)^(-(p+1))*D n) := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev z u]
      linarith only [hApprox, hFixed]
    _ ≤ _ := broad_tail_absorb hL₀ hLarge hD

variable {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

/-- Both required prices on the broad ball and on every joint column. -/
theorem orbit_frequency_pair (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x)
    {H : ℝ} (hH : 0 < H) (hSmall : ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
        H*(S.design.windows.stage ((L n)^5):ℝ)^(-(23/32):ℝ)) :
    let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
    BroadColumnPrice c L (broadFrameLabel c L x) (fun _ w => ‖U w-w‖) := by
  intro U
  apply broadColumnPrice_of_rapid (U := fun _ => U) hL
  intro φ hφ R N v hv
  exact orbit_square_rapid Q hFirst (hL.comp hφ) (hx.subseq hφ)
    hH (hφ.eventually hSmall) (broad_square_high Q hW hδ hSpace (hL.comp hφ)) hv

end QG.Scalar.Dynamics.Einstein
