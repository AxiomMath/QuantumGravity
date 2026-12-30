import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledPass
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid

/-! Combine the two entrance comparisons at the same laboratory column. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Einstein Witness QG.Spectral
open ScalarModel.BH (Schedule)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Adding two column errors retains both the growing-ball price and the
estimate at every inverse power on joint columns. -/
theorem BroadColumnPrice.triangle {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {r s t : ℕ → completedHilbert.E → ℝ} (hL : Tendsto L atTop atTop)
    (hr : BroadColumnPrice c L a r) (hs : BroadColumnPrice c L a s)
    (ht : ∀ n u, t n u ≤ r n u + s n u) : BroadColumnPrice c L a t := by
  constructor
  · intro φ hφ R D v hv ξ hξ
    have hξ₂ : 0 < ξ/2 := div_pos hξ (by norm_num)
    have hScale := hL.comp hφ
    have hPower := (tendsto_rpow_atTop hξ₂).comp hScale
    filter_upwards [hr.1 φ hφ R D v hv (ξ/2) hξ₂, hs.1 φ hφ R D v hv (ξ/2) hξ₂,
      hScale.eventually_ge_atTop 1, hPower.eventually_ge_atTop 2, hv.1]
      with n hnR hnS hl hFactor hInput
    let l := L (φ n)
    let y := pulseLabFrame (base c) completedSectors l (a (φ n)) (v n)
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have hPrice : 2 * l^(-93/100+ξ/2:ℝ) ≤ l^(-93/100+ξ:ℝ) := calc
      _ ≤ l^(ξ/2:ℝ) * l^(-93/100+ξ/2:ℝ) :=
        mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hl₀.le _)
      _ = _ := by rw [← Real.rpow_add hl₀]; congr 1; ring
    change t (φ n) y ≤ l^(-93/100+ξ:ℝ)*R n^(3/2:ℝ)*D n
    calc
      _ ≤ r (φ n) y + s (φ n) y := ht _ _
      _ ≤ l^(-93/100+ξ/2:ℝ)*R n^(3/2:ℝ)*D n +
          l^(-93/100+ξ/2:ℝ)*R n^(3/2:ℝ)*D n := add_le_add hnR hnS
      _ = (2*l^(-93/100+ξ/2:ℝ))*R n^(3/2:ℝ)*D n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg (zero_le_one.trans hInput.1) _))
        ((norm_nonneg _).trans hInput.2.2)
  · intro v hv p hp
    have hp₁ : 0 < p+1 := by positivity
    filter_upwards [hr.2 v hv (p+1) hp₁, hs.2 v hv (p+1) hp₁, hL.eventually_ge_atTop 2]
      with n hnR hnS hl
    let l := L n
    let y := pulseLabFrame (base c) completedSectors l (a n) (v n)
    have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 2).trans_le hl
    change t n y ≤ l^(-p)
    calc
      _ ≤ r n y + s n y := ht _ _
      _ ≤ l^(-(p+1)) + l^(-(p+1)) := add_le_add hnR hnS
      _ = 2 * l^(-(p+1)) := (two_mul _).symm
      _ ≤ l * l^(-(p+1)) := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl₀.le _)
      _ = _ := by rw [mul_comm, ← Real.rpow_add_one hl₀.ne']; congr 1; ring

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}

/-- The two installed comparisons combine on the common entrance column.
Cancelling the unitary factors leaves the local error at that same column. -/
theorem broad_pair_of_turns (Q : PhysicalWord S Y motion s first D D' shell)
    {L : ℕ → ℝ} {x : ℕ → Amp} {j : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hl : BroadColumnPrice c L (broadFrameLabel c L x) (fun _ u => ‖Z.inner.map u - Q.U₀.map u‖))
    (hg : BroadColumnPrice c L (broadFrameLabel c L x)
      (fun n u =>
        let G : Unitary completedHilbert completedHilbert := Q.Ug.map
        ‖G u - openingRaw Y (j n) u‖)) :
    BroadPairAgreement Q j L x := by
  unfold BroadPairAgreement
  apply BroadColumnPrice.triangle hL hl hg
  intro n u
  let U : Unitary completedHilbert completedHilbert := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
  let G : Unitary completedHilbert completedHilbert := Q.Ug.map
  let F : Unitary completedHilbert completedHilbert := Q.U₀.map
  let R : Unitary completedHilbert completedHilbert := Z.inner.map
  have hLocal : ‖U u - G u‖ = ‖R u - F u‖ := by
    change ‖G (F.symm (R u)) - G u‖ = _
    rw [← map_sub, G.norm_map, ← F.norm_map, map_sub, F.apply_symm_apply]
  change ‖U u - openingRaw Y (j n) u‖ ≤ ‖R u - F u‖ + ‖G u - openingRaw Y (j n) u‖
  exact (norm_sub_le_norm_sub_add_norm_sub (U u) (G u) (openingRaw Y (j n) u)).trans_eq
    (by rw [hLocal])

end QG.Scalar.Dynamics.Radiation
