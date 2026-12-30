import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPositionRows
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPositionTransfer
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadCapture

/-! A single spatial floor for every power, both placements, the global input and the local orbit. -/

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

open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest nearTest_position nearbyLift)
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {G : ℕ → Set (Op completedHilbert)} {F : Bool → NewtonLocalGroup c}

/-- The same residual estimate on the incident vector and both partially
rotated vectors. The approximation can be chosen after the power. -/
def BroadPositionTest (Y : NewtonRows Z visible Ec δ a) (F : Bool → NewtonLocalGroup c)
    (s : Schedule) (G : ℕ → Set (Op completedHilbert)) (j p : ℕ) (H : Op completedHilbert) : Prop :=
  ∀ t b : Bool, ∀ P ∈ G j, ∀ A, A = P ∨ (∃ τ, |τ| ≤ c.hbar⁻¹ ∧ A = newtonHitPath F b P τ) →
    let ε := ((r j)^p)⁻¹
    ∀ {D : ℝ} {y z : completedHilbert.E} {n : ℕ},
      ‖y‖ ≤ D → ‖y - A y‖ ≤ ε*D → ‖z-y‖ ≤ ε*D →
      broadHitCut c j z = z → finiteCount (base c) n z →
      ∀ (e : Bool) (d : ℝ),
        let w := newtonHitPlacement c s j e d z
        let u := broadPositionRow Y t b j n w
        ‖H w - w‖ ≤ 20*ε*D ∧ ‖H u - u‖ ≤ 20*(r j)^29*ε*D

private theorem broad_position_capture (g : Bump) {j p : ℕ} {V : Set Space3}
    (hV : V ⊆ nearBand c j) (hn : broadHitCount j ≤ ⌊(r j)^5⌋₊)
    {X : ℝ → Op completedHilbert}
    (hX : BroadColumns V (nearBand_measurable c j) (broadHitCount j) 15 X) :
    ∀ᶠ u : ℝ in atTop, ∀ d,
      ‖(1-nearbyLift c (nearBand_measurable c j) g u) * X d‖ ≤ ((r j)^p)⁻¹ := by
  obtain ⟨B,hB,hBound⟩ := hX.bounded
  exact broad_band_distance c g hV hn hX.uniform hB hBound hX.count
    (inv_pos.mpr (pow_pos (radialDyad_pos j) _))

private theorem broad_spatial_diagonal (H : ℕ → ℕ → ℝ → Prop)
    (h : ∀ p, ∀ᶠ j in atTop, ∀ᶠ u in atTop, H p j u) :
    ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
      ∀ p, ∀ᶠ j in atTop, H p j (space j) := by
  have one (j : ℕ) : ∀ᶠ u : ℝ in atTop,
      ∀ p ∈ Finset.range (j+1), (∀ᶠ d : ℝ in atTop, H p j d) → H p j u := by
    apply (eventually_all_finset _).mpr
    intro p _
    by_cases hp : ∀ᶠ d : ℝ in atTop, H p j d
    · exact hp.mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (hp h').elim
  choose floor later using fun j => eventually_atTop.mp (one j)
  refine ⟨floor,fun space hs p => ?_⟩
  filter_upwards [h p,eventually_ge_atTop p] with j h' hj
  exact later j _ (hs j) p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h'

/-- This floor is chosen before the scale, fluctuation vector, central
energy, meeting window and order of accuracy. -/
theorem broad_position_floor (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ (g : Bump) (s : Schedule) {G}, BroadHitMenu c G →
      ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
        ∀ p, ∀ᶠ j in atTop, BroadPositionTest Y F s G j p (nearTest c g space j) := by
  filter_upwards [broad_position_rows c C] with j₀ rows
  intro W η Z visible Ec δ a Y hδ ha hW F rot g s G hG
  apply broad_spatial_diagonal (fun p j u =>
    BroadPositionTest Y F s G j p (nearbyLift c (nearBand_measurable c j) g u))
  intro p
  filter_upwards [broad_hit_paths rot hG p,rows Z Y hδ ha hW,broad_hit_cut c] with j paths rows cut
  unfold BroadPositionTest
  apply eventually_all.mpr
  intro t
  apply eventually_all.mpr
  intro b
  obtain ⟨V,S,hV,hReg,fin,sel,close⟩ := paths b
  obtain ⟨T,bound,agree,cols⟩ := rows t b
  let Q := broadHitCut c j
  have hQ : IsStarProjection Q := broad_band_project _ _
  have hn := Nat.le_of_succ_le cut.2.1
  let X (R : Op completedHilbert) (e : Bool) (d : ℝ) := newtonHitPlacement c s j e d * (R * Q)
  let H (u : ℝ) := nearbyLift c (nearBand_measurable c j) g u
  have hCapture (R : Op completedHilbert) (hR : R ∈ S) (e : Bool) :
      ∀ᶠ u in atTop, ∀ d, ‖(1-H u) * X R e d‖ ≤ ((r j)^p)⁻¹ ∧
        ‖(1-H u) * (T * X R e d)‖ ≤ ((r j)^p)⁻¹ := by
    have hX := broad_placement (nearBand_measurable c j) hV (sel R hR) c s j (broadHitCount j) e
    filter_upwards [broad_position_capture (p := p) g hV hn (hX.lower hV),
      broad_position_capture (p := p) g hV hn (cols hV hReg hX)] with u inB outB d
    exact ⟨inB d,outB d⟩
  filter_upwards [(eventually_all_finite fin).mpr fun R hR => eventually_all.mpr (hCapture R hR)]
    with u cap P hP A hA ε D y z n hy ha' hz hQz hCount e d w v
  obtain ⟨R,hR,hClose⟩ := close P hP A hA
  have hA' : ‖A‖ ≤ 1 := by
    rcases hA with rfl | ⟨τ,_,rfl⟩
    · exact ((hG j).2 _ hP).1.norm_le
    · exact broad_hit_path_norm F b P τ ((hG j).2 P hP).1
  have hH : ‖H u‖ ≤ 1 := by
    refine (H u).opNorm_le_bound zero_le_one fun z => ?_
    rw [one_mul]
    exact (nearTest_position c g (fun _ => u) 0).contract j (Nat.zero_le _) z
  have hTail : ‖y - Q y‖ ≤ ε * D := by
    have he : (1-Q) (y-z) = y - Q y := by
      rw [sub_apply,one_apply_eq_self,map_sub,show Q z = z from hQz]
      abel
    rw [← he]
    exact ((1-Q).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hQ.one_sub.norm_le).trans
        ((norm_sub_rev _ _).trans_le hz))
  have hPlace := newton_hit_residual_placements c s j n d e
  have hw : finiteCount (base c) n w :=
    (DFunLike.congr_fun hPlace.2.1.symm.eq z).trans (congrArg (newtonHitPlacement c s j e d) hCount)
  have hv : v = T w := agree n w hw
  rw [hv]
  exact broad_position_transfer Q R A (newtonHitPlacement c s j e d) T (H u)
    (inv_nonneg.mpr (pow_nonneg (radialDyad_pos j).le p)) ((norm_nonneg _).trans hy)
    (one_le_pow₀ (radialDyad_one_le j)) hQ (sel R hR).project hA' hPlace.1 bound hH
    hy ha' hTail hz hClose (cap R hR e d).1 (cap R hR e d).2

end QG.Scalar.Dynamics.Radiation
