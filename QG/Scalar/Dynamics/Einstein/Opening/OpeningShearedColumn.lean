import QG.Scalar.Dynamics.Einstein.Opening.OpeningTransport

/-! The exact sheared opening has a normalized column on the joint energy scale. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Scattering Recognition QG.Spectral
open QG.Geometry (freeEnergy)
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- One jointly controlled column gives the exact sheared launch at every date
for every final unitary. -/
theorem opening_sheared_column {c : Constants} {m : ℕ} (z : Fin m → Label)
    {L b : ℕ → ℝ} {u : ℕ → Label} (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1) :
    ∃ v : ℕ → completedHilbert.E,
      JointColumn (completedSectors.jointEnergy c.hbar 1) L v ∧
      (∀ n, ‖v n‖ = 1) ∧
      ∀ n (U : Unitary completedHilbert completedHilbert),
        turnLaunch c U (L n) (b n • u n) =
          U (completedSectors.scaling (L n) (completedSectors.displacement
            (L n • responseLargeKickCenterLabel (lateShear c) (hp n)
              (amplitude c.hbar (b n • u n))) (v n))) := by
  let S := completedSectors
  let a := fun n => b n • u n
  let f := fun n => amplitude c.hbar (a n)
  let x := fun n => responseLargeKickCenterLabel (lateShear c) (hp n) (f n)
  let Q := fun n => (responseLargeKickQuadratic (lateShear c) (hp n) (f n)).action S whiteBasis
    (-1 / c.hbar)
  let K := insert (0 : Label) (range a)
  have hK : IsCompact K := opening_shrinking_compact z b u hb hu
  have hQuad : JointColumn (S.jointEnergy c.hbar 1) L (fun n => Q n S.vac) := by
    intro m ε hε
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hL.eventually (newton_initial_residual_graph (lateShear c) S whiteBasis K hK m ε hε)]
      with n step
    obtain ⟨y, hy, hyN⟩ := step (hp n) (a n) (mem_insert_of_mem _ (mem_range_self n)) _ _
      (relativeEntry_vacuum_joint_graph S c.hbar m)
    refine ⟨y, hy, ?_⟩
    simpa only [S.vac_norm, mul_one, one_mul] using hyN
  choose ω hω phase using fun n => (response_large_kick_displaced_center
    (lateShear c) S whiteBasis (hp n) (amplitude_valid c.quantum (a n))).2
  refine ⟨fun n => ω n • Q n S.vac,
    hQuad.smul zero_le_one (.of_forall fun n => (hω n).le), ?_, ?_⟩
  · intro n
    change ‖ω n • Q n S.vac‖ = 1
    rw [norm_smul, hω, one_mul, LinearIsometryEquiv.norm_map, S.vac_norm]
  · intro n U
    have he : turnLaunch c U (L n) (a n) =
        ω n • U (S.scaling (L n) (S.displacement (L n • x n) (Q n S.vac))) := by
      unfold turnLaunch
      have hd : L n • dilate (L n) (amplitude c.hbar (a n)) =
          dilate (L n) (L n • amplitude c.hbar (a n)) :=
        (dilate_smul_amp (L n) (L n) (amplitude c.hbar (a n))).symm
      rw [hd, phase n, map_smul]
    change turnLaunch c U (L n) (a n) =
      U (S.scaling (L n) (S.displacement (L n • x n) (ω n • Q n S.vac)))
    rw [he, map_smul, map_smul, map_smul]

end QG.Scalar.Dynamics.Einstein
