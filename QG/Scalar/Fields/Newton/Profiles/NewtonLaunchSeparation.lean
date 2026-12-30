import QG.Scalar.Fields.Newton.Cubic.NewtonInitialFrame
import QG.Scalar.Fields.Newton.Profiles.NewtonLowSeparation
import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFloor

/-! Excluding true low energies on a fixed nonzero Newton load. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory (newton_energy_label newton_hit_entry_floor)
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private newtonOpening_compact_center from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The actual launched vector has a first centred free graph of
subpower size after pulling back through the field identification.
The fitted centre has a uniform positive energy floor at fixed load. -/
theorem newton_launch_separation {c : Constants} {x : Realized c} {F : Factors x}
    (hF : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {z : Label} (hz : 0 < normAmp (energyData c z)) :
    ∀ᶠ L : ℝ in atTop,
      ‖x.D.energy.P (Iic (L^(1/2:ℝ))) (launch w z L)‖ ≤ L^(-15/16:ℝ) := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hVac : x.J S.vac = x.o := by
    have hv : x.o = S.vac := by
      change x.C.D.S.vacuum = S.vac
      rw [x.Q.vacuum,hx]
      rfl
    exact hv ▸ fieldMap_preserves_vacuum hF
  obtain ⟨b,hb,floor⟩ := newton_hit_entry_floor A hz
  obtain ⟨C,hC,free⟩ := newton_free_deviation (c := c) S
  choose H _ bound using fun m => newtonOpening_compact_center A {z} isCompact_singleton m
  have grow := tendsto_rpow_atTop (show (0:ℝ) < 1/64 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), grow.eventually_ge_atTop (1+C*H 2),
    newton_low_separation S hFree ho hb,
    newton_initial_residual_graph A S B {z} isCompact_singleton 1 (1/64) (by norm_num)]
    with L hLarge hC₀ low residual
  have hL := zero_lt_one.trans_le hLarge
  let f := amplitude c.hbar z
  let d := responseLargeKickCenterLabel A hL f
  let Q := (responseLargeKickQuadratic A hL f).action S B (-1/c.hbar)
  let v := S.scaling L (S.displacement (L • d) (Q S.vac))
  obtain ⟨hd,ζ,hζ,split⟩ := response_large_first_kick_displaced_center w A S B hx hL
    (amplitude_valid c.quantum z)
  have hFrame : x.J.symm (launch w z L) = ζ • v := by
    have h := split S.vac
    have hdil : dilate L (L • f) = L • dilate L f := dilate_smul_amp L (L : ℂ) f
    rw [S.scaling_vac hL,hVac,hdil] at h
    exact h
  have hw (n : ℕ) : Amplitude (weightAmp (labelWeight n) d) := (bound n hL z rfl).1
  have he : Amplitude (toEnergy c d) :=
    (Geometry.Dirichlet.amplitude_norm_of_X (newton_energy_label c 2 hd (hw 3)).1).1
  obtain ⟨u,hu,huN⟩ := residual hL z rfl S.vac S.vac
    (relativeEntry_vacuum_joint_graph S c.hbar _)
  rw [S.vac_norm,mul_one] at huN
  obtain ⟨y,hy,hyN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hu).2
  rw [Nat.cast_one] at hy
  obtain ⟨g,hg,hgN⟩ := free hLarge hd hw hy
  rw [free_center_energy c d he] at hgN
  refine low _ (ζ • g) (L * normAmp (toEnergy c d)^2) ?_ ?_ ?_ ?_
  · rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (floor hL he) hL.le
  · rw [hFrame,hFree]
    exact graphMem.mpr ((S.fock c.hbar).energy.operator.graph.smul_mem ζ (graphMem.mp hg))
  · rw [hFrame,smul_comm _ ζ,← smul_sub,norm_smul,hζ,one_mul]
    have hSmall : 1 + C * normAmp (weightAmp (labelWeight 2) d) ≤ L^(1/64:ℝ) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound 2 hL z rfl).2 hC)).trans hC₀
    exact hgN.trans ((mul_le_mul hSmall (hyN.trans huN) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hL]; norm_num))
  · simp only [launch,LinearIsometryEquiv.norm_map,vacuum_norm x,le_refl]

end QG.Scalar.Fields
