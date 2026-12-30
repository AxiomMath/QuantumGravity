import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadRestore
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadGraph
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! The cubic costs on full (uncut) columns of the broad ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

private theorem broad_absorb {C l R D : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hC : C ≤ l^(1/100:ℝ)) :
    C * l^(-97/100:ℝ) * R^(3/2:ℝ) * D ≤ l^(-96/100:ℝ) * R^(3/2:ℝ) * D := by
  have hl' := zero_lt_one.trans_le hl
  have hR' := zero_lt_one.trans_le hR
  gcongr
  exact (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hl'.le _)).trans_eq (by
    rw [← Real.rpow_add hl']; norm_num)

/-- The uncontracted cubic of the translated shell acts on the full
undisplaced input. -/
theorem BroadInputs.incident {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ {E : ℝ}, 0 ≤ E → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ (L n)^(102/100:ℝ)) →
      ‖broadNewtonSum Y E j masked I ((base c).F.scaling (L n) (v n))‖ ≤
        (L n)^(-96/100:ℝ) * (R n)^(3/2:ℝ) * D n := by
  obtain ⟨C,_,price⟩ := broad_cubic_graph (base c).F.energy
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (2*C)
  filter_upwards [hL.eventually_ge_atTop 1, h.1, h.2 3, hL.eventually hGrow,
    hL.eventually (broad_newton_incident Y)] with n hl hv hg hC cut
  intro E hE j masked I hI
  let l := L n
  let T := broadNewtonSum Y E j masked I
  let V := (base c).F.scaling l
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hD : 0 ≤ D n := (norm_nonneg _).trans hv.2.2
  have hCap (A : ℝ) (hA : 1 ≤ A) (u : (base c).H.E)
      (hu : (base c).F.energy.P (Iic A) u = u) :
      ‖(T.comp (unitaryOp V)) u‖ ≤ l^(-97/100:ℝ)*A^(3/2:ℝ)*‖u‖ := by
    have hc := rareReturn_reached_comoving_cap (x := base c) completedSectors rfl hl' A (V u)
    rw [V.symm_apply_apply,hu] at hc
    have hp := cut hE hA j masked I hI (v := V u) hc.symm
    rwa [V.norm_map] at hp
  norm_num only [Nat.cast_ofNat] at hg
  have hv' := hv.2.2.trans (show D n ≤ 2*D n by linarith)
  refine (price _ (Real.rpow_nonneg hl'.le _) hCap hv.1 hv' hg).trans ?_
  convert broad_absorb hl hv.1 hD hC using 1
  ring

private theorem broad_cut_remainder {l R C D : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    C * (l^(-97/100:ℝ)*l^(3/2:ℝ)) * (l^8)^(3/2:ℝ) * (l^(-20:ℝ)*D) ≤
      C * l^(-97/100:ℝ) * R^(3/2:ℝ) * D := by
  have hl' := zero_lt_one.trans_le hl
  have hPow : l^(3/2:ℝ)*(l^8)^(3/2:ℝ)*l^(-20:ℝ) ≤ R^(3/2:ℝ) := by
    rw [← Real.rpow_natCast_mul hl'.le, ← Real.rpow_add hl', ← Real.rpow_add hl']
    exact (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)).trans
      (Real.one_le_rpow hR (by norm_num))
  calc
    _ = C * l^(-97/100:ℝ) * (l^(3/2:ℝ)*(l^8)^(3/2:ℝ)*l^(-20:ℝ)) * D := by ring
    _ ≤ _ := by gcongr

/-- On the displaced column the entire missed range has the same
three-halves cost. Only the high-frequency part of the energy enters
the estimate of the truncated column. -/
theorem BroadInputs.missed {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {g : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L g)
    (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ {E : ℝ}, 0 ≤ E → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ (L n)^(98/100:ℝ)) →
      ‖broadNewtonSum Y E j masked I (pulseLabFrame (base c) completedSectors
        (L n) (g n) (v n))‖ ≤ (L n)^(-96/100:ℝ) * (R n)^(3/2:ℝ) * D n := by
  obtain ⟨C,hC,price⟩ := broad_cubic_graph (base c).F.energy
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (C+1)
  filter_upwards [hL.eventually_ge_atTop 1, h.1, h.restore completedSectors rfl hL ha,
    hL.eventually hGrow, hL.eventually (broad_newton_missed Y),
    hL.eventually (broad_newton_incident Y)] with n hl hv hu hLarge miss incident
  intro E hE j masked I hI
  let l := L n
  let T := broadNewtonSum Y E j masked I
  let w := pulseLabFrame (base c) completedSectors l (g n) (v n)
  obtain ⟨u,hd,hg,hn,_,_,hh⟩ := hu
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hD : 0 ≤ D n := (norm_nonneg _).trans hn
  have hI' (i : ℕ) (hi : i ∈ I) : r (Z.window.d+i) ≤ l^(102/100:ℝ) :=
    (hI i hi).trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hCap (A : ℝ) (hA : 1 ≤ A) (z : (base c).H.E)
      (hz : (base c).F.energy.P (Iic A) z = z) :
      ‖T z‖ ≤ l^(-97/100:ℝ)*l^(3/2:ℝ)*A^(3/2:ℝ)*‖z‖ := by
    have hA' := zero_lt_one.trans_le hA
    have hZ : boundedEnergy (base c) ((A*l)/l) z := by rwa [mul_div_cancel_right₀ _ hl'.ne']
    have hp := incident hE (one_le_mul_of_one_le_of_one_le hA hl) j masked I hI' hZ
    rw [Real.mul_rpow hA'.le hl'.le, mul_comm (A^(3/2:ℝ)), ← mul_assoc] at hp
    exact hp
  have hErr := (price _ (by positivity) hCap (one_le_pow₀ hl) hd hg).trans
    (broad_cut_remainder hl hv.1 hC hD)
  have hR := zero_lt_one.trans_le hv.1
  calc
    ‖T w‖ ≤ ‖T (w-u)‖ + ‖T u‖ := by
      erw [map_sub T]
      exact norm_le_norm_sub_add _ _
    _ ≤ C*l^(-97/100:ℝ)*(R n)^(3/2:ℝ)*D n + l^(-97/100:ℝ)*(R n)^(3/2:ℝ)*D n :=
      add_le_add hErr ((miss hE hv.1 j masked I hI hh).trans
        (mul_le_mul_of_nonneg_left hn (by positivity)))
    _ = (C+1)*l^(-97/100:ℝ)*(R n)^(3/2:ℝ)*D n := by ring
    _ ≤ _ := broad_absorb hl hv.1 hD hLarge

end QG.Scalar.Dynamics.Radiation
