import QG.Scalar.Measurements.Stations.Writing.StationMoveAmplify
import QG.Scalar.Measurements.Stations.Writing.StationWeylGrazing
import QG.Scalar.Measurements.Stations.Writing.StationRimCost

/-! Homogeneous changes on reached columns, with arbitrary idle and work matrices. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open Canonical.StationFlags
open private physicalExpVec_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

/-- Test the change A to A' after any reached word B with a finite
Weyl cost. Subnormalized equipment columns are allowed. -/
def StationColumnChange (x : Realized c) (J : Split x.H K Y) (A A' : Op Y) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ {B : Op Y} {C : ℝ}, StationWeylCost (originalSectors x) J B C →
    ∀ z : K.E, let v := B (J.pair x.o z)
      ‖A' v - A v‖ ≤ δ * (‖B‖ + C) * ‖z‖

variable {J₀ : Split x.H K Y} {A A' B : Op Y} {δ ε D : ℝ}

theorem StationColumnChange.mono (h : StationColumnChange x J₀ A A' δ) (hδε : δ ≤ ε) :
    StationColumnChange x J₀ A A' ε := by
  refine ⟨h.1.trans hδε,?_⟩
  intro B C hB z
  exact (h.2 hB z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδε (add_nonneg (norm_nonneg _) hB.1)) (norm_nonneg _))

theorem StationColumnChange.initial (h : StationColumnChange x J₀ A A' δ) (z : K.E) :
    ‖A' (J₀.pair x.o z) - A (J₀.pair x.o z)‖ ≤ δ*‖z‖ := by
  have he := h.2 (StationWeylCost.one _ _) z
  have hn : ‖(1 : Op Y)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (one_mul ‖v‖).symm.le
  rw [add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.1 hn) (norm_nonneg _))

/-- Charge the number form before and after A. Only B and A B on the
original path enter this estimate. -/
theorem StationLiftBound.change {U : Unitary x.H x.H} (h : StationLiftBound x U δ)
    (hδ : 0 ≤ δ) (ha : StationWeylCost (originalSectors x) J₀ A D) :
    let V := QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _)
    StationColumnChange x J₀ A (pullOp V.symm A) (δ * (2*‖A‖+D)) := by
  intro V
  have hD := ha.1
  refine ⟨by positivity,?_⟩
  intro B C hb z v
  have hC := hb.1
  have hv : StationSplitNumberBound x J₀ v ((‖B‖+C)*‖z‖) := by
    dsimp only [v]
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact hb.number x z
  have hw : StationSplitNumberBound x J₀ (A v)
      ((‖A*B‖+(D*‖B‖+‖A‖*C))*‖z‖) := by
    dsimp only [v]
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact (ha.mul hb).number x z
  change ‖V (A (V.symm v)) - A v‖ ≤ _
  calc
    _ ≤ ‖V (A (V.symm v)) - V (A v)‖ + ‖V (A v) - A v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖A‖*(δ*((‖B‖+C)*‖z‖)) + δ*((‖A*B‖+(D*‖B‖+‖A‖*C))*‖z‖) := by
      rw [← map_sub,V.norm_map,← map_sub]
      exact add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h _ v hv).2
        (norm_nonneg _))) (h _ _ hw).1
    _ ≤ ‖A‖*(δ*((‖B‖+C)*‖z‖)) + δ*((‖A‖*‖B‖+(D*(‖B‖+C)+‖A‖*C))*‖z‖) := by
      gcongr
      · exact norm_mul_le _ _
      · exact le_add_of_nonneg_right hC
    _ = _ := by ring

/-- The same conjugation, identification and bound work on any larger
split. This permits the earlier record and the message reference. -/
theorem StationLiftBound.idle {U : Unitary x.H x.H} (h : StationLiftBound x U δ)
    (hδ : 0 ≤ δ) (ha : StationWeylCost (originalSectors x) J₀ A D)
    {V Z W : Hilbert} (P : Split Y V Z) (Q : Split x.H W Z)
    (hQ : ∀ B : Op x.H, Q.left.pull B = P.left.pull (J₀.left.pull B)) :
    let R := QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _)
    StationColumnChange x Q (P.left.pull A) (P.left.pull (pullOp R.symm A))
      (δ*(2*‖A‖+D)) := by
  dsimp only
  rw [stationMoveAmplify J₀ P Q hQ]
  exact (h.change hδ (ha.idle P Q hQ)).mono (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (pullNorm P.left.toOperation _) (by norm_num))
      le_rfl) hδ)

/-- The clipped command needs only its two ordinary axes. -/
theorem stationRimChange (D : Canonical.PilotSettings.Design) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Constants} {x : Realized c} {K Y : Hilbert}
      (w : Field x) (J : Split x.H K Y) {d : ℝ}, 1 ≤ d →
      ∀ {f g : Amp}, Amplitude f → Amplitude g →
      let A := stationRimOp D w J d f
      StationWeylCost (originalSectors x) J A (2*C*normAmp f) ∧
      StationColumnChange x J A (stationRimOp D w J d g) (C*(1+normAmp f)*normAmp (g-f)) := by
  obtain ⟨C,hC,h⟩ := stationRimCost D
  refine ⟨C,hC,?_⟩
  intro c x K Y w J d hd f g hf hg A
  have hn : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hm : 0 ≤ normAmp (g-f) := Real.sqrt_nonneg _
  refine ⟨(h w J hd hf).1,by positivity,?_⟩
  intro B L hB z v
  have hL := hB.1
  have ho : x.o = (originalSectors x).vac :=
    (show x.o = x.F.o from x.Q.vacuum).trans (physicalExpVec_eq x.F zero_amplitude)
  dsimp only [v]
  rw [ho]
  refine ((h w J hd hg).2 hf hB z).trans ?_
  calc
    _ ≤ C * ((L+‖B‖+(‖B‖+L)*normAmp f)*normAmp (g-f)*‖z‖) := by
      gcongr
      exact le_add_of_nonneg_right hL
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
