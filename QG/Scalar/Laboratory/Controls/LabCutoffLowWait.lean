import QG.Scalar.Laboratory.Controls.LabMomentumLaw
import QG.Canonical.Controller
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Sharp total free-energy support under the original spatial motion and addressed wait. -/

noncomputable section
open Set MeasureTheory NormedSpace
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory.LabTriangle.PositionPacket

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Recognition QG.Spectral
open ContinuousLinearMap
open private sectors boost_eq from QG.Scalar.Laboratory.Dials.LabTriangleMoved

local instance (H : Hilbert) : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

variable {c : Constants} (x : Realized c)

/-- The actual shift is the bounded character of the same joint resolution as the cutoff. -/
theorem energyProjection_commute_shiftOrigin {E : Set ℝ} (hE : MeasurableSet E)
    (S : ℝ) (p : Space3) :
    Commute (x.F.energy.P E) (shiftOrigin x S p) := by
  let U : Set Four := Prod.fst ⁻¹' E
  let a : Four := (0, (S * c.length) • p)
  have hU : MeasurableSet U := measurable_fst hE
  change (x.F.energy.P E) * shiftOrigin x S p = shiftOrigin x S p * (x.F.energy.P E)
  rw [x.F.totalEnergy E hE, ← boundedInd x.F.charge hU]
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.bounded (ind U) (x.F.charge.bounded (character c.hbar a) v) =
    x.F.charge.bounded (character c.hbar a) (x.F.charge.bounded (ind U) v)
  rw [boundedMul x.F.charge (indBB hU) (charBB c.hbar a),
    boundedMul x.F.charge (charBB c.hbar a) (indBB hU), mul_comm]

private theorem energyProjection_eq_sectors {E : Set ℝ} (hE : MeasurableSet E) :
    x.F.energy.P E = ((sectors x.F).fock c.hbar).energy.P E := by
  let F := (sectors x.F).fock c.hbar
  let U : Set Four := Prod.fst ⁻¹' E
  have hU : MeasurableSet U := measurable_fst hE
  change x.F.energy.P E = F.energy.P E
  rw [x.F.totalEnergy E hE, F.totalEnergy E hE]
  apply ContinuousLinearMap.ext
  intro v
  apply (sectors x.F).ext
  intro n
  filter_upwards [x.F.particles U hU n v, F.particles U hU n v] with k hk hk'
  exact hk.trans hk'.symm

private theorem restBoost_commute_free (R : Lorentz) (hR : R.L (1, 0) = (1, 0))
    (t : ℝ) (v : x.H.E) :
    let S := sectors x.F
    S.boost R ((S.fock c.hbar).free t v) = (S.fock c.hbar).free t (S.boost R v) := by
  let S := sectors x.F
  let T := Boson.freeOrbit (S.fock c.hbar) c.quantum
  have ha : ((-t, 0) : Four) = (-t) • ((1, 0) : Four) := by simp
  have hA : R.L (-t, 0) = (-t, 0) := by
    rw [ha, map_smul, hR]
  change S.boost R ((S.fock c.hbar).free t v) = (S.fock c.hbar).free t (S.boost R v)
  rw [← T.time t v, ← T.time t (S.boost R v)]
  exact (S.boost_translates c.quantum R (-t, 0) v).trans (by rw [hA])

private theorem restBoost_energyLaw_sectors (R : Lorentz) (hR : R.L (1, 0) = (1, 0))
    (v : x.H.E) :
    let S := sectors x.F
    (S.fock c.hbar).energy.law (S.boost R v) = (S.fock c.hbar).energy.law v := by
  let S := sectors x.F
  let A := (S.fock c.hbar).energy
  let _ := A.finite (S.boost R v)
  let _ := A.finite v
  change A.law (S.boost R v) = A.law v
  apply forwardDetermines c.quantum
  intro t
  rw [← boundedDiag A (forwardBB c.hbar t) (S.boost R v), ← boundedDiag A (forwardBB c.hbar t) v]
  change ⟪S.boost R v, (S.fock c.hbar).free t (S.boost R v)⟫_ℂ =
    ⟪v, (S.fock c.hbar).free t v⟫_ℂ
  rw [← restBoost_commute_free x R hR t v, LinearIsometryEquiv.inner_map_map]

/-- A rest-fixing physical Fock rotation commutes with every free-energy projection. -/
theorem energyProjection_commute_restBoost {E : Set ℝ} (hE : MeasurableSet E)
    (R : Lorentz) (hR : R.L (1, 0) = (1, 0)) :
    Commute (x.F.energy.P E) (unitaryOp (x.F.boost R)) := by
  let S := sectors x.F
  let A := (S.fock c.hbar).energy
  rw [energyProjection_eq_sectors x hE, boost_eq]
  apply ContinuousLinearMap.ext
  intro v
  change A.P E (S.boost R v) = S.boost R (A.P E v)
  rw [← boundedInd A hE]
  exact transferBounded (restBoost_energyLaw_sectors x R hR) (indBB hE) v

/-- Both factors of the original pose commute with the same sharp cutoff. -/
theorem energyCutoff_commute_moved (D : ℝ) (B : Triangle) (S : ℝ) (X : Forty) :
    Commute (x.F.energy.P (Iic D)) (moved x B S X) :=
  (energyProjection_commute_shiftOrigin x measurableSet_Iic S (X 0)).mul_right
    (energyProjection_commute_restBoost x measurableSet_Iic (B.pose X) (B.stationary X))

/-- For a self-adjoint dial, range containment implies commutation with the projection. -/
theorem energyCutoff_commute_dial_of_range (D : ℝ) {d : Op x.H} (hd : IsSelfAdjoint d)
    (hr : Set.range d ⊆ Set.range (x.F.energy.P (Iic D))) :
    Commute (x.F.energy.P (Iic D)) d := by
  let P := x.F.energy.P (Iic D)
  have hP : P * P = P := by
    have h := x.F.energy.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact h.symm
  have hleft : P * d = d := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u, hu⟩ := hr (Set.mem_range_self v)
    change P (d v) = d v
    rw [← hu, ← mul_apply_eq_comp, hP]
  have hright := congrArg star hleft
  rw [star_mul, hd.star_eq, (x.F.energy.symm (Iic D) measurableSet_Iic).star_eq] at hright
  exact hleft.trans hright.symm

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- The actual addressed wait commutes with the cutoff at every signed elapsed time. -/
theorem energyCutoff_commute_lowWait (U : Canonical.Timing.StockBand A j ε) (D : ℝ)
    (hd : Commute (x.F.energy.P (Iic D)) U.d) (X : Forty) (a : ℝ) :
    Commute (x.F.energy.P (Iic D)) (Canonical.Timing.lowWait U X a) := by
  let P := x.F.energy.P (Iic D)
  let V := moved x U.B (physicalS j) X
  have hV : Commute P V := energyCutoff_commute_moved x D U.B (physicalS j) X
  have hP : IsSelfAdjoint P := x.F.energy.symm (Iic D) measurableSet_Iic
  have hVadj := commute_star_star.mpr hV
  rw [hP.star_eq, star_eq_adjoint] at hVadj
  unfold Canonical.Timing.lowWait
  exact ((((hV.mul_right hd).mul_right hVadj).smul_right
    (-Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ))).exp_right)

theorem lowWait_energyCutoff_fixed (U : Canonical.Timing.StockBand A j ε) {D : ℝ}
    (hd : Commute (x.F.energy.P (Iic D)) U.d) (X : Forty) (a : ℝ) {v : x.H.E}
    (hv : x.F.energy.P (Iic D) v = v) :
    x.F.energy.P (Iic D) (Canonical.Timing.lowWait U X a v) = Canonical.Timing.lowWait U X a v := by
  let W := Canonical.Timing.lowWait U X a
  have h := DFunLike.congr_fun (energyCutoff_commute_lowWait x U D hd X a).eq v
  change x.F.energy.P (Iic D) (W v) = W (x.F.energy.P (Iic D) v) at h
  rwa [hv] at h

theorem lowWait_energyCutoff_fixed_of_range (U : Canonical.Timing.StockBand A j ε) {D : ℝ}
    (hd : Set.range U.d ⊆ Set.range (x.F.energy.P (Iic D))) (X : Forty) (a : ℝ) {v : x.H.E}
    (hv : x.F.energy.P (Iic D) v = v) :
    x.F.energy.P (Iic D) (Canonical.Timing.lowWait U X a v) = Canonical.Timing.lowWait U X a v :=
  lowWait_energyCutoff_fixed x U (energyCutoff_commute_dial_of_range x D U.symmetry.1 hd) X a hv

private theorem lowWait_norm (U : Canonical.Timing.StockBand A j ε) (X : Forty)
    (a : ℝ) (v : x.H.E) : ‖Canonical.Timing.lowWait U X a v‖ = ‖v‖ := by
  let V := moved x U.B (physicalS j) X
  let L := V * U.d * V.adjoint
  let b : ℂ := -Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ)
  have hL : IsSelfAdjoint L := by
    simpa only [star_eq_adjoint] using U.symmetry.1.conjugate V
  have hb : star b = -b := by simp [b, Complex.conj_I]
  have hK : b • L ∈ skewAdjoint (Op x.H) := hL.smul_mem_skewAdjoint hb
  change ‖(exp (b • L)) v‖ = ‖v‖
  exact ((exp (b • L)).norm_map_iff_adjoint_comp_self.mpr
    (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hK)).1) v

/-- At inverse-scale sharp support the original wait retains the inverse-scale radial bound. -/
theorem lowWait_momentum_of_inverseScale_energyCutoff (U : Canonical.Timing.StockBand A j ε)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : Commute (x.F.energy.P (Iic (D / physicalS j))) U.d)
    (X : Forty) (a : ℝ) {v : x.H.E} (hv : x.F.energy.P (Iic (D / physicalS j)) v = v) :
    let u := Canonical.Timing.lowWait U X a v
    ∃ p, Graph (centeredMomentum x 0) u p ∧ ‖p‖ ≤ (D / physicalS j) * ‖v‖ ∧
      ∃ q, Graph (rescaledMomentum x (physicalS j) 0) u q ∧
        ‖q‖ ≤ D * (c.length / c.hbar) * ‖v‖ := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hFixed := lowWait_energyCutoff_fixed x U hd X a hv
  simpa only [lowWait_norm x U X a v] using
    rescaledMomentum_of_inverseScale_freeEnergyProjection x hS hD hFixed

end QG.Scalar.Laboratory.LabTriangle.PositionPacket
