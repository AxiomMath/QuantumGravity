import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy
import QG.Canonical.BlackHoles.AffineLaunch
import QG.Boson.AmpSpace
import QG.Boson.Coherent
import QG.Boson.LegActions
import QG.Witness.MatrixEntries
import QG.Cutoffs.Trial

/-! Exact energy calibration of the blank load on the assigned realization. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition Canonical.BH.Calibration

variable {c : Constants} {x : Realized c}

private theorem blank_load (w : Field x) {f : Factors x} (h : Assigned x f)
    (R : ℝ) (y : Amp) : loadOrder w R y 0 0 x.F.o = fresh w R y := by
  have hd : dilate (length c R) 0 = 0 := by ext k i; simp [dilate]
  have hD : x.F.D 0 x.F.o = x.F.o := by
    simpa [Fock.o, pairAmp] using x.F.ordinary 0 0 zero_amplitude zero_amplitude
  have hW (v : x.H.E) : w.W 0 v = v := by
    have hs := (w.physical 0 zero_amplitude).1 0 v
    simp only [zero_smul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hs
    simpa only [show (fun _ : ℝ => (1 : ℂ)) = 1 from rfl, boundedOne] using hs
  have hJ : x.J x.F.o = x.o :=
    (x.J.symm_apply_eq.mp (Canonical.BH.assignedCutGround h)).symm
  simp only [loadOrder, smul_zero, hd, LinearIsometryEquiv.trans_apply, hD, hW, hJ, fresh]

/-- With zero covariance weights choose the ordinary vacuum and zero
recentering. Its full loaded energy law equals the fresh vector law. -/
theorem blank_loaded_energy_law (w : Field x) {f : Factors x} (h : Assigned x f)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : Geometry P δ} {A : Canonical.BH.Continuation g J}
    {a : ℝ} {p : Prior} {n : ℕ} (T : Control p w A a n) (R : ℝ)
    (hblank : ∀ i, T.diff.weight i = 0)
    (hbase : ∀ i, (T.ρ R).vec i =
      loadOrder w R (A.y a) 0 (multiplier T.diff T.mass • T.velocity)
        (if i = 0 then x.F.o else 0)) :
    moments (T.ρ R) x.D.energy = x.D.energy.law (fresh w R (A.y a)) := by
  ext S hS
  rw [moments, Measure.sum_apply _ hS, tsum_eq_single 0]
  · rw [hbase, blank T.diff T.mass hblank, zero_smul, ite_eq_left rfl, blank_load w h]
  · intro i hi
    rw [hbase, ite_eq_right hi, map_zero]
    exact (lawZero x.D.energy hS 0).2 (map_zero _)

theorem blank_loaded_energyError (w : Field x) {f : Factors x} (h : Assigned x f)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : Geometry P δ} {A : Canonical.BH.Continuation g J}
    {a : ℝ} {p : Prior} {n : ℕ} (T : Control p w A a n) (R : ℝ)
    (hblank : ∀ i, T.diff.weight i = 0)
    (hbase : ∀ i, (T.ρ R).vec i =
      loadOrder w R (A.y a) 0 (multiplier T.diff T.mass • T.velocity)
        (if i = 0 then x.F.o else 0)) :
    energyError T R = 0 := by
  rw [energyError, blank_loaded_energy_law w h T R hblank hbase, rawMean, sub_self, mul_zero]


/-- The exact vacuum characteristic on the original Fock carrier. -/
private theorem blank_characteristic (F : Fock H ħ) {b : Amp} (hb : Amplitude b) :
    ⟪F.o, F.D b F.o⟫_ℂ = Complex.exp (-(normAmp b ^ 2 / 2 : ℝ) : ℂ) := by
  have hinner : ⟪F.o, F.expVec b⟫_ℂ = 1 := by
    rw [Fock.o, ← Complex.exp_zero]
    apply (F.inner _ _).unique
    have hz : pairAmp 0 b = 0 := by simp [pairAmp]
    rw [← hz]
    exact (exponential_sum (0 : Amp) b).congr_fun fun n =>
      sectorInner_congr (F.exponential _ zero_amplitude n) (F.exponential _ hb n)
  change ⟪F.expVec 0, F.D b (F.expVec 0)⟫_ℂ = _
  rw [F.ordinary b 0 hb zero_amplitude, add_zero, inner_smul_right, ← Fock.o, hinner,
    mul_one, show pairAmp b 0 = 0 by simp [pairAmp], sub_zero, pair_norm_sq hb]
  push_cast
  ring_nf

/-- The blank control can be chosen as the actual fresh pure state, with
zero recentring. It realizes the prescribed characteristic and has the exact
fresh energy law at every positive scale. -/
theorem exists_blank_preparation (w : Field x) {f : Factors x} (h : Assigned x f)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : Geometry P δ} {A : Canonical.BH.Continuation g J}
    {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a))
    (v : Amp) (hblank : ∀ i, D.weight i = 0) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ R > 0, prepared T D M v R ∧
        moments (T.ρ R) x.D.energy = x.D.energy.law (fresh w R (A.y a)) := by
  let u (R : ℝ) := fresh w R (A.y a)
  have hu (R : ℝ) : ‖u R‖ = 1 := by
    change ‖w.W (R • dilate (length c R) (toAmp units (A.y a))) x.o‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm x.D
  let T : Control p w A a n := ⟨fun R => Density.pure (u R) (hu R), D, M, v⟩
  refine ⟨T, rfl, rfl, rfl, fun R hR => ⟨?_, ?_⟩⟩
  · have hs : recentered D x R 0 := by
      have hz : toEnergy units (0 : Amp) = 0 := by ext k i; simp [toEnergy, weightedAmp]
      refine ⟨zero_amplitude, ?_, fun b _ => ?_⟩
      · rw [hz]
        intro m
        have hx : xWeight m (0 : Amp) = 0 := by ext k i; simp [xWeight, weightedAmp]
        exact show Amplitude (xWeight m 0) from hx.symm ▸ zero_amplitude
      · simp [signal, pairAmp, Difference.contract, hblank]
    refine ⟨0, hs, fun b hb => ?_⟩
    let U := loadOrder w R (A.y a) 0 (multiplier D M • v)
    have hU : U x.F.o = u R := by
      dsimp only [U]
      rw [blank D M hblank, zero_smul, blank_load w h]
    have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
    let B := dilate (length c R) b
    change (Density.pure (u R) (hu R)).read (pullOp U.symm (unitaryOp (x.F.D B))) = _
    rw [QG.Witness.pureRead]
    change ⟪u R, U (x.F.D B (U.symm (u R)))⟫_ℂ = _
    rw [← hU, U.symm_apply_apply, U.inner_map_map, blank_characteristic x.F (dilate_valid hL hb)]
    have hG := D.square b hb
    simp only [hblank, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hG
    rw [hG, normAmp, dilate_pair hL]
    rfl
  · apply blank_loaded_energy_law w h T R hblank
    intro i
    change (Density.pure (u R) (hu R)).vec i =
      loadOrder w R (A.y a) 0 (multiplier D M • v) (if i = 0 then x.F.o else 0)
    rw [blank D M hblank, zero_smul]
    by_cases hi : i = 0
    · simp [Density.pure, hi, blank_load w h, u]
    · simp [Density.pure, hi]

end QG.Scalar.Geometry.PriorGaussian
