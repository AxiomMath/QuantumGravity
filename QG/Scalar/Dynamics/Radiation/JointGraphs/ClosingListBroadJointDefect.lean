import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointDefect
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedRow
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

/-! Transfer arbitrary-order control of a finite raw row to the raw generator. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W₀}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

private theorem broad_defect_choose {A : Type*} (fallback : A) {p : ℕ → A → Prop}
    (h : ∀ᶠ n in atTop, ∃ z : A, p n z) : ∃ f : ℕ → A, ∀ᶠ n in atTop, p n (f n) := by
  classical
  refine ⟨fun n => if hn : ∃ z : A, p n z then hn.choose else fallback, ?_⟩
  exact h.mono fun n hn => by simpa only [dite_eq_left hn] using hn.choose_spec

/-- A joint approximation for each sufficiently wide finite row gives
the same arbitrary-order approximation property for the generator. -/
theorem broad_joint_defect_of_either (Y : NewtonRows Z visible Ec δ a)
    {masked : Bool} {raw : ℕ → ℕ} {j : ℕ → ℕ}
    {b : Bool} {L : ℕ → ℝ} {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (G : ∀ n, BroadRawGroup Y masked b (raw n))
    (h : ∀ v : ℕ → CoreJ, Einstein.JointColumn Jc L (fun n => (v n).1) →
      ∀ P : ℕ → EndE, (∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadContactSum C Z.window δ a (j n) b hl hf (P n)) →
        ∀ {k : ℕ}, 10 ≤ k → ∀ I : ℕ → Finset ℕ,
          (∀ᶠ n in atTop, ∀ i, i ∈ I n ↔ newtonRawKeep Z.window.d b (raw n) i ∧
            r (Z.window.d+i) ≤ (L n^k)^32) →
          let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
            pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
          BroadApproxColumn Jc L (fun n => (L n : ℂ) •
            ((U n).symm (broadNewtonSum Y (2*L n^(201/200 : ℝ)) (raw n) masked (I n) (U n (v n).1)) -
              (P n (newtonJointToFree completedSectors c (v n))).1))) :
    BroadJointDefect C Z.window δ a j b L y (fun n => (G n).generator) := by
  intro v hv P hP
  let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
  have hGraph : ∀ᶠ n in atTop, ∃ z : completedHilbert.E,
      Graph (G n).generator.operator (U n (v n).1) z := by
    filter_upwards [broad_joint_frame_count c hL hv hy] with n hn
    obtain ⟨z, hz, _⟩ := hn
    obtain ⟨x, hx, _⟩ := (G n).number_cut hz
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := broad_defect_choose 0 hGraph
  let X (n : ℕ) : completedHilbert.E := (U n).symm (x n)
  let q (n : ℕ) : completedHilbert.E := (P n (newtonJointToFree completedSectors c (v n))).1
  refine ⟨X, ?_, ?_⟩
  · filter_upwards [hx] with n hn
    change Graph (G n).generator.operator (U n (v n).1) (U n ((U n).symm (x n)))
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hn
  · intro p hp
    obtain ⟨k, hk⟩ := exists_nat_ge (p+10)
    have hk₁ : 10 ≤ k := by exact_mod_cast (show (10 : ℝ) ≤ k by linarith only [hp, hk])
    have hRows := (broad_either_row Y masked hL hy hv hk₁).mono fun n hn => hn (raw n) b
    obtain ⟨I, hI⟩ := broad_defect_choose (∅ : Finset ℕ) hRows
    let F (n : ℕ) : completedHilbert.E :=
      broadNewtonSum Y (2*L n^(201/200 : ℝ)) (raw n) masked (I n) (U n (v n).1)
    let A (n : ℕ) : completedHilbert.E := (U n).symm (F n)
    have hFinite : BroadApproxColumn Jc L (fun n => (L n : ℂ) • (A n - q n)) :=
      h v hv P hP hk₁ I (hI.mono fun _ hn => hn.1)
    obtain ⟨w, hw, hErr⟩ := hFinite (p+1) (by positivity)
    refine ⟨w, hw, ?_⟩
    filter_upwards [hx, hI, hErr, hL.eventually_ge_atTop 2] with n hxn hIn hErrn hLn
    have hLn₀ := (by norm_num : (0 : ℝ) < 2).trans_le hLn
    have hApprox : ‖x n - F n‖ ≤ (L n^k)⁻¹ := hIn.2 (G n) (x n) hxn
    have hRate : L n * (L n^k)⁻¹ ≤ L n^(-(p+1)) := calc
      _ = L n^(1 - (k : ℝ)) := by
        rw [← Real.rpow_natCast (L n) k, ← Real.rpow_neg hLn₀.le, sub_eq_add_neg,
          Real.rpow_add hLn₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans hLn)
        (by linarith only [hk])
    have hDiff : (X n - q n) - (A n - q n) = (U n).symm (x n - F n) := by
      rw [map_sub]
      change (X n - q n) - (A n - q n) = X n - A n
      abel
    have hNear : ‖(L n : ℂ) • (X n - q n) - (L n : ℂ) • (A n - q n)‖ ≤ L n^(-(p+1)) := by
      rw [← smul_sub, hDiff, norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
        Real.norm_of_nonneg hLn₀.le]
      exact (mul_le_mul_of_nonneg_left hApprox hLn₀.le).trans hRate
    change ‖(L n : ℂ) • (X n - q n) - w n‖ ≤ L n^(-p)
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((L n : ℂ) • (A n - q n)) _).trans
      ((add_le_add hNear hErrn).trans (broadVacuum_error_sum hLn))

/-- The transfer for the masked row at the comparison ray. -/
theorem broad_joint_defect_of_finite (Y : NewtonRows Z visible Ec δ a) {j : ℕ → ℕ}
    {b : Bool} {L : ℕ → ℝ} {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (G : ∀ n, BroadRawGroup Y true b (j n))
    (h : ∀ v : ℕ → CoreJ, Einstein.JointColumn Jc L (fun n => (v n).1) →
      ∀ P : ℕ → EndE, (∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadContactSum C Z.window δ a (j n) b hl hf (P n)) →
        ∀ {k : ℕ}, 10 ≤ k → ∀ I : ℕ → Finset ℕ,
          (∀ᶠ n in atTop, ∀ i, i ∈ I n ↔ newtonRawKeep Z.window.d b (j n) i ∧
            r (Z.window.d+i) ≤ (L n^k)^32) →
          let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
            pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
          BroadApproxColumn Jc L (fun n => (L n : ℂ) •
            ((U n).symm (broadNewtonSum Y (2*L n^(201/200 : ℝ)) (j n) true (I n) (U n (v n).1)) -
              (P n (newtonJointToFree completedSectors c (v n))).1))) :
    BroadJointDefect C Z.window δ a j b L y (fun n => (G n).generator) :=
  broad_joint_defect_of_either Y (masked := true) (raw := j) hL hy G h

end QG.Scalar.Dynamics.Radiation
