import QG.Scalar.Fields.Flight.Instruments.FlightMoveUnitary
import QG.Scalar.Fields.Flight.Instruments.FlightFixedMatrix
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit

/-! A single strong approximation for the moving ordinary algebra. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Witness Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open Scattering (tendsto_apply_of_uniform_bound)
open private stationPull_apply stationPull_symm stationPull_commute
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {Y : Hilbert}

private theorem flight_pull_limit (Z : ℕ → Unitary Y Y)
    (hz : ∀ v, Tendsto (fun n => Z n v) atTop (𝓝 v))
    (U V : ℕ → Op Y) (hu : ∀ n, ‖U n‖ ≤ 1) (hv : ∀ n, ‖V n‖ ≤ 1)
    (h : ∀ v, Tendsto (fun n => U n v - V n v) atTop (𝓝 0)) (v : Y.E) :
    Tendsto (fun n => pullOp (Z n) (U n) v - pullOp (Z n) (V n) v) atTop (𝓝 0) := by
  have hb (n : ℕ) : ‖U n - V n‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hu n) (hv n)).trans (by norm_num))
  have hZ := tendsto_apply_of_uniform_bound hb (hz v) (h v)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact (tendsto_zero_iff_norm_tendsto_zero.mp hZ).congr fun n => by
    rw [stationPull_apply,stationPull_apply,← map_sub,LinearIsometryEquiv.norm_map]
    rfl

/-- On convergent axes, approximate the moving comparison by contractions
in the exact local commutant. No compactness of the true outputs is used. -/
theorem flight_move_matrix {c : Constants} {x : Realized c}
    {K : Hilbert} (J : Split x.H K Y) {ι : Type} [Fintype ι]
    (f : AxisIndex ι → Amp) (g : ℕ → AxisIndex ι → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : ∀ n, Shift (fun i => g n (i,false)) (fun i => g n (i,true)))
    (hd : ∀ j, Tendsto (fun n => normAmp (g n j - f j)) atTop (𝓝 0))
    (U : ℕ → Op Y) (hu : ∀ n, ‖U n‖ ≤ 1)
    (he : ∀ n X, Commute (U n) (J.right.pull X))
    (hw : ∀ j (t : ℝ) v,
      let W := fun n => J.left.pull (unitaryOp (x.F.D (t • g n j)))
      Tendsto (fun n => U n (W n v) - W n (U n v)) atTop (𝓝 0)) :
    ∃ V : ℕ → Op Y, (∀ n, ‖V n‖ ≤ 1) ∧
      (∀ᶠ n in atTop, ∀ A, StationMatrixOn J (g n) A → Commute (V n) A) ∧
      ∀ v, Tendsto (fun n => U n v - V n v) atTop (𝓝 0) := by
  obtain ⟨Z,hZ,hE,hW⟩ := flight_move_unitary J f g hf hg hd
  let P := fun n => pullOp (Z n) (U n)
  have hP (n : ℕ) : ‖P n‖ ≤ 1 := (stationPullNorm _ _).trans (hu n)
  have hEquip (n : ℕ) (X : Op K) : Commute (P n) (J.right.pull X) := by
    rw [← hE n X]
    exact stationPull_commute _ (he n X)
  have hLine (j : AxisIndex ι) (t : ℝ) (v : Y.E) :
      let W := J.left.pull (unitaryOp (x.F.D (t • f j)))
      Tendsto (fun n => P n (W v) - W (P n v)) atTop (𝓝 0) := by
    let A := fun n => J.left.pull (unitaryOp (x.F.D (t • g n j)))
    have ha (n : ℕ) : ‖A n‖ ≤ 1 :=
      (pullNorm J.left.toOperation _).trans (stationUnitaryNorm _)
    have h₀ := flight_pull_limit Z hZ (fun n => U n * A n) (fun n => A n * U n)
      (fun n => (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hu n)).trans (ha n)))
      (fun n => (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans (hu n)))
      (hw j t) v
    refine h₀.congr' ?_
    filter_upwards [hW] with n hn
    dsimp only [P,A]
    rw [← hn j t]
    simp only [stationPull_apply,mul_apply_eq_comp,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨V,hV,hC,hLim⟩ := flight_fixed_matrix J f hf P hP hEquip hLine
  have hBack (n : ℕ) (A : Op Y) : pullOp (Z n).symm (pullOp (Z n) A) = A := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm (Z n).symm A
  refine ⟨fun n => pullOp (Z n).symm (V n),
    fun n => (stationPullNorm _ _).trans (hV n),?_,?_⟩
  · filter_upwards [hW] with n hn A ha
    apply ha
    · intro X
      have h := hC n (J.right.pull X) (fun B hB _ => hB X)
      have h' := stationPull_commute (Z n).symm h
      rw [← hE n X,hBack] at h'
      exact h'
    · intro j t
      have h := hC n (J.left.pull (unitaryOp (x.F.D (t • f j)))) (fun B _ hB => hB j t)
      have h' := stationPull_commute (Z n).symm h
      rw [← hn j t,hBack] at h'
      exact h'
  intro v
  have hi (u : Y.E) : Tendsto (fun n => (Z n).symm u) atTop (𝓝 u) :=
    tendsto_unitary_symm_apply (V := LinearIsometryEquiv.refl ℂ _) hZ u
  have h := flight_pull_limit (fun n => (Z n).symm) hi P V hP hV hLim v
  exact h.congr fun n => by
    dsimp only [P]
    rw [hBack]

end QG.Scalar.Fields
