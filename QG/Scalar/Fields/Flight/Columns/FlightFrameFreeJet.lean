import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAuxNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Row" => Component → ℝ
local notation "Free" => (Row) × (Row) × (Axis → Row)

def flightFrameFreeJet (c : Constants) : Free →L[ℝ] Jet := by
  let L : Free →ₗ[ℝ] Jet :=
    { toFun := fun u => ((fun i j => c.kappa * u.1 (tt i j), 0, 0),
        (⟨fun k i j => c.kappa * u.2.2 k (tt i j),
          Matrix.of fun i j => u.2.1 (tt i j) / c.kappa,
          u.2.1 sc, fun k => u.2.2 k sc, 0, 0⟩ : DensityRates).entry)
      map_add' := by
        intro u v
        refine Prod.ext (Prod.ext (funext fun i => funext fun j => ?_) (by simp))
          (funext fun q => ?_)
        · simp only [Prod.fst_add, Pi.add_apply, mul_add]
        · rcases q with (⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩) <;>
            simp only [DensityRates.entry, Prod.snd_add, Prod.fst_add, Pi.add_apply,
              Matrix.of_apply, Pi.zero_apply, add_zero, mul_add, add_div]
      map_smul' := by
        intro a u
        refine Prod.ext (Prod.ext (funext fun i => funext fun j => ?_) (by simp))
          (funext fun q => ?_)
        · simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        · rcases q with (⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩) <;>
            simp only [DensityRates.entry, RingHom.id_apply, Prod.smul_snd, Prod.smul_fst,
              Pi.smul_apply, Matrix.of_apply, Pi.zero_apply, smul_eq_mul, mul_zero,
              mul_left_comm, mul_div_assoc] }
  exact L.toContinuousLinearMap

theorem flight_frame_free_jet (c : Constants) (u : Free) :
    let H : DensityValues := ⟨Matrix.of fun i j => c.kappa * u.1 (tt i j),0,0⟩
    let D : DensityRates :=
      ⟨fun k i j => c.kappa * u.2.2 k (tt i j),
        Matrix.of fun i j => u.2.1 (tt i j) / c.kappa,u.2.1 sc,fun k => u.2.2 k sc,0,0⟩
    flightFrameFreeJet c u = (H.coords,D.entry) := by
  rfl

theorem flight_frame_free_direction (c : Constants) {w : Amp} (hw : SmoothEnergy w) (x : Space3) :
    ((baseDensityValues c w 0 x).coords - flatValues.coords,
      (baseDensityRates c w 0 x).entry) =
        flightFrameFreeJet c (fun i => position w i x,fun i => velocity w i x,
          fun k i => partialD (position w i) k x) := by
  rw [flight_frame_free_jet]
  apply Prod.ext
  · refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext ?_ (funext fun i => ?_))
    · change ((1 + (0 : Aux).1.1 x) * kr i j + c.kappa * position w (tt i j) x) -
          (1 : Mat3) i j = c.kappa * position w (tt i j) x
      rw [Matrix.one_apply]
      change (1 + 0) * kr i j + c.kappa * position w (tt i j) x - kr i j = _
      ring
    · change (0 : ℝ) - 0 = 0
      exact sub_zero 0
    · change (0 : ℝ) - 0 = 0
      exact sub_zero 0
  · funext q
    rcases q with (⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩)
    · change partialD (fun z => (1 + (0 : Aux).1.1 z) * kr i j +
          c.kappa * position w (tt i j) z) k x =
        c.kappa * partialD (position w (tt i j)) k x
      change partialD (fun z => (1 + 0) * kr i j + c.kappa * position w (tt i j) z) k x = _
      simp only [add_zero, one_mul]
      have hPos := ((Energy.position_smooth hw (tt i j)).differentiable (by norm_num) x).hasFDerivAt
      have he := congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis k))
        ((hPos.const_mul c.kappa).const_add (kr i j)).fderiv
      simpa only [partialD, _root_.smul_apply, smul_eq_mul] using he
    · change velocity w (tt i j) x / c.kappa + partialD (0 : Function3) i x +
          partialD (0 : Function3) j x - 2 / 3 * kr i j *
            ∑ k : Axis, partialD (0 : Function3) k x = velocity w (tt i j) x / c.kappa
      simp
    · rfl
    · rfl
    · change partialD (0 : Function3) i x = 0
      simp
    · change partialD (0 : Function3) i x = 0
      simp

end QG.Scalar.Fields
