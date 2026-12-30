import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
import QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

/-! Install the transported entrance solve on actual recentered stage inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.ScalarModel.BH (Schedule units)
open QG.Canonical.BH.FractionSymbol

open private partialD_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private conformal_momentum_limit_of_derivative_end
  from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation
open private regularSolve_of_scalar_fields from QG.Scalar.Geometry.Radial.Evolution.RadialSolve

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- At a fixed stage, one scalar Fourier L² width suffices for the
transported selected chart at every active ratio and every placement.
Uniqueness of the conformal slot against its rotations yields the full
regular radial solve at those same inputs. -/
theorem continuation_transported_stage_radialSolve (A : QG.Canonical.BH.Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j) {d : ℝ} {B : ℕ → ℝ}
    (chart : QG.Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    (hBand : 2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) < d / (2 * 4 ^ (6 : ℕ))) :
    ∃ ρ > (0 : ℝ), ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
      let q := S.radialData z
      let u := toEnergy units q
      let b := dilatedSolve L (A.solve t) u
      Energy.Stationary units u 0 b ∧
      ((∀ U : Space3 ≃ₗᵢ[ℝ] Space3, Energy.Stationary units u 0 (rotatedAux U b) →
        (rotatedAux U b).1.1 = b.1.1) → regularSolve q b (radialFourthRoot b)) := by
  obtain ⟨ρ, hρ, hoverlap⟩ := continuation_native_radialData_overlap A t S 6 hpower hBand
  refine ⟨ρ, hρ, fun L hL z a hz hza => ?_⟩
  let q := S.radialData z
  let u := toEnergy units q
  let solve := dilatedSolve L (A.solve t)
  let b := solve u
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  obtain ⟨hs, hnear⟩ := hoverlap L hL z a hz hza
  obtain ⟨hpre, hnear'⟩ := continuation_inverse_dilated_overlap A t hL hs hnear
  have hstat := dilatedSolve_stationary hLpos chart hpre hnear'
  refine ⟨hstat, fun huniq => ?_⟩
  have hr := stage_conformal_radial_of_stationary_unique S hz solve hstat huniq
  have hy : ScalarOnly u := scalarOnly_spherical_energy _
  have hc := stationary_radialFourthRoot hstat hy hr
  have hn (x : Space3) : 0 ≤ radialFourthRoot b ‖x‖ := radialFourthRoot_nonneg b _
  have hend (i k : Axis) : Tendsto (partialD (b.1.2 i) k) (Bornology.cobounded Space3) (𝓝 0) := by
    let c := A.solve t (dilatedEnergy L⁻¹ u)
    have hd := onBranch_partialD_tendsto_cobounded chart hpre hnear' (false, some i) k
    have he : Tendsto (fun x : Space3 => L⁻¹ • x) (Bornology.cobounded Space3)
        (Bornology.cobounded Space3) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.smulOfNeZero (α := Space3) L⁻¹ (inv_ne_zero hLpos.ne')).isClosedEmbedding.tendsto_cocompact
    change Tendsto (partialD (fun x => c.1.2 i (L⁻¹ • x)) k) _ _
    rw [partialD_dilation]
    simpa only [mul_zero, Function.comp_apply, auxiliarySlot, c, u, q] using (hd.comp he).const_mul L⁻¹
  exact regularSolve_of_scalar_fields hs hstat hy hc hn
    (fun U x => (radial_scalar_fields (spherical_is_radial _) U x).1)
    (fun U x => (radial_scalar_fields (spherical_is_radial _) U x).2)
    (conformal_momentum_limit_of_derivative_end hstat hy hc hn hend)

end QG.Scalar.Geometry
