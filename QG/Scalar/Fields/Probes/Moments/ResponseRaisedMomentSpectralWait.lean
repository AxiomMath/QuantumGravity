import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentFlight
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentRow

/-! Exact free-flight transport on a retained raised series in the
installed spectral coordinates. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private response_projected_wave_value from QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {ι : Type*} {X : Type} [MeasurableSpace X]

/-- A retained shell projection is fixed by the same vector support
condition after either sign of free flight. -/
theorem response_free_shell_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (A : ShellObservable X) {D : Set X} (hD : MeasurableSet D) {v : x.H.E}
    (hv : (A.spectral S).P D v = v) :
    (A.spectral S).P D (x.F.free t v) = x.F.free t v := by
  apply response_projected_wave_value S A hD hv (fun n (k : Shell n) =>
    forward c.hbar t (freeTotal c.hbar k).1)
  intro n
  rw [hF, Fock.free]
  exact ((S.energy_graph (forwardBB c.hbar t).1 _ _).mp
    (graphBounded (S.fock c.hbar).energy (forwardBB c.hbar t) v)) n

/-- The physical wait in the installed spectral coordinates preserves
both graph values and their norms, for all real dates. -/
theorem response_wait_spectral_mixed_price (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {u z m : x.H.E}
    (hz : Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.energyMap u) z)
    (hm : ResponseMomentGraph S 2 (x.energyMap u) m) :
    Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.energyMap (x.wait t u)) (x.F.free t z) ∧
      ResponseMomentGraph S 2 (x.energyMap (x.wait t u)) (x.F.free t m) ∧
      ‖x.F.free t z‖ + ‖x.F.free t m‖ = ‖z‖ + ‖m‖ := by
  rw [energyMap_wait t u]
  have hz' : Graph (x.F.energy.power (1 / 2)) (x.energyMap u) z := by rwa [hF]
  obtain ⟨hp, hpn⟩ := response_free_energyGraph (1 / 2) t hz'
  obtain ⟨hq, hqn⟩ := response_free_moment_graph S hF t hm
  refine ⟨?_, hq, by rw [hpn, hqn]⟩
  simpa only [← hF] using hp

/-- The same retained columns remain available for the inverse cut map.
The residual after summing the flown rows is the free image of the
original first-energy residual, with the same bound. -/
theorem response_wait_spectral_retained_decomposition (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (A : ι → ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (v : ι → x.H.E) (hSum : Summable v)
    (hv : ∀ i, ((A i).spectral S).P (D i) (v i) = v i) {u : x.H.E} {R : ℝ}
    (hError : (S.fock c.hbar).energy.graphBound 1 (x.energyMap u - ∑' i, v i) R) :
    let w := fun i => x.F.free t (v i)
    Summable w ∧ (∀ i, ((A i).spectral S).P (D i) (w i) = w i ∧ ‖w i‖ = ‖v i‖) ∧
      (S.fock c.hbar).energy.graphBound 1 (x.energyMap (x.wait t u) - ∑' i, w i) R := by
  intro w
  let U := x.F.free t
  have hW : HasSum w (U (∑' i, v i)) := hSum.hasSum.map U U.continuous
  refine ⟨hW.summable, fun i => ⟨response_free_shell_support S hF t (A i) (hD i) (hv i),
    (lowerClock_freeUnitary x t).norm_map _⟩, ?_⟩
  rw [energyMap_wait t u, hW.tsum_eq]
  change (S.fock c.hbar).energy.graphBound 1 (U (x.energyMap u) - U (∑' i, v i)) R
  rw [← map_sub U]
  obtain ⟨z, hz, hzn⟩ := hError
  have hz' : Graph (x.F.energy.power 1) (x.energyMap u - ∑' i, v i) z := by rwa [hF]
  obtain ⟨hp, hpn⟩ := response_free_energyGraph 1 t hz'
  exact ⟨x.F.free t z, by simpa only [← hF] using hp, hpn.trans_le hzn⟩

/-- In the installed spectral coordinates, a whole retained series and
its first-energy discrepancy pay the same graph budget after the actual
signed wait. Both bounds and the support overlap are measured before
the multiplication by the free phase. -/
theorem response_wait_spectral_retained_series (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (A : ι → ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) n (k : Shell n),
      ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N)
    (v : ι → x.H.E) (hv : ∀ i, ((A i).spectral S).P (D i) (v i) = v i)
    (price : ι → ℝ) (hPrice : ∀ i, 1 ≤ price i)
    (hSquare : Summable (fun i => (price i * ‖v i‖)^2))
    (hRows : ∀ i, ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (v i) z ∧
      ResponseMomentGraph S 2 (v i) m ∧ ‖z‖ ≤ price i * ‖v i‖ ∧ ‖m‖ ≤ price i * ‖v i‖)
    {u : x.H.E} {R : ℝ}
    (hError : (S.fock c.hbar).energy.graphBound 1 (x.energyMap u - ∑' i, v i) R) :
    let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
    ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.energyMap (x.wait t u)) z ∧
      ResponseMomentGraph S 2 (x.energyMap (x.wait t u)) m ∧
      ‖z‖ + ‖m‖ ≤ 2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖v i‖)^2) + B * R := by
  intro B
  have hB : 0 ≤ B := by positivity
  obtain ⟨_, z, m, hz, hm, hn⟩ :=
    response_retained_moment_series S A D hD hN hOverlap v hv price hPrice hSquare hRows
  obtain ⟨e, he, hen⟩ := hError
  obtain ⟨p, q, hp, hq, hpq⟩ := response_raised_moment_add_error S c.quantum hz hm he
  obtain ⟨hp', hq', hNorm⟩ := response_wait_spectral_mixed_price S hF t hp hq
  refine ⟨_, _, hp', hq', ?_⟩
  rw [hNorm]
  exact hpq.trans (add_le_add hn (mul_le_mul_of_nonneg_left hen hB))

end QG.Scalar.Fields
