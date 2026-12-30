import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentSpectralWait

/-! First cut-energy prices for signed wait discrepancies. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Recognition QG.Spectral
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {f : Factors x} {ι : Type*} {X : Type}
  [MeasurableSpace X]

/-- An error in the installed spectral coordinates retains its higher
graph bound during free flight. Transport through the actual inverse cut
map and interpolate against its unchanged Hilbert norm to pay first
cut energy. The selected higher order and constant apply to both signs
and every date. -/
theorem response_wait_return_first_error (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ t (e : x.H.E) {R : ℝ},
      (S.fock c.hbar).energy.graphBound q e R →
      (S.fock c.hbar).energy.graphBound 1
        ((x.J.trans x.energyMap).symm (x.F.free t e)) (Real.sqrt (‖e‖ * (C * R))) := by
  let U := x.J.trans x.energyMap
  let E := (S.fock c.hbar).energy
  have hU : GraphControl E U.symm := by
    change GraphControl (S.fock c.hbar).energy _
    rw [← hF]
    exact h.2.2.2.2
  obtain ⟨q, C, hq, hC, hControl⟩ := hU 2 (by norm_num)
  refine ⟨q, hq, C, hC, ?_⟩
  intro t e R hError
  obtain ⟨y, hy, hyn⟩ := hError
  have hy' : Graph (x.F.energy.power q) e y := by simpa only [hF] using hy
  obtain ⟨hw, hwn⟩ := response_free_energyGraph q t hy'
  have hw' : Graph (E.power q) (x.F.free t e) (x.F.free t y) := by
    change Graph ((S.fock c.hbar).energy.power q) _ _
    rwa [← hF]
  obtain ⟨z, hz, hzn⟩ := hControl ⟨_, hw'.choose⟩
  rw [graphValue hw' _] at hzn
  let v := U.symm (x.F.free t e)
  have hZero : Graph (E.power 0) v v := (powerZero E v v).mpr rfl
  obtain ⟨d, hd, hdn⟩ :=
    powerMidpoint (S.energyScale c.quantum).nonnegative (by norm_num) hZero hz
  have hd' : Graph (E.power 1) v d := by norm_num at hd ⊢; exact hd
  have hvn : ‖v‖ = ‖e‖ := by
    rw [show v = U.symm (x.F.free t e) from rfl, U.symm.norm_map]
    exact (lowerClock_freeUnitary x t).norm_map e
  refine ⟨d, hd', ?_⟩
  calc
    ‖d‖ = Real.sqrt (‖d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖v‖ * ‖z‖) := Real.sqrt_le_sqrt hdn
    _ ≤ Real.sqrt (‖e‖ * (C * R)) := by
      rw [hvn]
      apply Real.sqrt_le_sqrt
      rw [hwn] at hzn
      exact mul_le_mul_of_nonneg_left
        (hzn.trans (mul_le_mul_of_nonneg_left hyn hC.le)) (norm_nonneg e)

/-- After a signed wait, transport a spectral retained series through the
literal inverse cut map. The first-energy discrepancy is supplied by the
higher graph and Hilbert norm of the original spectral error. The row
graph prices and the overlap test are on the returned vectors. -/
theorem response_wait_return_mixed_of_rows (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ (t : ℝ) (u : x.H.E)
      (v : ι → x.H.E), Summable v →
      let U := x.J.trans x.energyMap
      let w := fun i => U.symm (x.F.free t (v i))
      let e := x.energyMap u - ∑' i, v i
      ∀ {R : ℝ}, (S.fock c.hbar).energy.graphBound q e R →
      ∀ (A : ι → ShellObservable X) (D : ι → Set X), (∀ i, MeasurableSet (D i)) →
      (∀ i, ((A i).spectral S).P (D i) (w i) = w i) →
      ∀ {N : ℝ}, 0 ≤ N →
      (∀ (I : Finset ι) n (k : Shell n), ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N) →
      ∀ (price : ι → ℝ), (∀ i, 1 ≤ price i) →
      Summable (fun i => (price i * ‖v i‖)^2) →
      (∀ i, ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (w i) z ∧
        ResponseMomentGraph S 2 (w i) m ∧ ‖z‖ ≤ price i * ‖w i‖ ∧ ‖m‖ ≤ price i * ‖w i‖) →
      let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm (x.wait t u)) z ∧
        ResponseMomentGraph S 2 (x.J.symm (x.wait t u)) m ∧
        ‖z‖ + ‖m‖ ≤ 2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖v i‖)^2) +
          B * Real.sqrt (‖e‖ * (C * R)) := by
  obtain ⟨q, hq, C, hC, hReturn⟩ := response_wait_return_first_error S hF h
  refine ⟨q, hq, C, hC, ?_⟩
  intro t u v hSum U w e R hError A D hD hw N hN hOverlap price hPrice hSquare hRows B
  let G := (lowerClock_freeUnitary x t).trans U.symm
  have hW : HasSum w (G (∑' i, v i)) := hSum.hasSum.map G G.continuous
  have hNorm (i : ι) : ‖w i‖ = ‖v i‖ := G.norm_map _
  have hSquare' : Summable (fun i => (price i * ‖w i‖)^2) := by simpa only [hNorm] using hSquare
  have hDiff : x.J.symm (x.wait t u) - ∑' i, w i = G e := by
    rw [hW.tsum_eq, show e = x.energyMap u - ∑' i, v i from rfl, map_sub G]
    congr 1
    change x.J.symm (x.wait t u) = x.J.symm (x.energyMap.symm (x.F.free t (x.energyMap u)))
    rw [← energyMap_wait, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨r, hr, hrn⟩ := hReturn t e hError
  change Graph ((S.fock c.hbar).energy.power 1) (G e) r at hr
  rw [← hDiff] at hr
  obtain ⟨_, z, m, hz, hm, hn⟩ :=
    response_retained_moment_series S A D hD hN hOverlap w hw price hPrice hSquare' hRows
  obtain ⟨p, s, hp, hs, hps⟩ := response_raised_moment_add_error S c.quantum hz hm hr
  refine ⟨p, s, hp, hs, hps.trans (add_le_add ?_ ?_)⟩
  · simpa only [hNorm] using hn
  · exact mul_le_mul_of_nonneg_left hrn (by positivity)

end QG.Scalar.Fields
