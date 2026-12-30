import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionEvents
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard

/-! Exterior events for the original hidden and raw rows and both
placements of the position operator. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow_borel wide_borel)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private conversion_spin_diagonal_commutes conversion_spin_energy_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private guard from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

private theorem spin_commutes_shell_event {Y : Type} [MeasurableSpace Y]
    (O : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    (Q : ShellObservable ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Commute ((O.spectral completedSectors).P F) ((Q.spectral completedSectors).P J) := by
  classical
  apply conversion_spin_diagonal_commutes O hF _ (fun n k => if Q.value n k ∈ J then 1 else 0)
  intro v n
  filter_upwards [Q.spectral_event completedSectors J hJ n v] with k hk
  rw [hk]
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- There is no additional event supplier for a visible, energy, count,
subtraction or middle guard. The row suppliers only constrain the indicated
operators, with the two count-indexed rows tested on count-finite inputs. -/
theorem shell_subtraction_spin_commutes {Y : Type} [MeasurableSpace Y]
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    (O : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    (hK : ∀ i j, visible ≤ j → ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let P := (O.spectral completedSectors).P F
      P (K i n j v) = K i n j (P v))
    (hA : ∀ i j, first ≤ j → ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let P := (O.spectral completedSectors).P F
      P (A i n j (middle c visible stage j v)) = A i n j (P (middle c visible stage j v)))
    (hNear : ∀ j ≥ first, Commute ((O.spectral completedSectors).P F) (near j)) :
    Function.Commute ((O.spectral completedSectors).P F) V ∧
      Function.Commute ((O.spectral completedSectors).P F) V.symm := by
  classical
  let P := (O.spectral completedSectors).P F
  let E : Spectrum completedHilbert := (base c).F.energy
  let D := outerVisibleCarrierProjection completedSectors c visible
  let M := middle c visible stage
  have hE {I : Set ℝ} (hI : MeasurableSet I) : Commute P (E.P I) := by
    rw [← boundedInd E hI]
    exact conversion_spin_energy_commutes O hF (indBB hI)
  have hN (n : ℕ) : Commute P ((base c).F.number.P (Iic (n : ℝ))) :=
    spin_commutes_shell_event O hF ShellObservable.number measurableSet_Iic
  have hCount (n : ℕ) (w : completedHilbert.E) (hw : finiteCount (base c) n w) :
      finiteCount (base c) n (P w) := by
    let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change (N * P) w = P w
    have hComm : Commute P N := hN n
    rw [← hComm.eq]
    exact congrArg P hw
  have hD (j : ℕ) : Commute P (D j stage) :=
    spin_commutes_shell_event O hF (outerVisibleCarrierObservable c visible j stage)
      (measurableSet_singleton 1)
  have hSub (j : ℕ) : Commute P (guard c visible stage j) :=
    spin_commutes_shell_event O hF
      (outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)))
      (measurableSet_singleton 1)
  have hM (j : ℕ) : Commute P (M j) :=
    by
      unfold M middle
      rw [show (-3/4 : ℝ) = -(3/4) by ring]
      exact (hSub j).mul_right (hE measurableSet_Icc)
  have hCommon (i : Bool) (j : ℕ) (hj : visible ≤ j) (n : ℕ) (v : completedHilbert.E)
      (hv : finiteCount (base c) n v) :
      P (commonTerm c visible stage (K i) n j v) =
        commonTerm c visible stage (K i) n j (P v) := by
    have hd (w : completedHilbert.E) : P (D j stage w) = D j stage (P w) :=
      DFunLike.congr_fun (hD j).eq w
    change P (D j stage (K i n j (D j stage v))) = D j stage (K i n j (D j stage (P v)))
    rw [hd, hK i j hj n _ (visibleProjection_finiteCount c visible j stage hv), hd]
  have hDiff (i : Bool) (j : ℕ) (hj : first ≤ j) : Commute P (difference c visible stage (T i) j) := by
    let L := difference c visible stage (T i) j
    apply ContinuousLinearMap.ext
    intro u
    refine congrFun (Continuous.ext_on (dense_collisionCore (base c))
      (P.continuous.comp L.continuous) (L.continuous.comp P.continuous) ?_) u
    intro v hv
    change completedHilbert.E at v
    obtain ⟨n, _, _, hn⟩ := hv
    have hm (w : completedHilbert.E) : P (M j w) = M j (P w) := DFunLike.congr_fun (hM j).eq w
    have hSum := (common_hasSum visible stage (K i) n MeasurableSet.univ (middle_energy c visible stage j v)).summable
    change Summable (fun k => if visible ≤ k then commonTerm c visible stage (K i) n k
      (E.P univ (M j v)) else 0) at hSum
    simp only [E.unit, one_apply_eq_self] at hSum
    change P (difference c visible stage (T i) j v) = difference c visible stage (T i) j (P v)
    rw [h.read i j hj n v hn, h.read i j hj n (P v) (hCount n v hn)]
    change P (M j (A i n j (M j v) - _)) = M j (A i n j (M j (P v)) - _)
    rw [hm, map_sub, hA i j hj n v hn, hm, P.map_tsum hSum]
    congr 2
    apply tsum_congr
    intro k
    by_cases hk : visible ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk, hCommon i k hk n _ (middle_count c visible stage j hn), hm]
    · rw [ite_eq_right hk, ite_eq_right hk, map_zero]
  have hPolar (i : Bool) (j : ℕ) (hj : first ≤ j) :
      Commute P (polarized c s j (interior c visible stage near (T i) j)) := by
    have hInside : Commute P (interior c visible stage near (T i) j) :=
      ((((hSub j).mul_right (hNear j hj)).mul_right (hDiff i j hj)).mul_right (hNear j hj)).mul_right (hSub j)
    have hW := conversion_spin_energy_commutes (c := c) O hF (wide_borel c j)
    have hI := conversion_spin_energy_commutes (c := c) O hF (bbMul (narrow_borel c s j) (narrow_borel c s j))
    exact (((hI.mul_right hInside).mul_right hW).add_right ((hW.mul_right hInside).mul_right hI)).smul_right _
  refine shell_subtraction_installed_commutes h hB P (fun I hI w => DFunLike.congr_fun (hE hI).symm.eq w) ?_
  intro i I hI g t
  obtain ⟨d, _, hEvolution⟩ := g.cutoffs
  apply shell_subtraction_count_evolution_commutes hEvolution P hN _ t
  intro n v hv
  change completedHilbert.E at v
  let Q := E.P I
  have hq (w : completedHilbert.E) : P (Q w) = Q (P w) := DFunLike.congr_fun (hE hI).eq w
  have hVisible (w : completedHilbert.E) (hw : finiteCount (base c) n w) :
      P (visibleSum c visible stage (K i) (commonIndices c visible d) n w) =
        visibleSum c visible stage (K i) (commonIndices c visible d) n (P w) := by
    simp only [visibleSum, sum_apply, map_sum, mul_apply_eq_comp]
    exact Finset.sum_congr rfl fun j hj => hCommon i j (Finset.mem_Ico.mp hj).1 n w hw
  have hPolarSum := Commute.sum_right (subtractedIndices c first d)
    (fun j => polarized c s j (interior c visible stage near (T i) j)) P
    (fun j hj => hPolar i j (Finset.mem_Ico.mp hj).1)
  let L := visibleSum c visible stage (K i) (commonIndices c visible d) n
  let S := ∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near (T i) j)
  have hs (w : completedHilbert.E) : P (S w) = S (P w) := DFunLike.congr_fun hPolarSum.eq w
  change P (Q (L (Q v) + S (Q v))) = Q (L (Q (P v)) + S (Q (P v)))
  have hvQ : finiteCount (base c) n (Q v) := outer_energy_project_finiteCount hI hv
  have hl : P (L (Q v)) = L (P (Q v)) := hVisible (Q v) hvQ
  rw [hq, map_add, hl, hs, hq]

end QG.Scalar.Dynamics.Radiation
