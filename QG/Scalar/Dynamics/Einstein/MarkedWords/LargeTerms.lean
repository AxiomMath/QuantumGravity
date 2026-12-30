import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInstalled

/-! Spin-event commutation for the rows above the reached lower edge. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_count middle_energy)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow_borel wide_borel)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private spin_commutes_shell_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
open private conversion_spin_energy_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private guard from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private zero_of_incompatible_cuts
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInstalled

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

set_option backward.isDefEq.respectTransparency false in
/-- A common row below the smaller threshold vanishes inside any tested middle
band. Rows above that threshold and the tested near operators commute by the
supplied identities. -/
theorem subtraction_large_terms {Y : Type} [MeasurableSpace Y]
    (h : FromRows c s visible first stage K A near T C B V)
    (O : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (lo : ℝ) (hlo : 0 ≤ lo)
    (hK : ∀ i j, visible ≤ j → lo / 64 ≤ c.mass * (10^5 * r j) →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let P := (O.spectral completedSectors).P F
      P (K i n j v) = K i n j (P v))
    (hA : ∀ i j, first ≤ j → lo ≤ 4 * (c.mass * r j) →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let P := (O.spectral completedSectors).P F
      P (A i n j (middle c visible stage j v)) = A i n j (P (middle c visible stage j v)))
    (hNear : ∀ j ≥ first, lo ≤ 4 * (c.mass * r j) →
      Commute ((O.spectral completedSectors).P F) (near j)) :
    let P := (O.spectral completedSectors).P F
    (∀ i j, visible ≤ j → lo ≤ c.mass * (10^5 * r j) →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      P (commonTerm c visible stage (K i) n j v) = commonTerm c visible stage (K i) n j (P v)) ∧
    (∀ i j, first ≤ j → lo ≤ 4 * (c.mass * r j) →
      Commute P (polarized c s j (interior c visible stage near (T i) j))) := by
  classical
  intro P
  let E : Spectrum completedHilbert := (base c).F.energy
  let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c visible j stage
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
  have hD (j : ℕ) : Commute P (D j) :=
    spin_commutes_shell_event O hF (outerVisibleCarrierObservable c visible j stage)
      (measurableSet_singleton 1)
  have hSub (j : ℕ) : Commute P (guard c visible stage j) :=
    spin_commutes_shell_event O hF
      (outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)))
      (measurableSet_singleton 1)
  have hM (j : ℕ) : Commute P (M j) := by
    unfold M middle
    rw [show (-3/4 : ℝ) = -(3/4) by ring]
    exact (hSub j).mul_right (hE measurableSet_Icc)
  have hCommon (i : Bool) (j : ℕ) (hj : visible ≤ j)
      (hloJ : lo / 64 ≤ c.mass * (10^5 * r j)) (n : ℕ) (v : completedHilbert.E)
      (hv : finiteCount (base c) n v) :
      P (commonTerm c visible stage (K i) n j v) =
        commonTerm c visible stage (K i) n j (P v) := by
    have hd (w : completedHilbert.E) : P (D j w) = D j (P w) :=
      DFunLike.congr_fun (hD j).eq w
    change P (D j (K i n j (D j v))) = D j (K i n j (D j (P v)))
    rw [hd, hK i j hj hloJ n _ (visibleProjection_finiteCount c visible j stage hv), hd]
  have hMiddleBand (j : ℕ) (v : completedHilbert.E) : E.P (band c j) (M j v) = M j v := by
    have hBand : MeasurableSet (band c j) := measurableSet_Icc
    let Q := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    have hGuard : Commute (guard c visible stage j) (E.P (band c j)) := by
      change Commute ((Q.spectral completedSectors).P {1}) ((base c).F.energy.P (band c j))
      rw [(base c).F.totalEnergy _ hBand]
      exact shell_commute completedSectors Q (ShellObservable.charge c.hbar)
        (measurableSet_singleton 1) (measurable_fst hBand)
    have hEq : M j = guard c visible stage j * E.P (band c j) := by
      unfold M middle
      rw [show (-3/4 : ℝ) = -(3/4) by ring]
      rfl
    rw [hEq, ← mul_apply_eq_comp, ← mul_assoc, ← hGuard.eq, mul_assoc,
      ← E.inter _ _ hBand hBand, inter_self]
  have hSmall (i : Bool) (j k n : ℕ) (hloJ : lo ≤ 4 * (c.mass * r j))
      (hk : ¬ lo / 64 ≤ c.mass * (10^5 * r k)) (v : completedHilbert.E) :
      commonTerm c visible stage (K i) n k (M j v) = 0 := by
    have hFloor : lo / 64 ≤ c.mass * (r j / 16) := by
      calc
        lo / 64 ≤ (4 * (c.mass * r j)) / 64 := div_le_div_of_nonneg_right hloJ (by norm_num)
        _ = c.mass * (r j / 16) := by ring
    have hBand : MeasurableSet (band c j) := measurableSet_Icc
    have hDisjoint : Disjoint (band c j) (Iic (c.mass * (10^5 * r k))) := by
      refine Set.disjoint_left.mpr (fun e he hCap => hk ?_)
      exact hFloor.trans (he.1.trans hCap)
    have hBD : E.P (band c j) (D k (M j v)) = D k (M j v) :=
      (DFunLike.congr_fun (visible_energy_cut c visible k stage hBand).symm.eq (M j v)).trans
        (congrArg (D k) (hMiddleBand j v))
    have hCap : E.P (Iic (c.mass * (10^5 * r k))) (D k (M j v)) = D k (M j v) :=
      visible_energy_cap c visible k stage (M j v)
    have hZero : D k (M j v) = 0 :=
      hCap.symm.trans (zero_of_incompatible_cuts E hBand measurableSet_Iic hDisjoint _ hBD)
    change D k (K i n k (D k (M j v))) = 0
    simp only [hZero, map_zero]
  have hDiff (i : Bool) (j : ℕ) (hj : first ≤ j) (hloJ : lo ≤ 4 * (c.mass * r j)) :
      Commute P (difference c visible stage (T i) j) := by
    let L := difference c visible stage (T i) j
    apply ContinuousLinearMap.ext
    intro u
    refine congrFun (Continuous.ext_on (dense_collisionCore (base c))
      (P.continuous.comp L.continuous) (L.continuous.comp P.continuous) ?_) u
    intro v hv
    change completedHilbert.E at v
    obtain ⟨n, _, _, hn⟩ := hv
    have hm (w : completedHilbert.E) : P (M j w) = M j (P w) := DFunLike.congr_fun (hM j).eq w
    have hSum := (common_hasSum visible stage (K i) n MeasurableSet.univ
      (middle_energy c visible stage j v)).summable
    change Summable (fun k => if visible ≤ k then commonTerm c visible stage (K i) n k
      (E.P univ (M j v)) else 0) at hSum
    simp only [E.unit, one_apply_eq_self] at hSum
    change P (difference c visible stage (T i) j v) = difference c visible stage (T i) j (P v)
    rw [h.read i j hj n v hn, h.read i j hj n (P v) (hCount n v hn)]
    change P (M j (A i n j (M j v) - _)) = M j (A i n j (M j (P v)) - _)
    rw [hm, map_sub, hA i j hj hloJ n v hn, hm, P.map_tsum hSum]
    congr 2
    apply tsum_congr
    intro k
    by_cases hk : visible ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk]
      by_cases hLarge : lo / 64 ≤ c.mass * (10^5 * r k)
      · rw [hCommon i k hk hLarge n _ (middle_count c visible stage j hn), hm]
      · rw [hSmall i j k n hloJ hLarge v, hSmall i j k n hloJ hLarge (P v), map_zero]
    · rw [ite_eq_right hk, ite_eq_right hk, map_zero]
  constructor
  · intro i j hj hloJ n v hv
    exact hCommon i j hj ((by linarith only [hlo] : lo / 64 ≤ lo).trans hloJ) n v hv
  · intro i j hj hloJ
    have hPosition := hNear j hj hloJ
    have hInside : Commute P (interior c visible stage near (T i) j) :=
      ((((hSub j).mul_right hPosition).mul_right (hDiff i j hj hloJ)).mul_right hPosition).mul_right
        (hSub j)
    have hW := conversion_spin_energy_commutes (c := c) O hF (wide_borel c j)
    have hI := conversion_spin_energy_commutes (c := c) O hF
      (bbMul (narrow_borel c s j) (narrow_borel c s j))
    exact (((hI.mul_right hInside).mul_right hW).add_right ((hW.mul_right hInside).mul_right hI)).smul_right _

end QG.Scalar.Dynamics.Radiation
