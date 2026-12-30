import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInstalled

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide wide_borel)

namespace QG.Scalar.Dynamics.Radiation

open private conversion_spin_energy_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private spin_commutes_shell_event
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
open private zero_of_incompatible_cuts
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInstalled
open private real_pair_of_symmetric
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsPlacements
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private wideSupport wideSupport_measurable narrowSquare_norm_le_projection
  window_norm_le_projection wide_norm_le_one wide_off_support
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- The spectral event remains absent under both signs of the installed
evolution on the annulus. Only rows reaching the enlarged annulus need
the two commutation hypotheses. -/
theorem subtraction_reached_zero {Y : Type} [MeasurableSpace Y]
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {a b : ℝ} (ha : 8*B < a) (O : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    (hCommon : ∀ i j, visible ≤ j → a/16 ≤ c.mass*(10^5*r j) →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let P := (O.spectral completedSectors).P F
      P (commonTerm c visible stage (K i) n j v) = commonTerm c visible stage (K i) n j (P v))
    (hPolar : ∀ i j, first ≤ j → a/16 ≤ 4*(c.mass*r j) →
      Commute ((O.spectral completedSectors).P F) (polarized c s j (interior c visible stage near (T i) j)))
    (v : completedHilbert.E) (hv : (base c).F.energy.P (Icc a b) v = v)
    (hZero : (O.spectral completedSectors).P F v = 0) :
    (O.spectral completedSectors).P F (V v) = 0 ∧
      (O.spectral completedSectors).P F (V.symm v) = 0 := by
  classical
  let P := (O.spectral completedSectors).P F
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE {I : Set ℝ} (hI : MeasurableSet I) : Commute P (E.P I) := by
    rw [← boundedInd E hI]
    exact conversion_spin_energy_commutes O hF (indBB hI)
  have hCount (n : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) n u) :
      finiteCount (base c) n (P u) := by
    have hN := spin_commutes_shell_event O hF ShellObservable.number
      (measurableSet_Iic (a := (n : ℝ)))
    exact (DFunLike.congr_fun hN.symm.eq u).trans (congrArg P hu)
  have hpEnergy {d : ℝ} {u : completedHilbert.E} (hu : boundedEnergy (base c) d u) :
      boundedEnergy (base c) d (P u) :=
    (DFunLike.congr_fun (hE (measurableSet_Iic (a := d))).symm.eq u).trans (congrArg P hu)
  change P v = 0 at hZero
  have hForm (i : Bool) {I : Set ℝ} (hReach : ShellSubtractionReachedInterval B (a/8) (8*b) I)
      (g : Interval c s visible first stage (K i) near (T i) (2*C) I)
      (u : completedHilbert.E) (hu : u ∈ collisionCore (base c))
      (y : completedHilbert.E) (hy : Graph g.generator.operator u y) :
      |(⟪P u, P (Complex.I • y)⟫_ℂ).re| ≤ 0 * ‖P u‖^2 := by
    obtain ⟨hI, hLo⟩ := shell_subtraction_reached_interval_bounds hB
      (show B < a/8 by linarith only [ha]) hReach
    let Q := E.P I
    have hq (w : completedHilbert.E) : P (Q w) = Q (P w) := DFunLike.congr_fun (hE hI).eq w
    have hCommonOn (j : ℕ) (hj : visible ≤ j) (n : ℕ) (w : completedHilbert.E)
        (hw : Q w = w) (hwN : finiteCount (base c) n w) :
        P (commonTerm c visible stage (K i) n j w) =
          commonTerm c visible stage (K i) n j (P w) := by
      by_cases hAct : a/16 ≤ c.mass*(10^5*r j)
      · exact hCommon i j hj hAct n w hwN
      · let D := outerVisibleCarrierProjection completedSectors c visible j stage
        let d := c.mass*(10^5*r j)
        have hDisjoint : Disjoint I (Iic d) := Set.disjoint_left.mpr fun e he ht =>
          hAct ((show a/16 ≤ e from by linarith only [(hLo he).1]).trans ht)
        have hDZero (z : completedHilbert.E) (hz : Q z = z) : D z = 0 := by
          have hFix : Q (D z) = D z :=
            (DFunLike.congr_fun (visible_energy_cut c visible j stage hI).symm.eq z).trans
              (congrArg D hz)
          exact (visible_energy_cap c visible j stage z).symm.trans
            (zero_of_incompatible_cuts E hI measurableSet_Iic hDisjoint (D z) hFix)
        have hwP : Q (P w) = P w := (hq w).symm.trans (congrArg P hw)
        change P (D (K i n j (D w))) = D (K i n j (D (P w)))
        rw [hDZero w hw, hDZero (P w) hwP]
        simp only [map_zero]
    have hPolarOn (j : ℕ) (hj : first ≤ j) (w : completedHilbert.E) (hw : Q w = w) :
        P (subtractedTerm c s visible stage near (middle c visible stage) (T i) j w) =
          subtractedTerm c s visible stage near (middle c visible stage) (T i) j (P w) := by
      change P (polarized c s j (interior c visible stage near (T i) j) w) =
        polarized c s j (interior c visible stage near (T i) j) (P w)
      by_cases hAct : a/16 ≤ 4*(c.mass*r j)
      · exact DFunLike.congr_fun (hPolar i j hj hAct).eq w
      · have hDisjoint : Disjoint I (wideSupport c j) := Set.disjoint_left.mpr fun e he ht =>
          hAct ((show a/16 ≤ e from by linarith only [(hLo he).1]).trans ht.2.le)
        have hPZero (z : completedHilbert.E) (hz : Q z = z) :
            polarized c s j (interior c visible stage near (T i) j) z = 0 := by
          let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
          let U := E.bounded (wide c j)
          have hz₀ := zero_of_incompatible_cuts E hI (wideSupport_measurable c j) hDisjoint z hz
          have hN : ‖N z‖ ≤ ‖E.P (wideSupport c j) z‖ := narrowSquare_norm_le_projection c s j z
          have hU : ‖U z‖ ≤ ‖E.P (wideSupport c j) z‖ :=
            window_norm_le_projection c j (wide_borel c j)
              (wide_norm_le_one c j) (fun _ he => wide_off_support he) z
          have hNZero : N z = 0 := norm_le_zero_iff.mp (hN.trans_eq (by rw [hz₀, norm_zero]))
          have hUZero : U z = 0 := norm_le_zero_iff.mp (hU.trans_eq (by rw [hz₀, norm_zero]))
          rw [polarized_apply]
          change (1/2 : ℂ) • (N (interior c visible stage near (T i) j (U z)) +
            U (interior c visible stage near (T i) j (N z))) = 0
          simp only [hNZero, hUZero, map_zero, add_zero, smul_zero]
        have hwP : Q (P w) = P w := (hq w).symm.trans (congrArg P hw)
        rw [hPZero w hw, hPZero (P w) hwP, map_zero]
    obtain ⟨n, D, hD, hn⟩ := hu
    obtain ⟨d, hd⟩ := exists_nat_ge D
    have hdU := boundedEnergy_mono hd hD
    let f (w : completedHilbert.E) :=
      (∑ j ∈ commonIndices c visible d, commonTerm c visible stage (K i) n j w) +
      ∑ j ∈ subtractedIndices c first d, subtractedTerm c s visible stage near (middle c visible stage) (T i) j w
    have hyRead : Graph g.generator.operator u (Q (f (Q u))) :=
      (g.series.readback hI) d n u hdU hn
    have hyP : Graph g.generator.operator (P u) (Q (f (Q (P u)))) :=
      (g.series.readback hI) d n (P u) (hpEnergy hdU) (hCount n u hn)
    have hqw : Q (Q u) = Q u := by
      change (E.P I * E.P I) u = E.P I u
      rw [← E.inter _ _ hI hI, inter_self]
    have hqn := outer_energy_project_finiteCount hI hn
    have hf : P (f (Q u)) = f (P (Q u)) := by
      dsimp only [f]
      rw [map_add, map_sum, map_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j hj => hCommonOn j (Finset.mem_Ico.mp hj).1 n _ hqw hqn)
        (Finset.sum_congr rfl fun j hj => hPolarOn j (Finset.mem_Ico.mp hj).1 _ hqw)
    have hyPEq : Graph g.generator.operator (P u) (P y) := by
      rw [graphUnique hy hyRead, hq, hf, hq]
      exact hyP
    have hSelf : IsSelfAdjoint g.generator.operator := g.generator.real id measurable_id
    have hPair := symmetricPair (symmetricOfSelfAdjoint hSelf) hyPEq hyPEq
    have hReal := real_pair_of_symmetric (P u) (P y) hPair
    rw [map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      hReal, zero_mul, one_mul, sub_zero, abs_zero, zero_mul]
  obtain ⟨hPlus, hMinus⟩ := shell_subtraction_reached_weighted_propagation h hB P
    (fun _ hI w => DFunLike.congr_fun (hE hI).symm.eq w) ha (L := 0) le_rfl hForm v hv
  exact ⟨norm_le_zero_iff.mp (by simpa only [hZero, norm_zero, mul_zero] using hPlus),
    norm_le_zero_iff.mp (by simpa only [hZero, norm_zero, mul_zero] using hMinus)⟩

end QG.Scalar.Dynamics.Radiation
