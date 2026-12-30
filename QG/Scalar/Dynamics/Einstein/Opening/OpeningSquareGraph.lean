import QG.Scalar.Fields.Newton.Profiles.NewtonColourSymmetric
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Equality of the installed interval graphs from the clipped interior rows. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide wide_borel wide_of_narrow)
open Scattering.RadialRegistration (base)
open private narrowSquare narrowSquare_borel wideSupport wideSupport_measurable wide_off_support
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

private theorem opening_square_supported_multiplier (E : Spectrum completedHilbert)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (hSupport : ∀ e ∉ B, f e = 0) (x : completedHilbert.E) :
    E.bounded f (E.P B x) = E.bounded f x ∧ E.P B (E.bounded f x) = E.bounded f x := by
  have hSymbol : f * ind B = f := by
    funext e
    by_cases he : e ∈ B
    · simp [ind, he]
    · simp [ind, he, hSupport e he]
  have hInput : E.bounded f (E.P B x) = E.bounded f x := by
    rw [← boundedInd E hB, boundedMul E hf (indBB hB), hSymbol]
  refine ⟨hInput, ?_⟩
  rw [← boundedInd E hB, boundedMul E (indBB hB) hf, mul_comm (ind B) f, hSymbol]

/-- Agreement of the two energy-compressed interiors at the contributing
dyads gives graph equality on the common square-localized collision core. -/
theorem opening_square_graph {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {C d : ℝ} {A : Set ℝ} (_hd : 0 < d) (hA : MeasurableSet A) (hAin : A ⊆ Icc (d/4) (4*d))
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T' C A) (R : ℝ) :
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    (∀ j ∈ subtractedIndices c first (4*d), d/4 ≤ 4*(c.mass*r j) →
      let Q : Op completedHilbert := (base c).F.energy.P (Icc 0 (64*(c.mass*r j)))
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v → Q v = v → Sq.P (Iic R) v = v →
        Q (interior c visible stage near T j v) = Q (interior c visible stage near T' j v)) →
    ∀ x ∈ collisionCore (base c), Sq.P (Iic R) x = x → ∀ y z,
      Graph D.generator.operator x y → Graph F.generator.operator x z → y = z := by
  intro Sq hInterior x hx hxSq y z hy hz
  obtain ⟨n, b, hxEnergy, hxCount⟩ := hx
  obtain ⟨m, hm⟩ := exists_nat_ge b
  have hxBound : boundedEnergy (base c) (m : ℝ) x := boundedEnergy_mono hm hxEnergy
  let E : Spectrum completedHilbert := (base c).F.energy
  let u := E.P A x
  let O := relativeEntry_countSquareEnergy c.hbar
  let H := Sq.P (Iic R)
  have hEvent (B : Set ℝ) (hB : MeasurableSet B) : Commute H (E.P B) := by
    change Commute H ((base c).F.energy.P B)
    rw [(base c).F.totalEnergy B hB]
    exact shell_commute completedSectors O (ShellObservable.charge c.hbar)
      measurableSet_Iic (measurable_fst hB)
  have huSq : H u = u :=
    (DFunLike.congr_fun (hEvent A hA).eq x).trans (congrArg (E.P A) hxSq)
  have huCount : finiteCount (base c) n u := outer_energy_project_finiteCount hA hxCount
  have huBound : boundedEnergy (base c) (4*d) u :=
    projected_energy c hA (fun e he => (hAin he).2) x
  have hMulSq {f : ℝ → ℂ} (hf : IsBoundedBorel f) : H (E.bounded f u) = E.bounded f u :=
    (DFunLike.congr_fun (bounded_commutes_of_events E H hEvent hf).eq u).trans
      (congrArg (E.bounded f) huSq)
  have hNarrow (j : ℕ) (e : ℝ) (he : e ∉ wideSupport c j) : narrowSquare c s j e = 0 := by
    have hN : narrow c s j e = 0 := by
      by_contra h
      exact zero_ne_one ((wide_off_support he).symm.trans (wide_of_narrow h))
    change narrow c s j e * narrow c s j e = 0
    rw [hN, zero_mul]
  have hTerm (j : ℕ) (hj : j ∈ subtractedIndices c first (4*d)) :
      polarized c s j (interior c visible stage near T j) u =
        polarized c s j (interior c visible stage near T' j) u := by
    let N := E.bounded (narrowSquare c s j)
    let W := E.bounded (wide c j)
    let I := interior c visible stage near T j
    let I' := interior c visible stage near T' j
    let B := Icc 0 (64*(c.mass*r j))
    let Q := E.P B
    have hN := narrowSquare_borel c s j
    have hW := wide_borel c j
    have hUpper : 0 < c.mass * r j := mul_pos (mass_pos c) (by unfold r; positivity)
    have hSmall : wideSupport c j ⊆ B := fun e he =>
      ⟨(show 0 ≤ c.mass * r j / 4 by positivity).trans he.1.le,
        he.2.le.trans (by linarith only [hUpper])⟩
    have hPol (L : Op completedHilbert) : polarized c s j L u =
        (1/2 : ℂ) • (N (L (W u)) + W (L (N u))) :=
      polarized_apply c s j L u
    rw [hPol, hPol]
    by_cases hMeet : d/4 ≤ 4*(c.mass*r j)
    · have hQW := opening_square_supported_multiplier E (B := B) measurableSet_Icc hW
        (fun e he => wide_off_support (fun hs => he (hSmall hs)))
      have hQN := opening_square_supported_multiplier E (B := B) measurableSet_Icc hN
        (fun e he => hNarrow j e (fun hs => he (hSmall hs)))
      have hWRow : Q (I (W u)) = Q (I' (W u)) :=
        hInterior j hj hMeet n (W u) (outer_energy_multiplier_finiteCount hW huCount)
          (hQW u).2 (hMulSq hW)
      have hNRow : Q (I (N u)) = Q (I' (N u)) :=
        hInterior j hj hMeet n (N u) (outer_energy_multiplier_finiteCount hN huCount)
          (hQN u).2 (hMulSq hN)
      have hLeft : N (I (W u)) = N (I' (W u)) :=
        ((hQN _).1.symm.trans (congrArg N hWRow)).trans (hQN _).1
      have hRight : W (I (N u)) = W (I' (N u)) :=
        ((hQW _).1.symm.trans (congrArg W hNRow)).trans (hQW _).1
      rw [hLeft, hRight]
    · have hEmpty : wideSupport c j ∩ A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun e he =>
          he.1.2.not_ge ((not_le.mp hMeet).le.trans (hAin he.2).1)
      have hZero : E.P (wideSupport c j) u = 0 := by
        change (E.P (wideSupport c j) * E.P A) x = 0
        rw [← E.inter _ _ (wideSupport_measurable c j) hA, hEmpty]
        exact (lawZero E MeasurableSet.empty x).mp measure_empty
      have hZeroMul {f : ℝ → ℂ} (hf : IsBoundedBorel f)
          (hSupport : ∀ e ∉ wideSupport c j, f e = 0) : E.bounded f u = 0 := by
        rw [← (opening_square_supported_multiplier E (wideSupport_measurable c j) hf hSupport u).1,
          hZero, map_zero]
      have hNZero : N u = 0 := hZeroMul hN (hNarrow j)
      have hWZero : W u = 0 := hZeroMul hW (fun _ he => wide_off_support he)
      simp only [hNZero, hWZero, map_zero, add_zero, smul_zero]
  have hSeries : QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n u =
      QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T' n u := by
    rw [newton_colour_series_eq c s visible first stage K near T n huBound,
      newton_colour_series_eq c s visible first stage K near T' n huBound]
    exact congrArg (_ + ·) (Finset.sum_congr rfl hTerm)
  have hD := D.series m n x hxBound hxCount
  have hF := F.series m n x hxBound hxCount
  change Graph D.generator.operator x (E.P A (QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n u))
    at hD
  change Graph F.generator.operator x (E.P A (QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T' n u))
    at hF
  exact ((graphUnique hy hD).trans (congrArg (E.P A) hSeries)).trans (graphUnique hz hF).symm

end QG.Scalar.Dynamics.Einstein
