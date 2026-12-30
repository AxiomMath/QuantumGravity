import QG.Scalar.Scattering.Shifts.HardShiftComplexEntry
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.Shifts.HardShiftOutputMeasure
import QG.Scalar.Scattering.Shifts.HardShiftSectionAction

/-! The transpose of the physical marked row at fixed spatial total. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private hardShiftToIncoming_comp from QG.Scalar.Scattering.Shifts.HardShiftComplexEntry

local instance reversePhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseLegSFinite : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

local instance reverseSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

abbrev HardShiftOutgoingFibre := ℝ × Space3 × Angle

def hardShiftOutgoingFibreMeasure : Measure HardShiftOutgoingFibre :=
  (volume : Measure ℝ).prod (occupationLegMeasure.prod phaseTwo)

local instance reverseFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

def hardShiftToOutput (v : Space3) (o : HardShiftOutgoingFibre) : HardShiftOutput :=
  ((o.1,v),o.2)

def hardShiftIncomingPair (v : Space3) (z : Sample) : Shell 2 :=
  boostedRestPair (z.1,v) z.2

def hardShiftReverseCoeff (c : Constants) (B D : ℝ) (v : Space3)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (o : HardShiftOutgoingFibre) (z : Sample) : ℝ :=
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  let u := hardShiftToJitter c k i z
  if out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
      activeSample k u ∧ future (shifted c k i u.1) then
    (-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k)) *
      soft k i (a 2) * (∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)) *
        (hardShiftIncomingDensity c k i z).toReal
  else 0

private theorem hardShiftIncomingDensity_ne_top (c : Constants) (k : Shell 3)
    (i : Fin 2) (z : Sample) : hardShiftIncomingDensity c k i z ≠ ⊤ := by
  unfold hardShiftIncomingDensity hardShiftEnergyDensity
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne

private theorem hardShiftShifted_jitter (c : Constants) (k : Shell 3)
    (hk : k 2 ≠ 0) (i : Fin 2) (z : Sample) :
    shifted c k i (hardShiftToJitter c k i z).1 = (z.1,(total k).2) := by
  refine Prod.ext ?_ rfl
  have he := congrArg (fun y : Sample => y.1) (hardShiftToIncoming_comp c k hk i z)
  exact he

private theorem incoming_jitter_eq (c : Constants) {v : Space3} {o : HardShiftOutgoingFibre}
    (h : hardShiftToOutput v o ∈ hardShiftOutputDomain) (hk : (hardShiftOutputMap
      (hardShiftToOutput v o)) 2 ≠ 0) (i : Fin 2) (z : Sample)
    (hf : let k := hardShiftOutputMap (hardShiftToOutput v o)
          future (shifted c k i (hardShiftToJitter c k i z).1)) :
    let k := hardShiftOutputMap (hardShiftToOutput v o)
    incoming c k i (hardShiftToJitter c k i z).1 z.2 = hardShiftIncomingPair v z := by
  let k := hardShiftOutputMap (hardShiftToOutput v o)
  change incoming c k i (hardShiftToJitter c k i z).1 z.2 = hardShiftIncomingPair v z
  have htotal : total k = (o.1,v) := hardShiftTriple_total h.1 h.2 o.2.2
  rw [incoming_eq_boostedRestPair _ _ _ _ _ hf, hardShiftShifted_jitter c k hk,
    htotal, hardShiftIncomingPair]

private theorem hardShiftIncomingDensity_apply_chart (c : Constants) (v : Space3)
    (o : HardShiftOutgoingFibre) (ho : hardShiftToOutput v o ∈ hardShiftOutputDomain)
    (i : Fin 2) (z : Sample) :
    hardShiftIncomingDensity c (hardShiftOutputMap (hardShiftToOutput v o)) i z =
      hardShiftChartDensity c v o.2.1 i o.1 o.2.2 z.1 z.2 :=
  (hardShiftChartDensity_eq c ho.1 ho.2 i o.2.2 z.1 z.2).symm

theorem hardShiftFreeMarked_eq_fixedTotalRows (c : Constants) (B D t : ℝ)
    (v : Space3) (o : HardShiftOutgoingFibre) (a : Spins 3) {u : Sector 2}
    (hu : ∀ s, Measurable (fun p => u p s)) :
    (hardShiftOutputDomain.indicator (fun out =>
      hardShiftFreeMarked c B D t u (hardShiftOutputMap out) a)) (hardShiftToOutput v o) =
      ∑ i : Fin 2, ∫ z : Sample, cis (t * (o.1-z.1) / c.hbar) *
        (∑ s : Spins 2, (hardShiftReverseCoeff c B D v i a s o z : ℂ) *
          u (hardShiftIncomingPair v z) s) ∂sampleMeasure := by
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  by_cases ho : out ∈ hardShiftOutputDomain
  · rw [indicator_of_mem ho]
    have htotal : total k = (o.1,v) := hardShiftTriple_total ho.1 ho.2 o.2.2
    have hE : energy k = o.1 := congrArg Prod.fst htotal
    change hardShiftFreeMarked c B D t u k a = _
    by_cases hk : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D
    · simp only [hardShiftFreeMarked, ite_eq_left hk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hardShiftFreeSample_integral_incoming c k (hk.1.1 2) i _ t hu]
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_hardShiftIncomingDensity c k i)
        (ae_of_all _ (fun z => (hardShiftIncomingDensity_ne_top c k i z).lt_top))]
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      let zz := hardShiftToJitter c k i z
      change ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ) *
          ((soft k i (a 2) : ℂ) * ((hardShiftIncomingDensity c k i z).toReal •
            (cis (t*(energy k-z.1)/c.hbar) *
              hardShiftBareSample c k i (fun j => a j.castSucc) u zz))) =
        ∑ s : Spins 2, cis (t*(o.1-z.1)/c.hbar) *
          ((hardShiftReverseCoeff c B D v i a s o z : ℂ) * u (hardShiftIncomingPair v z) s)
      by_cases hz : activeSample k zz ∧ future (shifted c k i zz.1)
      · have hpair := incoming_jitter_eq c ho (hk.1.1 2) i z hz.2
        change incoming c k i zz.1 zz.2 = hardShiftIncomingPair v z at hpair
        have hSpin : hardShiftBareSample c k i (fun j => a j.castSucc) u zz =
            ∑ s : Spins 2, (↑(∏ j : Fin 2, spinEntry c k i j zz.1 zz.2 (s j)
              (a j.castSucc)) : ℂ) * u (hardShiftIncomingPair v z) s := by
          rw [hardShiftBareSample, ite_eq_left hz, hpair]
        have hguard : out ∈ hardShiftOutputDomain ∧ massShell k ∧
            hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
            activeSample k zz ∧ future (shifted c k i zz.1) :=
          ⟨ho,hk.1,hk.2.1,hk.2.2,hz.1,hz.2⟩
        rw [hSpin]
        simp only [hE, Complex.real_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [hardShiftReverseCoeff, ite_eq_left hguard]
        simp only [Complex.ofReal_mul]
        ring
      · have hzero (s : Spins 2) : hardShiftReverseCoeff c B D v i a s o z = 0 := by
          unfold hardShiftReverseCoeff
          exact ite_eq_right (fun h => hz h.2.2.2.2)
        have hbare : hardShiftBareSample c k i (fun j => a j.castSucc) u zz = 0 := by
          unfold hardShiftBareSample
          exact ite_eq_right hz
        simp only [hbare, mul_zero, smul_zero, hzero,
          Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
    · have hzero (i : Fin 2) (s : Spins 2) (z : Sample) :
          hardShiftReverseCoeff c B D v i a s o z = 0 := by
        unfold hardShiftReverseCoeff
        exact ite_eq_right (fun h => hk ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩)
      simp only [hardShiftFreeMarked, ite_eq_right hk, hzero, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, mul_zero, integral_zero]
  · rw [indicator_of_notMem ho]
    have hzero (i : Fin 2) (s : Spins 2) (z : Sample) :
        hardShiftReverseCoeff c B D v i a s o z = 0 := by
      unfold hardShiftReverseCoeff
      exact ite_eq_right (fun h => ho h.1)
    simp only [hzero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, integral_zero]

/-- The reverse complex component has the conjugate phase and the exact
real spin coefficient. Its measure is Lebesgue in outgoing energy, with
the physical marked-leg measure and normalized outgoing angle. -/
def hardShiftReverseRow (c : Constants) (B D t : ℝ) (v : Space3)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (z : Sample) : ℂ :=
  ∫ o : HardShiftOutgoingFibre,
    conj (cis (t*(o.1-z.1)/c.hbar)) * (hardShiftReverseCoeff c B D v i a s o z : ℂ) *
      w (hardShiftOutputMap (hardShiftToOutput v o)) a ∂hardShiftOutgoingFibreMeasure

theorem hardShiftReverseRow_pairing (c : Constants) (B D t : ℝ) (v : Space3)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (u : Sector 2)
    (hI : Integrable (fun y : HardShiftOutgoingFibre × Sample =>
      conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
        (cis (t*(y.1.1-y.2.1)/c.hbar) *
          ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) *
            u (hardShiftIncomingPair v y.2) s)))
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure)) :
    (∫ o : HardShiftOutgoingFibre, conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
      (∫ z : Sample, cis (t*(o.1-z.1)/c.hbar) *
        ((hardShiftReverseCoeff c B D v i a s o z : ℂ) * u (hardShiftIncomingPair v z) s)
        ∂sampleMeasure) ∂hardShiftOutgoingFibreMeasure) =
      ∫ z : Sample, conj (hardShiftReverseRow c B D t v i a s w z) *
        u (hardShiftIncomingPair v z) s ∂sampleMeasure := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change (∫ o : HardShiftOutgoingFibre,
      conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
        (cis (t*(o.1-z.1)/c.hbar) * ((hardShiftReverseCoeff c B D v i a s o z : ℂ) *
          u (hardShiftIncomingPair v z) s)) ∂hardShiftOutgoingFibreMeasure) =
      conj (hardShiftReverseRow c B D t v i a s w z) * u (hardShiftIncomingPair v z) s
  unfold hardShiftReverseRow
  rw [← integral_conj, ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun o => ?_
  simp only [map_mul, RCLike.conj_conj, Complex.conj_ofReal]
  ring

theorem hardShiftReverseCoeff_incomingSupport (c : Constants) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {D : ℝ} {v : Space3} {i : Fin 2} {a : Spins 3} {s : Spins 2}
    {o : HardShiftOutgoingFibre} {z : Sample}
    (h : hardShiftReverseCoeff c B D v i a s o z ≠ 0) :
    z.1 ∈ Ioo 0 (B/2) ∧ z.1 ∈ Icc (o.1/2) (2*o.1) ∧ o.1 ≤ D := by
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  let zz := hardShiftToJitter c k i z
  have hguard : out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
      activeSample k zz ∧ future (shifted c k i zz.1) := by
    by_contra hn
    apply h
    unfold hardShiftReverseCoeff
    exact ite_eq_right hn
  have htotal : total k = (o.1,v) := hardShiftTriple_total hguard.1.1 hguard.1.2 o.2.2
  have hE : energy k = o.1 := congrArg Prod.fst htotal
  have hpair := hardShift_incoming_total c k i zz.1 zz.2 hguard.2.2.2.2.2
  rw [show shifted c k i zz.1 = (z.1,(total k).2) from
    hardShiftShifted_jitter c k (hguard.2.1.1 2) i z] at hpair
  obtain ⟨hred,_,hband⟩ := hardShiftMask_incomingBand c hB hsmall
    hguard.2.1 hguard.2.2.1 i hguard.2.2.2.2.1.1 zz.2
  rw [hpair] at hred hband
  rw [hE] at hband
  exact ⟨hred,hband,hE ▸ hguard.2.2.2.1⟩

theorem hardShiftReverseRow_zero_above (c : Constants) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {D : ℝ} (t : ℝ) (v : Space3) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (w : Sector 3) {z : Sample} (hz : 2*D < z.1) :
    hardShiftReverseRow c B D t v i a s w z = 0 := by
  have hk (o : HardShiftOutgoingFibre) : hardShiftReverseCoeff c B D v i a s o z = 0 := by
    by_contra h
    obtain ⟨_,⟨_,hup⟩,ho⟩ := hardShiftReverseCoeff_incomingSupport c hB hsmall h
    linarith
  simp [hardShiftReverseRow, hk]


end QG.Scalar.Scattering
