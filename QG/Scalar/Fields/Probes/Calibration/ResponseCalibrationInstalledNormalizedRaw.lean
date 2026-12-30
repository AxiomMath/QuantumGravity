import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow

/-! Convert the original normalized Cartesian row to the raw count row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal

private theorem installedModeInput_raw {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s q n : ℕ) (v : H.E) :
    ∀ᵐ z : Spectator s q × Modes n ∂(spectatorMeasure V s q).prod (dm n),
      (Real.sqrt (((n+(s+q)).factorial : ℝ) / (s+q).factorial) : ℂ) *
          inputWave F V v (z.1,z.2.1) z.2.2 =
        if z.1 ∈ installedSpectatorCut V s q ∧ z.2.1 ∈ trialLegSet V n then
          (Real.sqrt (((s+n+q).choose (s+n)) : ℝ) : ℂ) *
            raw (F.wave (n+(s+q)) v) z.2 (installedSpectatorJoin s q z.1)
        else 0 := by
  let τ := spectatorMeasure V s q
  let α : Measure (Shell n) := volume
  let β : Measure (Spins n) := count
  have h := ((measurePreserving_prodAssoc τ α β).symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving
  have he := (quasiMeasurePreserving_fst (μ := τ.prod α) (ν := β)).ae
    (installedInputWave_raw F hV s q n v)
  filter_upwards [h.ae he] with z hz
  exact hz z.2.2

private theorem installedLabelledRow_out {V : Set Space3} (s q p n : ℕ) :
    QuasiMeasurePreserving (fun z : (Modes p × Modes n) × Spectator s q => (z.2,z.1.1))
      (((dm p).prod (dm n)).prod (spectatorMeasure V s q))
      ((spectatorMeasure V s q).prod (dm p)) :=
  (measurePreserving_swap (μ := dm p) (ν := spectatorMeasure V s q)).quasiMeasurePreserving.comp
    (MeasureTheory.QuasiMeasurePreserving.prodMap
      (quasiMeasurePreserving_fst (μ := dm p) (ν := dm n))
      (MeasurePreserving.id (spectatorMeasure V s q)).quasiMeasurePreserving)

private theorem installedLabelledRow_in {V : Set Space3} (s q p n : ℕ) :
    QuasiMeasurePreserving (fun z : (Modes p × Modes n) × Spectator s q => (z.2,z.1.2))
      (((dm p).prod (dm n)).prod (spectatorMeasure V s q))
      ((spectatorMeasure V s q).prod (dm n)) :=
  (measurePreserving_swap (μ := dm n) (ν := spectatorMeasure V s q)).quasiMeasurePreserving.comp
    (MeasureTheory.QuasiMeasurePreserving.prodMap
      (quasiMeasurePreserving_snd (μ := dm p) (ν := dm n))
      (MeasurePreserving.id (spectatorMeasure V s q)).quasiMeasurePreserving)

/-- The normalized active-leg integrand on the original spectator carrier with counting
measure on the active spins. -/
def installedLabelledRowIntegrand {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (V : Set Space3) {p n s q : ℕ} (K : Modes p → Modes n → ℂ) (v w : H.E)
    (z : (Modes p × Modes n) × Spectator s q) : ℂ :=
  K z.1.1 z.1.2 * conj (inputWave F V w (z.2,z.1.1.1) z.1.1.2) *
    inputWave F V v (z.2,z.1.2.1) z.1.2.2

private theorem sqrtFactorialRatio_pos (n m : ℕ) :
    0 < Real.sqrt (((n+m).factorial : ℝ) / m.factorial) :=
  Real.sqrt_pos_of_pos (div_pos (by exact_mod_cast Nat.factorial_pos (n+m))
    (by exact_mod_cast Nat.factorial_pos m))

set_option maxHeartbeats 1200000 in
private theorem BandKernel.installedLadder_mul_rawCoeffs {c : Constants} {j : ℕ}
    (P : BandKernel c j) {r : ℝ} (hr : r ≠ 0) (s q : ℕ) :
    let p := P.o+2
    let n := P.i+2
    let C (a : ℕ) := Real.sqrt (((s+a+q).choose (s+a)) : ℝ)
    let R (a : ℕ) := Real.sqrt (((a+(s+q)).factorial : ℝ) / (s+q).factorial)
    trialDividedLadderFactor r p n s * (C p / R p) * (C n / R n) =
      ((s+q).choose s : ℝ) / r^7 := by
  intro p n C R
  have hOut : s+(P.o+2)+q = p+(s+q) := by dsimp [p]; omega
  have hIn : s+(P.i+2)+q = n+(s+q) := by dsimp [n]; omega
  have hzOut : R p ≠ 0 := (sqrtFactorialRatio_pos p (s+q)).ne'
  have hzIn : R n ≠ 0 := (sqrtFactorialRatio_pos n (s+q)).ne'
  have h := P.slice_raw_normalization hr s q
  rw [hOut, hIn] at h
  change trialDividedLadderFactor r p n s *
    Real.sqrt (((p+(s+q)).choose (s+p)) : ℝ) *
      Real.sqrt (((n+(s+q)).choose (s+n)) : ℝ) =
    ((s+q).choose s : ℝ) * (R p * R n) / r^7 at h
  have hCp : C p = Real.sqrt (((p+(s+q)).choose (s+p)) : ℝ) := by
    unfold C
    rw [show s+p+q = p+(s+q) by omega]
  have hCn : C n = Real.sqrt (((n+(s+q)).choose (s+n)) : ℝ) := by
    unfold C
    rw [show s+n+q = n+(s+q) by omega]
  rw [← hCp, ← hCn] at h
  calc
    _ = (trialDividedLadderFactor r p n s * C p * C n) / (R p * R n) := by
      field_simp
    _ = _ := by
      rw [h]
      field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- All original endpoint restrictions and the labelled spectator count
convert to the raw row with only the seven scale divisions. The kernel
may be any integrable position coefficient carried by the active band. -/
theorem BandKernel.installedLabelledRawRow {c : Constants} {j : ℕ}
    (P : BandKernel c j) (x : Realized c) {r : ℝ} (hr : r ≠ 0) (s q : ℕ)
    (K : Modes (P.o+2) → Modes (P.i+2) → ℂ) (v w : x.H.E)
    (hSupport : ∀ a b, K a b ≠ 0 →
      a.1 ∈ trialLegSet (unitBand j) (P.o+2) ∧ b.1 ∈ trialLegSet (unitBand j) (P.i+2))
    (hInt : Integrable (installedRawRowIntegrand (m := s+q) x.F K v w)
      (((dm (P.o+2)).prod (dm (P.i+2))).prod
        ((dm (s+q)).restrict (installedSpectatorCount (unitBand j) s (s+q))))) :
    Integrable (installedLabelledRowIntegrand (s := s) (q := q) x.F (unitBand j) K v w)
      (((dm (P.o+2)).prod (dm (P.i+2))).prod (spectatorMeasure (unitBand j) s q)) ∧
    (trialDividedLadderFactor r (P.o+2) (P.i+2) s : ℂ) *
      (∫ z, installedLabelledRowIntegrand (s := s) (q := q) x.F (unitBand j) K v w z
        ∂((dm (P.o+2)).prod (dm (P.i+2))).prod (spectatorMeasure (unitBand j) s q)) =
      ((r^7 : ℝ) : ℂ)⁻¹ * ∫ z, installedRawRowIntegrand x.F K v w z
        ∂((dm (P.o+2)).prod (dm (P.i+2))).prod
          ((dm (s+q)).restrict (installedSpectatorCount (unitBand j) s (s+q))) := by
  let V := unitBand j
  let p := P.o+2
  let n := P.i+2
  let τ := spectatorMeasure V s q
  let α := (dm p).prod (dm n)
  let μ := α.prod τ
  let D := (univ : Set (Modes p × Modes n)) ×ˢ installedSpectatorCut V s q
  let f := installedLabelledRowIntegrand (s := s) (q := q) x.F V K v w
  let g (z : (Modes p × Modes n) × Spectator s q) :=
    installedRawRowIntegrand x.F K v w (z.1,installedSpectatorJoin s q z.2)
  let C (a : ℕ) := Real.sqrt (((s+a+q).choose (s+a)) : ℝ)
  let R (a : ℕ) := Real.sqrt (((a+(s+q)).factorial : ℝ) / (s+q).factorial)
  let l := trialDividedLadderFactor r p n s
  let c₀ : ℂ := ((s+q).choose s : ℂ) / ((r^7 : ℝ) : ℂ)
  have hNorm : (l : ℂ) * ((C p / R p : ℝ) : ℂ) * ((C n / R n : ℝ) : ℂ) = c₀ := by
    have hn : l * (C p / R p) * (C n / R n) = ((s+q).choose s : ℝ) / r^7 :=
      P.installedLadder_mul_rawCoeffs hr s q
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using
      congrArg (fun t : ℝ => (t : ℂ)) hn
  have hDm : MeasurableSet D := MeasurableSet.univ.prod
    (measurable_fst.snd (trialLegSet_measurable (unitBand_measurable j) s))
  have hO := (installedLabelledRow_out (V := V) s q p n).ae
    (installedModeInput_raw x.F (unitBand_measurable j) s q p w)
  have hI := (installedLabelledRow_in (V := V) s q p n).ae
    (installedModeInput_raw x.F (unitBand_measurable j) s q n v)
  have hE : (fun z => (l : ℂ) * f z) =ᵐ[μ] D.indicator (fun z => c₀ * g z) := by
    filter_upwards [hO,hI] with z ho hi
    let zo := installedSpectatorJoin s q z.2
    let o := inputWave x.F V w (z.2,z.1.1.1) z.1.1.2
    let u := inputWave x.F V v (z.2,z.1.2.1) z.1.2.2
    let wo := raw (x.F.wave (p+(s+q)) w) z.1.1 zo
    let vu := raw (x.F.wave (n+(s+q)) v) z.1.2 zo
    let k := K z.1.1 z.1.2
    change (R p : ℂ) * o = (if _ then (C p : ℂ) * wo else 0) at ho
    change (R n : ℂ) * u = (if _ then (C n : ℂ) * vu else 0) at hi
    change (l : ℂ) * (k * conj o * u) =
      D.indicator (fun z => c₀ * g z) z
    by_cases hD : z ∈ D
    · rw [indicator_of_mem hD]
      change _ = c₀ * (k * conj wo * vu)
      by_cases hK : k = 0
      · rw [hK]
        simp
      · obtain ⟨hout,hin⟩ := hSupport z.1.1 z.1.2 hK
        have hs : z.2 ∈ installedSpectatorCut V s q := hD.2
        rw [ite_eq_left ⟨hs,hout⟩] at ho
        rw [ite_eq_left ⟨hs,hin⟩] at hi
        have hro : (R p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrtFactorialRatio_pos p (s+q)).ne'
        have hri : (R n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrtFactorialRatio_pos n (s+q)).ne'
        have ho' : o = ((C p / R p : ℝ) : ℂ) * wo := by
          rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hro, mul_comm o, ho]
        have hi' : u = ((C n / R n : ℝ) : ℂ) * vu := by
          rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hri, mul_comm u, hi]
        rw [ho', hi', map_mul, Complex.conj_ofReal, ← hNorm]
        ring
    · rw [indicator_of_notMem hD]
      have hs : z.2 ∉ installedSpectatorCut V s q := fun h => hD ⟨mem_univ _,h⟩
      rw [ite_eq_right (fun h => hs h.1)] at ho
      have hro : (R p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrtFactorialRatio_pos p (s+q)).ne'
      rw [(mul_eq_zero.mp ho).resolve_left hro, map_zero, mul_zero, zero_mul, mul_zero]
  have hCount := installedRawRow_count_integral x.F (unitBand_measurable j) s q p n K v w hInt
  change (∫ z, installedRawRowIntegrand x.F K v w z
      ∂α.prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q)))) =
    ((s+q).choose s : ℂ) * ∫ z, g z ∂α.prod (τ.restrict (installedSpectatorCut V s q)) at hCount
  have hMeasure : μ.restrict D = α.prod (τ.restrict (installedSpectatorCut V s q)) := by
    rw [← prod_restrict, restrict_univ]
  have hsubset : installedSpectatorPattern V (trialAnnularPattern s q) ⊆
      installedSpectatorCount V s (s+q) := fun z hz =>
    (congrArg Finset.card hz).trans (card_trialAnnularPattern s q)
  have hJoined : Integrable g (μ.restrict D) := by
    rw [hMeasure]
    exact ((MeasurePreserving.id α).prod
      (installedSpectatorJoin_preserving (unitBand_measurable j) s q)).integrable_comp_of_integrable
      (hInt.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono_set (dm (s+q)) hsubset)))
  have hL : (l : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hp : (0 : ℝ) < ((s+p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hn : (0 : ℝ) < ((s+n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hs : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
    exact div_ne_zero (Real.sqrt_pos_of_pos (mul_pos hn hp)).ne'
      (mul_ne_zero hs (pow_ne_zero _ hr))
  have hScaled : Integrable (fun z => (l : ℂ) * f z) μ :=
    ((integrable_indicator_iff hDm).mpr (hJoined.const_mul c₀)).congr hE.symm
  refine ⟨(hScaled.const_mul (l : ℂ)⁻¹).congr (ae_of_all _ fun z => ?_), ?_⟩
  · change (l : ℂ)⁻¹ * ((l : ℂ) * f z) = f z
    rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]
  change (l : ℂ) * (∫ z, f z ∂μ) = _
  rw [← integral_const_mul, integral_congr_ae hE, integral_indicator hDm,
    hMeasure, integral_const_mul, hCount]
  unfold c₀
  ring

end QG.Scalar.Scattering.ParticleCalibration
