import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneBounded
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeRegion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

/-! Additive caps with a signed weight bounded only in the probe region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private reached_localKick_exterior_phase
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberExterior

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A local probe preserves each exterior additive spectral event. -/
theorem ProbeLocal.project {c : Constants} {f : Amp} {V : Set Space3}
    (hloc : ProbeLocal c f V) (hV : MeasurableSet V)
    {g : Space3 → ℝ} (hg : Measurable g) (hgV : ∀ k ∈ V, g k = 0)
    (t : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Function.Commute (((sharpAdditiveObservable g hg).spectral completedSectors).P J)
      ((lateShear c).W completedSectors whiteBasis (t • f)) := by
  intro x
  let E := (sharpAdditiveObservable g hg).spectral completedSectors
  let U := (lateShear c).W completedSectors whiteBasis (t • f)
  change E.P J (U x) = U (E.P J x)
  rw [← boundedInd E hJ]
  exact impulse_bounded_of_law E U
    (impulse_law_of_phase U (reached_localKick_exterior_phase completedSectors hV hg hgV U (hloc t)))
    (indBB hJ) x

private theorem shell_event_fixed_iff (O : ShellObservable ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (x : completedHilbert.E) :
    (O.spectral completedSectors).P J x = x ↔
      ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n x k ≠ 0 → O.value n k ∈ J := by
  constructor
  · intro h n
    have hWave := O.spectral_event completedSectors J hJ n x
    rw [h] at hWave
    filter_upwards [hWave] with k hk hn
    by_contra hOutside
    exact hn (hk.trans (ite_eq_right hOutside))
  · intro h
    apply completedSectors.ext
    intro n
    filter_upwards [O.spectral_event completedSectors J hJ n x, h n] with k hk hSupp
    rw [hk]
    by_cases hz : completedSectors.wave n x k = 0
    · simp only [hz, ite_self]
    · exact ite_eq_left (hSupp hz)

/-- An exterior energy slice of width b and a local generator transfer of
size 2b give a total increase of at most 3b. -/
theorem cutStone_local_transfer {c : Constants} {f : Amp} (hf : Amplitude f)
    (h1 : Amplitude (weightAmp (labelWeight 1) f)) (h0 : Amplitude (weightAmp (labelWeight 0) f))
    {g : Space3 → ℝ} (hg : Measurable g) {V : Set Space3} (hV : MeasurableSet V)
    (hloc : ProbeLocal c f V) {b : ℝ} (hb : 0 < b) (hbound : ∀ k ∈ V, |g k| ≤ b)
    {v u y : completedHilbert.E}
    (hu : Graph ((completedSectors.fock c.hbar).energy.power 1) v u)
    (hy : Graph (generators (lateShear c) completedSectors whiteBasis f).1.operator v y) {D : ℝ} :
    let E := (sharpAdditiveObservable g hg).spectral completedSectors
    E.P (Iic D) v = v → E.P (Iic (D+3*b)) y = y := by
  intro E hv
  let S := completedSectors
  let W (t : ℝ) := (lateShear c).W S whiteBasis (t • f)
  let G := (generators (lateShear c) S whiteBasis f).1
  have hs : Stone G W := (generators_spec (lateShear c) S whiteBasis hf).1
  have hgIn := hg.indicator hV
  have hgOut := hg.indicator hV.compl
  let In := sharpAdditiveObservable (V.indicator g) hgIn
  let Out := sharpAdditiveObservable (Vᶜ.indicator g) hgOut
  let Total := sharpAdditiveObservable g hg
  let J (i : ℤ) : Set ℝ := Icc ((i:ℝ)*b) (((i:ℝ)+1)*b)
  let P (i : ℤ) := (Out.spectral S).P (J i)
  have hJ (i : ℤ) : MeasurableSet (J i) := measurableSet_Icc
  have hMask (i : ℤ) (x : completedHilbert.E) (n : ℕ) :
      ∀ᵐ k ∂volume, S.wave n (P i x) k = if Out.value n k ∈ J i then S.wave n x k else 0 :=
    by
      filter_upwards [Out.spectral_event S (J i) (hJ i) n x] with k hk
      by_cases hi : Out.value n k ∈ J i
      · rw [ite_eq_left hi] at hk ⊢
        exact hk
      · rw [ite_eq_right hi] at hk ⊢
        exact hk
  have hSum {n : ℕ} (k : Shell n) : In.value n k + Out.value n k = Total.value n k := by
    change (∑ j, V.indicator g (k j)) + (∑ j, Vᶜ.indicator g (k j)) = ∑ j, g (k j)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hk : k j ∈ V <;> simp [hk]
  have hBound (k : Space3) : |V.indicator g k| ≤ b := by
    by_cases hk : k ∈ V
    · rw [indicator_of_mem hk]
      exact hbound k hk
    · rw [indicator_of_notMem hk, abs_zero]
      exact hb.le
  have hFree (i : ℤ) : Graph ((S.fock c.hbar).energy.power 1) (P i v) (P i u) := by
    apply (S.energy_graph (powerMeas 1) _ _).mpr
    intro n
    filter_upwards [(S.energy_graph (powerMeas 1) v u).mp hu n, hMask i u n, hMask i v n]
      with k hk hU hV'
    rw [hU, hV', hk]
    by_cases hi : Out.value n k ∈ J i <;> simp [hi]
  have hGen (i : ℤ) : Graph G.operator (P i v) (P i y) := by
    have hComm (t : ℝ) : P i (W t v) = W t (P i v) :=
      hloc.project hV hgOut (fun k hk => indicator_of_notMem (notMem_compl_iff.mpr hk) g)
        t (hJ i) v
    apply (hs.2 _ _).mp
    have h := ((P i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hs.2 v y).mpr hy)
    change HasDerivAt (fun t => P i (W t v)) (P i (Complex.I • y)) 0 at h
    simpa only [hComm, map_smul] using h
  have hInput (i : ℤ) : (In.spectral S).P (Iic (D-(i:ℝ)*b)) (P i v) = P i v := by
    apply (shell_event_fixed_iff In measurableSet_Iic (P i v)).mpr
    intro n
    filter_upwards [(shell_event_fixed_iff Total measurableSet_Iic v).mp hv n, hMask i v n]
      with k hk hSlice hNZ
    have hi : Out.value n k ∈ J i := by
      by_contra hOutside
      exact hNZ (hSlice.trans (ite_eq_right hOutside))
    have hvNZ : S.wave n v k ≠ 0 := fun hz => hNZ (hSlice.trans ((ite_eq_left hi).trans hz))
    have hUpper : Total.value n k ≤ D := hk hvNZ
    have hLower : (i:ℝ)*b ≤ Out.value n k := hi.1
    change In.value n k ≤ D-(i:ℝ)*b
    linarith only [hUpper, hLower, hSum k]
  have hOutput (i : ℤ) : (In.spectral S).P (Iic (D-(i:ℝ)*b+2*b)) (P i y) = P i y :=
    cutStone_bounded_transfer S (lateShear c) whiteBasis hf h1 h0 hgIn hb.le hBound
      (hFree i) (hGen i) (hInput i)
  apply (shell_event_fixed_iff Total measurableSet_Iic y).mpr
  intro n
  filter_upwards [ae_all_iff.mpr (fun i : ℤ =>
      (shell_event_fixed_iff In measurableSet_Iic (P i y)).mp (hOutput i) n),
    ae_all_iff.mpr (fun i : ℤ => hMask i y n)] with k hk hSlices hNZ
  let i : ℤ := ⌊Out.value n k / b⌋
  have hi : Out.value n k ∈ J i :=
    ⟨(le_div_iff₀ hb).mp (Int.floor_le _), ((div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)).le⟩
  have hSlice := (hSlices i).trans (ite_eq_left hi)
  have hyNZ : S.wave n (P i y) k ≠ 0 := fun hz => hNZ (hSlice.symm.trans hz)
  have hUpper : In.value n k ≤ D-(i:ℝ)*b+2*b := hk i hyNZ
  have hOut : Out.value n k ≤ ((i:ℝ)+1)*b := hi.2
  change Total.value n k ≤ D+3*b
  linarith only [hUpper, hOut, hSum k]

end QG.Scalar.Dynamics.Radiation
