import QG.Canonical.StationFlags
import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Measurements.Stations.Pulses.StationMomentLocal
import QG.Spectral.Compact

/-! The ordinary vacuum lies in the zero column of a complex oscillator frame. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open QG.Recognition QG.Spectral QG.Scalar.Fields

set_option autoImplicit false

theorem stationMomentVacuum {c : Constants} {x : Realized c}
    (w : Field x) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    {ι : Type} [Fintype ι] (f : AxisIndex ι → Amp) (hf : ∀ i, Amplitude (f i))
    (hI : ∀ i, f (i,true) = Complex.I • f (i,false))
    (T : Columns x.H (ι → ℕ))
    (h : ∀ i s n (v : T.rem.E),
      Graph (w.freeΦ (Real.sqrt 2 • f (i,s))).operator (T.V n v)
        (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v)) :
    ∃ v : T.rem.E, T.V 0 v = S.vac ∧ ‖v‖ = 1 := by
  let g (i : ι) (s : Bool) := Real.sqrt 2 • f (i,s)
  have hgI (i : ι) : g i true = Complex.I • g i false := by
    dsimp only [g]
    rw [hI i, smul_comm]
  have hvac (i : ι) (s : Bool) : ∃ y, Graph (w.freeΦ (g i s)).operator S.vac y ∧
      ∀ {b : Amp}, Amplitude b → ⟪S.expVec b,y⟫_ℂ = -Complex.I * pairAmp b (g i s) := by
    have hg : Amplitude (g i s) := amplitude_smul (Real.sqrt 2 : ℂ) (hf (i,s))
    have hstone := w.ordinary (g i s) hg
    rw [hS] at hstone
    exact ordinary_vacuum_graph S hg hstone
  have hraise (i : ι) (n : ι → ℕ) (v : T.rem.E) :
      ⟪T.V (changeNumber n i (n i+1)) v,S.vac⟫_ℂ = 0 := by
    obtain ⟨yq, hq, hqSymbol⟩ := hvac i false
    obtain ⟨yp, hp, hpSymbol⟩ := hvac i true
    have hy : yp = Complex.I • yq := by
      apply eqByTotal S.total
      intro b
      rw [hpSymbol b.property, inner_smul_right, hqSymbol b.property, hgI i, pair_smul_right]
      ring
    let up := T.V (changeNumber n i (n i+1)) v
    let down := T.V (changeNumber n i (n i-1)) v
    have hqPair := symmetricPair (realSymmetric (w.freeΦ (g i false)) measurable_id)
      (h i false n v) hq
    have hpPair := symmetricPair (realSymmetric (w.freeΦ (g i true)) measurable_id)
      (h i true n v) hp
    have he : ⟪stationMomentStep true (n i) true • up +
        stationMomentStep true (n i) false • down,S.vac⟫_ℂ =
        Complex.I * ⟪stationMomentStep false (n i) true • up +
          stationMomentStep false (n i) false • down,S.vac⟫_ℂ := by
      rw [hpPair, hy, inner_smul_right, hqPair]
    simp only [stationMomentStep, Bool.false_eq_true, ite_false, ite_true, one_mul,
      inner_add_left, inner_smul_left, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal] at he
    have hzero : (2*Complex.I * (Real.sqrt ((n i:ℝ)+1):ℂ)) * ⟪up,S.vac⟫_ℂ = 0 := by
      linear_combination -he
    exact (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'))
  have hpositive (n : ι → ℕ) (hn : n ≠ 0) (v : T.rem.E) :
      ⟪T.V n v,S.vac⟫_ℂ = 0 := by
    have hex : ∃ i, 0 < n i := by
      by_contra! hzero
      exact hn (funext fun i => Nat.eq_zero_of_le_zero (hzero i))
    obtain ⟨i,hi⟩ := hex
    let m := changeNumber n i (n i-1)
    have hm : changeNumber m i (m i+1) = n := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [m, changeNumber, Nat.sub_add_cancel hi]
      · simp [m, changeNumber, hj]
    simpa only [hm] using hraise i m v
  let U := (T.V 0).toContinuousLinearMap
  let v := U.adjoint S.vac
  have htotal : Total (fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) := by
    apply (totalSpan _).mpr
    apply T.total.mono
    apply Submodule.span_mono
    intro u hu
    obtain ⟨n,z,rfl⟩ := Set.mem_iUnion.mp hu
    exact ⟨(n,z), rfl⟩
  have hv : T.V 0 v = S.vac := by
    apply eqByTotal htotal
    rintro ⟨n,z⟩
    change ⟪T.V n z,T.V 0 v⟫_ℂ = ⟪T.V n z,S.vac⟫_ℂ
    by_cases hn : n = 0
    · subst n
      rw [(T.V 0).inner_map_map]
      exact U.adjoint_inner_right z S.vac
    · rw [T.orthogonal n 0 hn, hpositive n hn]
  exact ⟨v, hv, by rw [← (T.V 0).norm_map v, hv, S.vac_norm]⟩

end QG.Scalar.Measurements.Stations
