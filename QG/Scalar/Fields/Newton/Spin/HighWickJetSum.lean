import QG.Scalar.Fields.Newton.Readings.HighSecondAlgebra
import QG.Scalar.Fields.Newton.Spin.HighWickJet
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList

/-! Sums of the moving physical Wick polynomials on the common energy projection. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem high_wick_band_add {H : Hilbert} {S : Sectors H} {c : Constants} {q : ℕ}
    {d e C D : ℝ} {A B : ℝ → Module.End ℂ (movingEnergyCore (S.jointEnergy c.hbar 1))}
    (hA : HighSpinBand S c q d C A) (hB : HighSpinBand S c q e D B) :
    HighSpinBand S c q (max d e) (C+D) (fun s => A s+B s) := by
  constructor
  · intro v
    simp only [LinearMap.add_apply, Submodule.coe_add]
    exact (hA.continuous v).fun_add (hB.continuous v)
  · intro s v w
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right,
      hA.symmetric s v w, hB.symmetric s v w]
  · intro s G hG b hb v hv
    obtain ⟨hPA, hNA⟩ := hA.cap s G hG b hb v hv
    obtain ⟨hPB, hNB⟩ := hB.cap s G hG b hb v hv
    have hA' := high_cap_mono (add_le_add_right (le_max_left d e) b) hPA
    have hB' := high_cap_mono (add_le_add_right (le_max_right d e) b) hPB
    simp only [LinearMap.add_apply, Submodule.coe_add]
    exact ⟨by rw [map_add, hA', hB'], (norm_add_le _ _).trans
      ((add_le_add hNA hNB).trans_eq (by ring))⟩

namespace HighWickJet

variable {c : Constants} {j : ℕ} {a : ℝ}
    {T U : ∀ r : ℝ, 1 ≤ r → Op completedHilbert}
    {t u : {f : Amp // Amplitude f} → ℂ}

local notation "Joint" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore Joint)

/-- Add two compressed physical jets with a common transfer width and the
sum of their prices at each label order. -/
theorem add (hT : HighWickJet c j a T t) (hU : HighWickJet c j a U u) :
    HighWickJet c j a (fun r hr => T r hr + U r hr) (fun f => t f + u f) := by
  obtain ⟨d, hd, C, hC, N, hT⟩ := hT
  obtain ⟨e, _, D, hD, M, hU⟩ := hU
  refine ⟨max d e, hd.trans (le_max_left _ _), fun p => C p+D p,
    fun p => add_nonneg (hC p) (hD p), max N M, ?_⟩
  intro L r hL hr hLR hRL P
  obtain ⟨Z, hZ, hTZ, hCurveZ⟩ := hT hL hr hLR hRL
  obtain ⟨W, hW, hUW, hCurveW⟩ := hU hL hr hLR hRL
  let dilation := completedSectors.scaling r
  have hOperator : P * carry dilation (T r hr + U r hr) * P =
      P * carry dilation (T r hr) * P + P * carry dilation (U r hr) * P := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, carryApply, add_apply, map_add]
  have hScalar : newtonShellValue (fun g => t g + u g) L r =
      newtonShellValue t L r + newtonShellValue u L r := by
    funext g
    by_cases hg : Amplitude (newtonShellLabel g L r) <;>
      simp [newtonShellValue, hg, Complex.add_re]
  refine ⟨Z+W, (norm_add_le _ _).trans (add_le_add hZ hW), ?_, ?_⟩
  · change P * carry dilation (T r hr + U r hr) * P = P * (Z+W) * P
    rw [hOperator, hTZ, hUW, mul_add, add_mul]
  · intro f hf hfW hfCont hfE hfBudget
    obtain ⟨A, hA, hVarA, hSecondA, hZeroA, hAt⟩ := hCurveZ hf hfW hfCont hfE hfBudget
    obtain ⟨B, hB, hVarB, hSecondB, hZeroB, hBt⟩ := hCurveW hf hfW hfCont hfE hfBudget
    let z := ((L⁻¹:ℝ):ℂ)
    have hPad (n : ℕ) (hn : n ≤ max N M) (F : ℕ → EndJ) (hZero : ∀ q > n, F q = 0) :
        (∑ q ∈ Finset.range (n+1), z^q • F q) =
          ∑ q ∈ Finset.range (max N M+1), z^q • F q := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro q _ hq
      have hqn : n < q := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hq
      rw [hZero q hqn, smul_zero]
    refine ⟨fun q s => A q s+B q s, fun q => high_wick_band_add (hA q) (hB q),
      fun I => (hVarA I).add (hVarB I), ?_, ?_, ?_⟩
    · rw [hScalar]
      exact fun s => (hSecondA s).add (hSecondB s)
    · intro q hq s
      change A q s+B q s = 0
      rw [hZeroA q ((le_max_left N M).trans_lt hq) s,
        hZeroB q ((le_max_right N M).trans_lt hq) s, add_zero]
    · intro s b V
      obtain ⟨hValueA, hA₀, ⟨g, hg, hgPrice⟩, hActionA⟩ := hAt s
      obtain ⟨hValueB, hB₀, ⟨k, hk, hkPrice⟩, hActionB⟩ := hBt s
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [b]
        rw [hScalar, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add hValueA hValueB)
      · dsimp only [b]
        rw [hA₀, hB₀, hScalar, Pi.add_apply, Complex.ofReal_add, add_smul]
      · refine ⟨g+k, ?_, ?_⟩
        · dsimp only [b]
          rw [hScalar]
          exact hg.add hk
        · intro p
          rw [weighted_amp_add]
          exact (normAmp_add_bound (hg.weighted p) (hk.weighted p)).trans
            (add_le_add (hgPrice p) (hkPrice p))
      · intro v
        have hPolynomial :
            (∑ q ∈ Finset.range (max N M+1), z^q • (A q s+B q s)) =
              (∑ q ∈ Finset.range (N+1), z^q • A q s) +
              (∑ q ∈ Finset.range (M+1), z^q • B q s) := by
          simp only [smul_add, Finset.sum_add_distrib]
          rw [← hPad N (le_max_left N M) (fun q => A q s) (fun q hq => hZeroA q hq s),
            ← hPad M (le_max_right N M) (fun q => B q s) (fun q hq => hZeroB q hq s)]
        change P ((Z+W) (V v.val)) =
          P (V ((∑ q ∈ Finset.range (max N M+1), z^q • (A q s+B q s)) v).val)
        rw [hPolynomial]
        simp only [add_apply, LinearMap.add_apply, Submodule.coe_add, map_add]
        rw [hActionA v, hActionB v]

/-- Sum a list of physical Wick terms at the same two scales. -/
theorem sum {ι : Type} (l : List ι) (F : ι → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (g : ι → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ i ∈ l, HighWickJet c j a (F i) (g i)) :
    HighWickJet c j a (fun r hr => (l.map fun i => F i r hr).sum)
      (fun f => (l.map fun i => g i f).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine ⟨1, le_rfl, fun _ => 0, fun _ => le_rfl, 0, ?_⟩
    intro L r hL hr hLR hRL P
    have hScalar : newtonShellValue (fun _ => 0) L r = (fun _ => 0) := by
      funext g
      by_cases hg : Amplitude (newtonShellLabel g L r) <;> simp [newtonShellValue, hg]
    refine ⟨0, by simp, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      simp only [mul_apply_eq_comp, carryApply, zero_apply, map_zero]
    · intro f hf hfW hfCont hfE hfBudget
      refine ⟨fun _ _ => 0, ?_, HighVariation.zero c, ?_, fun _ _ _ => rfl, ?_⟩
      · intro q
        constructor
        · intro v
          simp only [LinearMap.zero_apply, Submodule.coe_zero]
          exact continuous_const
        · intro s v w
          simp
        · intro s G hG b hb v hv
          simp
      · rw [hScalar]
        exact fun s => HighSecond.const c (f s) 0
      · intro s b V
        refine ⟨?_, ?_, ⟨0, ?_, ?_⟩, ?_⟩
        · simp [b, hScalar]
        · simp [b, hScalar]
        · simpa only [b, hScalar] using NewtonJetLine.const (J := Joint) completedSectors (f s) 0
        · intro p
          have hWeight : weightAmp (labelWeight p) (0:Amp) = 0 := funext fun _ => smul_zero _
          rw [hWeight, normAmp_zero]
        · intro v
          simp only [zero_apply, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply,
            Submodule.coe_zero, map_zero]
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

end HighWickJet

/-- Collect all polarization jets of the physical Taylor list. -/
theorem high_wick_polarizations {c : Constants} {j : ℕ} {a : ℝ}
    (T : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n), HighWickJet c j a (T ε A) (t ε A))
    (ps : List TrialRealTaylorTerm) :
    HighWickJet c j a
      (fun r hr => (ps.flatMap fun p => p.polarization.map fun e => T e.1 e.2 r hr).sum)
      (fun f => (ps.map fun p => (p.polarization.map fun e => t e.1 e.2 f).sum).sum) := by
  induction ps with
  | nil =>
    simpa only [List.flatMap_nil, List.map_nil, List.sum_nil] using
      HighWickJet.sum (c := c) (j := j) (a := a) ([] : List Unit)
        (fun _ _ _ => 0) (fun _ _ => 0) (fun _ hi => (List.not_mem_nil hi).elim)
  | cons p ps ih =>
    have hp := HighWickJet.sum (c := c) (j := j) (a := a) p.polarization
      (fun e => T e.1 e.2) (fun e => t e.1 e.2) (fun e _ => h e.1 e.2)
    simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons]
    exact hp.add ih

end QG.Scalar.Fields
