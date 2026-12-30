import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickTransfer
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Operators.CutGraph
import QG.Boson.Removal.Quadratic

/-! Bounded additive shell weights through the normal forms of the cut Stone generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Boson.Removal QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private spin spinDifference spinDifference_sum from QG.Boson.Removal.Quadratic

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem raw_additive_support {H : Hilbert} (S : Sectors H)
    {g : Space3 → ℝ} (hg : Measurable g) {A : Set ℝ} (hA : MeasurableSet A)
    (v : H.E) {d n : ℕ} :
    ∀ᵐ p ∂(dm d).prod (dm n), (∑ i, g ((join p.1 p.2).1 i)) ∉ A →
      raw (S.wave (d+n) (((sharpAdditiveObservable g hg).spectral S).P A v)) p.1 p.2 = 0 := by
  have hWave := (sharpAdditiveObservable g hg).spectral_event S A hA (d+n) v
  filter_upwards [ae_join (d := d) (n := n) hWave] with p hp hOutside
  have hOut : (sharpAdditiveObservable g hg).value (d+n) (join p.1 p.2).1 ∉ A := hOutside
  rw [raw, hp]
  simp [hOut]

private theorem joined_additive (g : Space3 → ℝ) {d n : ℕ} (a : Modes d) (x : Modes n) :
    (∑ i, g ((join a x).1 i)) = (∑ i, g (a.1 i)) + ∑ i, g (x.1 i) := by
  simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The surviving legs cancel when comparing the two additive cutoffs. -/
private theorem normal_zero_above_additive {H : Hilbert} (S : Sectors H)
    {g : Space3 → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ k, |g k| ≤ b)
    {d e : ℕ} (hde : d+e ≤ 2) (K : Modes d × Modes e → ℂ)
    {D : ℝ} {v : H.E} (hv : ((sharpAdditiveObservable g hg).spectral S).P (Iic D) v = v)
    (w : H.E) :
    normal S K (((sharpAdditiveObservable g hg).spectral S).P (Ioi (D+2*b)) w) v = 0 := by
  have hUpper {n : ℕ} (k : Shell n) : (∑ i, g (k i)) ≤ (n : ℝ)*b := calc
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => (abs_le.mp (hbound (k i))).2
    _ = _ := by simp [nsmul_eq_mul]
  have hLower {n : ℕ} (k : Shell n) : -(n : ℝ)*b ≤ ∑ i, g (k i) := calc
    _ = ∑ _ : Fin n, -b := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => (abs_le.mp (hbound (k i))).1
  have hDegree : (d : ℝ)+(e : ℝ) ≤ 2 := by exact_mod_cast hde
  have hShift := mul_le_mul_of_nonneg_right hDegree hb
  unfold normal
  refine (tsum_congr fun n => ?_).trans (tsum_zero : (∑' _ : ℕ, (0 : ℂ)) = 0)
  rw [← integral_zero]
  apply integral_congr_ae
  have hLeft := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_additive_support S hg (measurableSet_Ioi (a := D+2*b)) w (d := d) (n := n))
  have hRight := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_additive_support S hg (measurableSet_Iic (a := D)) v (d := e) (n := n))
  rw [hv] at hRight
  filter_upwards [hLeft, hRight] with p hl hr
  by_cases hCap : (∑ i, g ((join p.1.2 p.2).1 i)) ∈ Iic D
  · have hOutside : (∑ i, g ((join p.1.1 p.2).1 i)) ∉ Ioi (D+2*b) := by
      rw [mem_Ioi, not_lt, joined_additive]
      rw [mem_Iic, joined_additive] at hCap
      nlinarith only [hCap, hUpper p.1.1.1, hLower p.1.2.1, hShift]
    simp [entry, hl hOutside]
  · simp [entry, hr hCap]

private def CappedSymbol {H : Hilbert} (S : Sectors H) (E : Spectrum H) (b : ℝ)
    (G : Op H) (F : realFrameSpace → realFrameSpace → ℂ) : Prop :=
  ∃ T : Op H,
    (∀ (u v : realFrameSpace) (w : H.E), G w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u), T w⟫_ℂ =
        F u v * Complex.exp (pairAmp (configuration u) (configuration v))) ∧
    ∀ {D : ℝ} {w : H.E}, E.P (Iic D) (G w) = G w → E.P (Iic (D+b)) (T w) = T w

private theorem CappedSymbol.add {H : Hilbert} {S : Sectors H} {E : Spectrum H} {b : ℝ}
    {G : Op H} {F F' : realFrameSpace → realFrameSpace → ℂ}
    (h : CappedSymbol S E b G F) (h' : CappedSymbol S E b G F') :
    CappedSymbol S E b G (fun u v => F u v+F' u v) := by
  obtain ⟨T, hT, hCap⟩ := h
  obtain ⟨T', hT', hCap'⟩ := h'
  refine ⟨T+T', ?_, ?_⟩
  · intro u v w hw
    rw [add_apply, inner_add_right, hT u v w hw, hT' u v w hw, add_mul]
  · intro D w hw
    simp only [add_apply, map_add, hCap hw, hCap' hw]

private theorem CappedSymbol.smul {H : Hilbert} {S : Sectors H} {E : Spectrum H} {b : ℝ}
    {G : Op H} {F : realFrameSpace → realFrameSpace → ℂ}
    (h : CappedSymbol S E b G F) (a : ℂ) :
    CappedSymbol S E b G (fun u v => a*F u v) := by
  obtain ⟨T, hT, hCap⟩ := h
  refine ⟨a • T, ?_, ?_⟩
  · intro u v w hw
    rw [smul_apply, inner_smul_right, hT u v w hw, mul_assoc]
  · intro D w hw
    simp only [smul_apply, map_smul, hCap hw]

private theorem CappedSymbol.sum {H : Hilbert} {S : Sectors H} {E : Spectrum H} {b : ℝ}
    {G : Op H} {ι : Type*} [Fintype ι] {F : ι → realFrameSpace → realFrameSpace → ℂ}
    (h : ∀ i, CappedSymbol S E b G (F i)) :
    CappedSymbol S E b G (fun u v => ∑ i, F i u v) := by
  classical
  choose T hT hCap using h
  refine ⟨∑ i, T i, ?_, ?_⟩
  · intro u v w hw
    simp only [sum_apply, inner_sum, hT _ u v w hw, Finset.sum_mul]
  · intro D w hw
    simp only [sum_apply, map_sum, hCap _ hw]

private theorem CappedSymbol.congr {H : Hilbert} {S : Sectors H} {E : Spectrum H} {b : ℝ}
    {G : Op H} {F F' : realFrameSpace → realFrameSpace → ℂ}
    (h : CappedSymbol S E b G F) (he : ∀ u v, F u v = F' u v) :
    CappedSymbol S E b G F' :=
  (funext fun u => funext (he u)) ▸ h

private theorem cappedSymbol_kernel {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Space3 → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ k, |g k| ≤ b)
    {d e : ℕ} (hde : d+e ≤ 2) (K : Modes d × Modes e → ℂ)
    (hK : MemLp K 2 ((dm d).prod (dm e))) (hWeight : MemLp (costly 1 K) 2 ((dm d).prod (dm e))) :
    CappedSymbol S ((sharpAdditiveObservable g hg).spectral S) (2*b)
      (graphInverse (S.fock h).energy 1) (fun u v => symbol K (configuration u) (configuration v)) := by
  let E := (sharpAdditiveObservable g hg).spectral S
  let A := (S.fock h).energy
  let G := graphInverse A
  have hA := S.energyScale hh
  obtain ⟨s, hs, hWaves⟩ := hA.inverse
  obtain ⟨_, _, hNormal⟩ := normal_bounds S hh hs G (graphInverse_self hA.nonnegative) hWaves 0
  obtain ⟨T, _, _, _, _, _, hPair, _, _⟩ := hNormal hde K hWeight
  refine ⟨T, ?_, ?_⟩
  · intro u v w hw
    rw [hPair, hw, normal_coherent S hK (config_valid u) (config_valid v)]
    rfl
  · intro D w hw
    have hHigh : E.P (Ioi (D+2*b)) (T w) = 0 := by
      apply ext_inner_left ℂ
      intro u
      let P := E.P (Ioi (D+2*b))
      have hMove := ContinuousLinearMap.adjoint_inner_left P (T w) u
      rw [(E.symm _ measurableSet_Ioi).adjoint_eq] at hMove
      change ⟪u, P (T w)⟫_ℂ = ⟪u, (0 : H.E)⟫_ℂ
      rw [inner_zero_right, ← hMove, hPair]
      exact normal_zero_above_additive S hg hb hbound hde K hw u
    have hCompl := outer_projection_compl E (measurableSet_Iic (a := D+2*b)) (T w)
    rw [compl_Iic, hHigh, add_zero] at hCompl
    exact hCompl

private theorem cutStone_capped_symbol {H : Hilbert} {c : Constants} (S : Sectors H) (A : Shear c)
    {f : Amp} (hf : Amplitude f) (h1 : Amplitude (weightAmp (labelWeight 1) f))
    (h0 : Amplitude (weightAmp (labelWeight 0) f))
    {g : Space3 → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ k, |g k| ≤ b) :
    CappedSymbol S ((sharpAdditiveObservable g hg).spectral S) (2*b)
      (graphInverse (S.fock c.hbar).energy 1) (A.symbol f) := by
  let E := (sharpAdditiveObservable g hg).spectral S
  let G := graphInverse (S.fock c.hbar).energy 1
  have hKernel {d e : ℕ} (hde : d+e ≤ 2) (K : Modes d × Modes e → ℂ)
      (hK : MemLp K 2 ((dm d).prod (dm e))) (hWeight : MemLp (costly 1 K) 2 ((dm d).prod (dm e))) :
      CappedSymbol S E (2*b) G (fun u v => symbol K (configuration u) (configuration v)) :=
    cappedSymbol_kernel S c.quantum hg hb hbound hde K hK hWeight
  obtain ⟨_, _, hLin⟩ := linear_symbols 1
  obtain ⟨K10, K01, h10, h01, hLinEval⟩ := hLin f hf h1
  have hCreate := hKernel (by decide : 1+0 ≤ 2) K10 h10.1 h10.2.1
  have hAnnihilate := hKernel (by decide : 0+1 ≤ 2) K01 h01.1 h01.2.1
  obtain ⟨_, _, hSpin⟩ := spin_pair_symbols 1 A.C A.pos
  have hEach (i : Spins 3) : CappedSymbol S E (2*b) G (spinDifference A f i) := by
    obtain ⟨K20, K11, K02, h20, h11, h02, hEval⟩ :=
      hSpin A.cut.first _ (A.measurable i) (fun k j => A.bound k i j) f hf h0 (i 0) (i 1) (i 2)
    have hPair := hKernel (by decide : 2+0 ≤ 2) K20 h20.1 h20.2.1
    have hMixed := hKernel (by decide : 1+1 ≤ 2) K11 h11.1 h11.2.1
    have hPair' := hKernel (by decide : 0+2 ≤ 2) K02 h02.1 h02.2.1
    refine ((hPair.add (hMixed.smul (-2))).add hPair').congr ?_
    intro u v
    obtain ⟨hLeft, hBoth, hRight⟩ := hEval u v
    rw [hLeft, hBoth, hRight]
    rfl
  have hQuad := (CappedSymbol.sum hEach).smul (3 / (c.hbar : ℂ))
  refine (((hCreate.smul (-Complex.I)).add (hAnnihilate.smul Complex.I)).add hQuad).congr ?_
  intro u v
  obtain ⟨hLeft, hRight⟩ := hLinEval _ _ (config_valid u) (config_valid v)
  rw [hLeft, hRight, spinDifference_sum, Shear.symbol]
  ring

/-- An additive observable with one-leg absolute bound `b` can gain at
most `2*b` in the cut Stone generator on the order-one energy graph. -/
theorem cutStone_bounded_transfer {H : Hilbert} {c : Constants} (S : Sectors H)
    (A : Shear c) (B : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (h1 : Amplitude (weightAmp (labelWeight 1) f)) (h0 : Amplitude (weightAmp (labelWeight 0) f))
    {g : Space3 → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ k, |g k| ≤ b)
    {v u y : H.E} (hu : Graph ((S.fock c.hbar).energy.power 1) v u)
    (hy : Graph (generators A S B f).1.operator v y) {D : ℝ} :
    let E := (sharpAdditiveObservable g hg).spectral S
    E.P (Iic D) v = v → E.P (Iic (D+2*b)) y = y := by
  intro E hv
  let F := (S.fock c.hbar).energy
  have hEnergy := S.energyScale c.quantum
  obtain ⟨T, hT, hCap⟩ := cutStone_capped_symbol S A hf h1 h0 hg hb hbound
  obtain ⟨s, hs, hWaves⟩ := hEnergy.inverse
  obtain ⟨_, _, _, _, hSymbol⟩ :=
    A.realizes_symbol S hs (graphInverse F) (graphInverse_self hEnergy.nonnegative) hWaves 0
  have hStone := cut_graph A S B hf (generators_spec A S B hf).1
  obtain ⟨U, _, _, _, _, _, hU, _, _⟩ :=
    extend_realization c.quantum hEnergy.nonnegative (hEnergy.core zero_le_one)
      (hSymbol f hf h1 h0) hStone
  have hEq : T = U := by
    apply coherent_ext c.quantum hEnergy.nonnegative (hEnergy.core zero_le_one)
    intro a a' w hw
    obtain ⟨d, hd, hPair⟩ := hStone a'
    have hUnique := graphUnique (hU w) (hw.symm ▸ hd)
    rw [hT a a' w hw, hUnique, hPair a]
  have hInv : v = graphInverse F 1 u :=
    (graphInverse_iff hEnergy.nonnegative 1 v u).mp (by simpa only [Nat.cast_one] using hu)
  have hY : y = U u := graphUnique hy (hInv.symm ▸ hU u)
  rw [hY, ← hEq]
  exact hCap (hInv ▸ hv)

end QG.Scalar.Dynamics.Radiation
