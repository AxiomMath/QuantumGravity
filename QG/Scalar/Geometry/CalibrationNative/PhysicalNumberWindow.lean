import QG.Canonical.BlackHoles.MassClock
import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairOperator
import QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QG.Scalar.Fields.Operators.PlateauFit

/-! Number-window estimates on the original displaced Fock carrier. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.PhysicalNumberWindow

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open NativeFractionPairOperator NativeCountLaw
open QG.Canonical.BH (native)
open QG.Canonical.BH.FractionSymbol (nativeVector)

set_option maxHeartbeats 1400000

variable {H : Hilbert} {hbar : ℝ}

private theorem number_transport (F : Fock H hbar) :
    Transported ((NativeAntiWickOperator.sectors F).fock hbar).number F.number
      (LinearIsometryEquiv.refl ℂ H.E) := by
  let S := NativeAntiWickOperator.sectors F
  intro B hB v
  apply S.ext
  intro n
  filter_upwards [(S.fock hbar).count B hB n v, F.count B hB n v] with k h₁ h₂
  exact h₁.trans h₂.symm

private theorem number_bounded_wave (F : Fock H hbar) {b : ℝ → ℂ} (hb : IsBoundedBorel b)
    (n : ℕ) (v : H.E) :
    F.wave n (F.number.bounded b v) =ᵐ[volume] fun k => b n • F.wave n v k := by
  let S := NativeAntiWickOperator.sectors F
  have he := transportBounded (number_transport F) hb v
  change ((S.fock hbar).number.bounded b v) = F.number.bounded b v at he
  rw [← he]
  exact ShellObservable.number.spectral_bounded S hb n v

private def dampSymbol (q : ℝ) (x : ℝ) : ℂ := (q ^ max x 0 : ℝ)

private theorem dampSymbol_bb {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    IsBoundedBorel (dampSymbol q) := by
  refine ⟨?_, 1, fun x => ?_⟩
  · unfold dampSymbol
    exact ((Real.continuous_const_rpow hq.ne').comp (continuous_id.max continuous_const)).measurable.complex_ofReal
  · unfold dampSymbol
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
    exact Real.rpow_le_one hq.le hq₁ (le_max_right _ _)

/-- A bounded number multiplier on the original Fock space. -/
def damp (F : Fock H hbar) (q : ℝ) : Op H := F.number.bounded (dampSymbol q)

private theorem damp_norm (F : Fock H hbar) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ‖damp F q‖ ≤ 1 := by
  refine boundedNorm _ (dampSymbol_bb hq hq₁) zero_le_one fun x => ?_
  unfold dampSymbol
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  exact Real.rpow_le_one hq.le hq₁ (le_max_right _ _)

private theorem damp_coherent (F : Fock H hbar) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {g : Amp} (hg : Amplitude g) :
    damp F q (F.expVec g) = F.expVec ((q : ℂ) • g) := by
  let S := NativeAntiWickOperator.sectors F
  apply S.ext
  intro n
  filter_upwards [number_bounded_wave F (dampSymbol_bb hq hq₁) n (F.expVec g),
    F.exponential g hg n, F.exponential ((q : ℂ) • g) (amplitude_smul _ hg) n] with k h₁ h₂ h₃
  change F.wave n (damp F q (F.expVec g)) k = F.wave n (F.expVec ((q : ℂ) • g)) k
  rw [damp, h₁, h₂, h₃]
  funext i
  simp only [dampSymbol, max_eq_left (Nat.cast_nonneg n), Real.rpow_natCast, Complex.ofReal_pow,
    Pi.smul_apply, smul_eq_mul, exponentialSector, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_div_assoc]

/-- Exact number damping across a displacement. The equality is proved on
the original total coherent family and then extended as a bounded identity. -/
theorem damp_displacement (F : Fock H hbar) {f : Amp} (hf : Amplitude f)
    {a q α β : ℝ} (ha : 1 ≤ a) (hq : 0 < q) (haq : a*q ≤ 1)
    (hα : α + (a*q)*β = a) (hβ : β + (a*q)*α = q) (v : H.E) :
    let κ := (α^2 + β^2 + 2*(a*q)*α*β - 1)/2
    F.D f (damp F q v) =
      (Real.exp (κ * (normAmp f)^2) : ℂ) •
        damp F a⁻¹ (F.D ((α : ℂ) • f) (damp F (a*q) (F.D ((β : ℂ) • f) v))) := by
  let κ := (α^2 + β^2 + 2*(a*q)*α*β - 1)/2
  let U (g : Amp) : Op H := (F.D g).toContinuousLinearEquiv.toContinuousLinearMap
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hq₁ : q ≤ 1 := (le_mul_of_one_le_left hq.le ha).trans haq
  have haq₀ : 0 < a*q := mul_pos ha₀ hq
  have hInv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have heq : U f * damp F q =
      ((Real.exp (κ * (normAmp f)^2) : ℝ) : ℂ) •
        (damp F a⁻¹ * U ((α : ℂ) • f) * damp F (a*q) * U ((β : ℂ) • f)) := by
    let e := fun g : {g : Amp // Amplitude g} => F.expVec g.1
    have hTotal : Total e := by
      apply (totalSpan e).mpr
      rw [show Set.range e = F.expVec '' {f | Amplitude f} by
        ext z
        exact ⟨fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩]
      exact F.total
    apply onTotal hTotal
    intro g
    let z : Amp := g.1
    have hz : Amplitude z := g.2
    let αf : Amp := (α : ℂ) • f
    let βf : Amp := (β : ℂ) • f
    let w : Amp := ((a*q : ℝ) : ℂ) • (βf + z)
    have hαf : Amplitude αf := amplitude_smul _ hf
    have hβf : Amplitude βf := amplitude_smul _ hf
    have hw : Amplitude w := amplitude_smul _ (amplitude_add hβf hz)
    change F.D f (damp F q (F.expVec z)) =
      (Real.exp (κ * (normAmp f)^2) : ℂ) •
        damp F a⁻¹ (F.D αf (damp F (a*q) (F.D βf (F.expVec z))))
    rw [damp_coherent F hq hq₁ hz, F.ordinary _ _ hf (amplitude_smul _ hz),
      F.ordinary _ _ hβf hz, map_smul, damp_coherent F haq₀ haq (amplitude_add hβf hz)]
    change _ = (Real.exp (κ * (normAmp f)^2) : ℂ) •
      damp F a⁻¹ (F.D αf (Complex.exp (-pairAmp βf βf / 2 - pairAmp βf z) • F.expVec w))
    rw [map_smul, F.ordinary _ _ hαf hw, map_smul, map_smul,
      damp_coherent F (inv_pos.mpr ha₀) hInv (amplitude_add hαf hw)]
    have hA : (α : ℂ) + ((a*q : ℝ) : ℂ)*(β : ℂ) = (a : ℂ) := by exact_mod_cast hα
    have hB : (β : ℂ) + ((a*q : ℝ) : ℂ)*(α : ℂ) = (q : ℂ) := by exact_mod_cast hβ
    have hArg : ((a⁻¹ : ℝ) : ℂ) • (αf + w) = f + (q : ℂ) • z := by
      have hArg' : αf + w = (a : ℂ) • f + ((a*q : ℝ) : ℂ) • z := by
        dsimp only [αf, w, βf]
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul, hA]
      rw [hArg', smul_add, smul_smul, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha₀.ne'), one_smul,
        ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha₀.ne'), one_mul]
    have hMix : pairAmp αf w = (α : ℂ) * ((a*q : ℝ) : ℂ) *
        ((β : ℂ) * pairAmp f f + pairAmp f z) := by
      dsimp only [w, αf]
      rw [pair_smul_left, Complex.conj_ofReal, pair_smul_right, pair_add_right hβf hz hf]
      rw [show pairAmp f βf = (β : ℂ) * pairAmp f f from pair_smul_right (β : ℂ) f f]
      ring
    rw [hArg, smul_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg (fun t : ℂ => t • F.expVec (f + (q : ℂ) • z))
    apply congrArg Complex.exp
    rw [hMix]
    simp only [αf, βf, pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    push_cast
    rw [← pair_norm_sq hf]
    dsimp only [κ]
    push_cast
    push_cast at hB
    linear_combination pairAmp f z * hB
  exact DFunLike.congr_fun heq v

open private bbSub boundedSub from QG.Spectral.Continuous

private def lossSymbol (b : Plateau) (j : ℕ) (s x : ℝ) : ℂ := (b.taper j (x/s) : ℝ)

private theorem lossSymbol_bb (b : Plateau) (j : ℕ) (s : ℝ) :
    IsBoundedBorel (lossSymbol b j s) := by
  have h := bbSub (bbOne (X := ℝ)) (Fields.plateauWindow_borel b j s)
  have hEq : (1 : ℝ → ℂ) - (fun u : ℝ => ((1 - b.taper j (u / s) : ℝ) : ℂ)) =
      lossSymbol b j s := by ext x; simp [lossSymbol]
  rwa [hEq] at h

private theorem loss_apply (N : Spectrum H) (b : Plateau) (j : ℕ) (s : ℝ) (v : H.E) :
    N.bounded (lossSymbol b j s) v = v - b.window N j s v := by
  have hEq : (1 : ℝ → ℂ) - (fun u : ℝ => ((1 - b.taper j (u / s) : ℝ) : ℂ)) =
      lossSymbol b j s := by ext x; simp [lossSymbol]
  simpa only [hEq, boundedOne, Plateau.window] using
    boundedSub N (bbOne (X := ℝ)) (Fields.plateauWindow_borel b j s) v

private theorem norm_loss_le (N : Spectrum H) (b : Plateau) (j : ℕ) (s : ℝ) :
    ‖N.bounded (lossSymbol b j s)‖ ≤ 1 := by
  refine boundedNorm _ (lossSymbol_bb b j s) zero_le_one fun x => ?_
  obtain ⟨h₀, h₁⟩ := Fields.step_bounds (b.smooth j).2 (x/s)
  simpa only [lossSymbol, Complex.norm_real, Real.norm_of_nonneg h₀] using h₁

private theorem loss_damp_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) (v : H.E) :
    ‖F.number.bounded (lossSymbol b j s) (damp F a⁻¹ v)‖ ≤ (a⁻¹)^(s * b.edge j) * ‖v‖ := by
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hInv₀ : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hInv₁ : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hBounded := bbMul (lossSymbol_bb b j s) (dampSymbol_bb hInv₀ hInv₁)
  have hNorm : ‖F.number.bounded (lossSymbol b j s * dampSymbol a⁻¹)‖ ≤
      (a⁻¹)^(s * b.edge j) := by
    refine boundedNorm _ hBounded (Real.rpow_nonneg hInv₀.le _) fun x => ?_
    obtain ⟨h₀, h₁⟩ := Fields.step_bounds (b.smooth j).2 (x/s)
    simp only [Pi.mul_apply, norm_mul, lossSymbol, dampSymbol, Complex.norm_real,
      Real.norm_of_nonneg h₀, Real.norm_of_nonneg (Real.rpow_nonneg hInv₀.le _)]
    by_cases hx : x ≤ s * b.edge j
    · rw [(b.smooth j).2.2.2.2.1 _ ((div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hx)),
        zero_mul]
      positivity
    · refine (mul_le_of_le_one_left (Real.rpow_nonneg hInv₀.le _) h₁).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hInv₀ hInv₁
        ((le_of_not_ge hx).trans (le_max_left _ _))
  rw [damp, boundedMul _ (lossSymbol_bb b j s) (dampSymbol_bb hInv₀ hInv₁)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

private def undoSymbol (q K : ℝ) (x : ℝ) : ℂ :=
  (Iic K).indicator (fun t => ((q⁻¹) ^ max t 0 : ℝ)) x

private theorem undoSymbol_bb {q K : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hK : 0 ≤ K) :
    IsBoundedBorel (undoSymbol q K) ∧ ∀ x, ‖undoSymbol q K x‖ ≤ (q⁻¹)^K := by
  have hInv₀ : 0 < q⁻¹ := inv_pos.mpr hq
  have hInv₁ : 1 ≤ q⁻¹ := one_le_inv₀ hq |>.mpr hq₁
  have hB (x : ℝ) : ‖undoSymbol q K x‖ ≤ (q⁻¹)^K := by
    by_cases hx : x ∈ Iic K
    · rw [undoSymbol, indicator_of_mem hx, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hInv₀.le _)]
      exact Real.rpow_le_rpow_of_exponent_le hInv₁ (max_le hx hK)
    · rw [undoSymbol, indicator_of_notMem hx, norm_zero]
      positivity
  refine ⟨⟨?_, _, hB⟩, hB⟩
  unfold undoSymbol
  exact (((Real.continuous_const_rpow hInv₀.ne').comp
    (continuous_id.max continuous_const)).measurable.complex_ofReal).indicator measurableSet_Iic

private theorem damp_undo (F : Fock H hbar) {q K : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hK : 0 ≤ K)
    (v : H.E) :
    damp F q (F.number.bounded (undoSymbol q K) v) = F.number.P (Iic K) v := by
  rw [damp, boundedMul _ (dampSymbol_bb hq hq₁) (undoSymbol_bb hq hq₁ hK).1,
    ← boundedInd _ measurableSet_Iic]
  congr 2
  funext x
  by_cases hx : x ∈ Iic K
  · rw [Pi.mul_apply, undoSymbol, indicator_of_mem hx, ind, indicator_of_mem hx, Pi.one_apply,
      dampSymbol, ← Complex.ofReal_mul, ← Real.mul_rpow hq.le (inv_nonneg.mpr hq.le),
      mul_inv_cancel₀ hq.ne', Real.one_rpow, Complex.ofReal_one]
  · simp [ind, undoSymbol, hx]

private theorem number_nonnegative (F : Fock H hbar) : F.number.nonnegative := by
  let S := NativeAntiWickOperator.sectors F
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hZero : S.wave n (0 : H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul] using S.wave_smul n (0 : ℂ) (0 : H.E)
  filter_upwards [F.count (Iio 0) measurableSet_Iio n v, hZero] with k hk h₀
  have hn : ¬ (n : ℝ) ∈ Iio (0 : ℝ) := by
    change ¬ (n : ℝ) < 0
    exact not_lt.mpr (Nat.cast_nonneg n)
  change F.wave n (F.number.P (Iio 0) v) k = S.wave n 0 k
  rw [hk, ite_eq_right hn, h₀]
  rfl

private theorem number_graph_split (F : Fock H hbar) {p : ℕ} {K G : ℝ} (hK : 0 ≤ K) {v : H.E}
    (hv : F.number.graphBound p v G) :
    ‖v‖ ≤ G ∧ ‖v - F.number.P (Iic K) v‖ ≤ (1 + K) ^ (-(p : ℝ)) * G := by
  obtain ⟨w, hw, hW⟩ := hv
  change Graph (F.number.mult (powerSymbol p)) v w at hw
  have hPos (x : ℝ) (hx : 0 ≤ x) :
      ‖powerSymbol p x‖ = (1+x) ^ (p : ℝ) := by
    unfold powerSymbol
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨u, hu, hU⟩ := graphOfDomination (bbOne (X := ℝ)).1 (powerMeas p) hw (C := 1)
    zero_le_one (by
      filter_upwards [positiveAE (number_nonnegative F) v] with x hx
      simp only [Pi.one_apply, norm_one, one_mul, hPos x hx]
      exact Real.one_le_rpow (by linarith) (Nat.cast_nonneg p))
  have hUV := graphUnique hu (graphOne F.number v)
  constructor
  · simpa only [hUV, one_mul] using hU.trans (by simpa using hW)
  · let a := (1+K) ^ (-(p : ℝ))
    have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
    have hB : ∀ x, ‖ind (Ioi K) x‖ ≤ a * ‖powerSymbol p x‖ := by
      intro x
      by_cases hx : x ∈ Ioi K
      · have hx₀ : 0 ≤ x := hK.trans (le_of_lt (show K < x from hx))
        rw [ind, indicator_of_mem hx, Pi.one_apply, norm_one, hPos x hx₀]
        calc
          1 = a * (1+K) ^ (p : ℝ) := by
            dsimp only [a]
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (by have h := le_of_lt (show K < x from hx); linarith) (Nat.cast_nonneg p)) ha
      · rw [ind, indicator_of_notMem hx, norm_zero]
        positivity
    obtain ⟨y, hy, hY⟩ := graphOfDomination (indBB measurableSet_Ioi).1 (powerMeas p) hw ha
      (ae_of_all _ hB)
    have hYv : y = v - F.number.P (Iic K) v := by
      refine (graphUnique hy (graphBounded F.number (indBB measurableSet_Ioi) v)).trans ?_
      have hEq : (1 : ℝ → ℂ) - ind (Iic K) = ind (Ioi K) := by
        funext x
        by_cases hx : x ≤ K
        · simp [ind, hx, not_lt.mpr hx]
        · simp [ind, hx, lt_of_not_ge hx]
      rw [← hEq, boundedSub _ bbOne (indBB measurableSet_Iic), boundedOne,
        boundedInd _ measurableSet_Iic]
    exact hYv ▸ hY.trans (mul_le_mul_of_nonneg_left hW ha)

/-- A physical plateau tested on an arbitrary number-graph residual after
the original Weyl displacement. The two prices come from its high-count
graph tail and the exact bounded damping identity on its low-count part. -/
theorem displaced_window_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {s a q α β K G : ℝ} (hs : 0 < s) (ha : 1 ≤ a) (hq : 0 < q) (haq : a*q ≤ 1)
    (hα : α + (a*q)*β = a) (hβ : β + (a*q)*α = q) (hK : 0 ≤ K)
    {f : Amp} (hf : Amplitude f) {p : ℕ} {v : H.E}
    (hv : F.number.graphBound p v G) :
    let κ := (α^2 + β^2 + 2*(a*q)*α*β - 1)/2
    ‖b.window F.number j s (F.D f v) - F.D f v‖ ≤
      ((1 + K) ^ (-(p : ℝ)) + (a⁻¹) ^ (s * b.edge j) *
        Real.exp (κ * (normAmp f)^2) * (q⁻¹) ^ K) * G := by
  let κ := (α^2 + β^2 + 2*(a*q)*α*β - 1)/2
  let T := F.number.bounded (lossSymbol b j s)
  have hq₁ : q ≤ 1 := (le_mul_of_one_le_left hq.le ha).trans haq
  let w := F.number.bounded (undoSymbol q K) v
  let z := F.D ((α : ℂ) • f) (damp F (a*q) (F.D ((β : ℂ) • f) w))
  have hGraph := number_graph_split F hK hv
  have hW : ‖w‖ ≤ (q⁻¹)^K * G := by
    obtain ⟨hU, hUB⟩ := undoSymbol_bb hq hq₁ hK
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (boundedNorm F.number hU (by positivity) hUB) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left hGraph.1 (by positivity)
  have hZ : ‖z‖ ≤ ‖w‖ := by
    dsimp only [z]
    rw [(F.D _).norm_map]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [(F.D _).norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_norm F (mul_pos (by linarith) hq) haq)
  have hDamp := damp_displacement F hf ha hq haq hα hβ w
  have hLow : ‖T (F.D f (F.number.P (Iic K) v))‖ ≤
      (a⁻¹)^(s * b.edge j) * Real.exp (κ * (normAmp f)^2) * (q⁻¹)^K * G := by
    change F.D f (damp F q w) = (Real.exp (κ * (normAmp f)^2) : ℂ) • damp F a⁻¹ z at hDamp
    rw [← damp_undo F hq hq₁ hK v, hDamp, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (κ * (normAmp f)^2) * ((a⁻¹)^(s * b.edge j) * ‖z‖) := by
        exact mul_le_mul_of_nonneg_left (loss_damp_le F b j hs ha z) (Real.exp_nonneg _)
      _ ≤ Real.exp (κ * (normAmp f)^2) * ((a⁻¹)^(s * b.edge j) * ((q⁻¹)^K * G)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ.trans hW) (by positivity))
          (Real.exp_nonneg _)
      _ = _ := by ring
  have hHigh : ‖T (F.D f (v - F.number.P (Iic K) v))‖ ≤ (1 + K) ^ (-(p : ℝ)) * G := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(F.D f).norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_loss_le _ _ _ _)).trans hGraph.2
  rw [norm_sub_rev, ← loss_apply]
  have hDecomp : T (F.D f v) = T (F.D f (v - F.number.P (Iic K) v)) +
      T (F.D f (F.number.P (Iic K) v)) := by rw [← map_add, ← map_add, sub_add_cancel]
  change ‖T (F.D f v)‖ ≤ _
  rw [hDecomp]
  exact (norm_add_le _ _).trans ((add_le_add hHigh hLow).trans_eq (by ring))

private theorem log_one_add_lower {t : ℝ} (ht : 0 ≤ t) :
    t-t^2 ≤ Real.log (1+t) := by
  have hA : 0 < 1+t := by linarith
  have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr hA)
  rw [Real.log_inv] at hL
  have hInv : (1+t)⁻¹ - 1 = -t / (1+t) := by field_simp; ring
  rw [hInv] at hL
  have h₂ : t-t^2 ≤ t / (1+t) := by
    apply (le_div_iff₀ hA).mpr
    nlinarith [mul_nonneg ht (sq_nonneg t)]
  rw [neg_div] at hL
  linarith

/-- The scale is the argument (r^2) of one physical window. On a displaced
number-graph ball, headroom in the corresponding coherent mean gives
a graph tail at (r/128) and a separate exponential error. -/
theorem displaced_window_scaled_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {r₀ η G : ℝ} (hr : 0 < r₀) (hη : 0 < η)
    {f : Amp} (hf : Amplitude f) (hMean : (normAmp f)^2 ≤ r₀^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r₀ * η^2)
    {p : ℕ} {v : H.E} (hv : F.number.graphBound p v G) :
    ‖b.window F.number j (r₀^2) (F.D f v) - F.D f v‖ ≤
      ((1 + r₀/128) ^ (-(p : ℝ)) + Real.exp (-(r₀/128))) * G := by
  let e := b.edge j
  let t := η / (32*e)
  let a := 1+t
  let q : ℝ := 1/2
  let α := 3*a/(4-a^2)
  let β := 2*(1-a^2)/(4-a^2)
  let κ := (α^2 + β^2 + 2*(a*q)*α*β - 1)/2
  let K := r₀/128
  have he : 0 < e := (b.smooth j).1
  have ht : 0 < t := div_pos hη (by positivity)
  have hE : η ≤ e := by
    by_contra! h
    exact (not_lt_of_ge ((sq_nonneg (normAmp f)).trans hMean))
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (sub_neg.mpr h))
  have htB : t ≤ 1/32 := by
    apply (div_le_iff₀ (show 0 < 32*e by positivity)).2
    linarith
  have ha : 1 ≤ a := by dsimp only [a]; linarith
  have haq : a*q ≤ 1 := by dsimp only [a, q]; linarith
  have hd : 0 < 4-a^2 := by dsimp only [a]; nlinarith
  have hα : α + (a*q)*β = a := by
    dsimp only [α, β, q]
    rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hβ : β + (a*q)*α = q := by
    dsimp only [α, β, q]
    rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hκEq : κ = 3*(a^2-1)/(2*(4-a^2)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hd.ne')).2
    have hβD : β*(4-a^2) = 2*(1-a^2) := div_mul_cancel₀ _ hd.ne'
    calc
      _ = (a^2-1)*(4-a^2) + (β*(4-a^2))^2/4 := by
        dsimp only [κ, q]
        have hSquare := congrArg (fun x : ℝ => x^2) hα
        dsimp only [q] at hSquare
        linear_combination (4-a^2) * hSquare
      _ = _ := by rw [hβD]; ring
  have hκ : κ ≤ t+4*t^2 := by
    rw [hκEq]
    apply (div_le_iff₀ (show 0 < 2*(4-a^2) by dsimp only [a]; nlinarith)).2
    dsimp only [a]
    have ht₂ : t^2 ≤ t/32 := by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htB)]
    have hAux : 0 ≤ t^2 * (17 - 18*t - 8*t^2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith
  have hLog : t-t^2 ≤ Real.log a := log_one_add_lower ht.le
  have hTE : t * e = η/32 := by dsimp only [t]; field_simp
  have hGain : r₀ / 32 ≤ t * r₀^2 * η := by
    have hForm : t * r₀^2 * η = (r₀ * (r₀ * η^2)) / (32*e) := by
      dsimp only [t]
      ring
    rw [hForm]
    apply (le_div_iff₀ (show 0 < 32*e by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hMargin hr.le]
  have hCost : κ * (normAmp f)^2 - (r₀^2 * e) * Real.log a ≤ -(r₀/64) := by
    have hA₁ := mul_le_mul_of_nonneg_right hκ (sq_nonneg (normAmp f))
    have hA₂ := mul_le_mul_of_nonneg_left hMean (show 0 ≤ t+4*t^2 by positivity)
    have hA₃ := mul_le_mul_of_nonneg_left hLog (show 0 ≤ r₀^2*e by positivity)
    have hOver : 5 * t^2 * (r₀^2 * e) ≤ (t * r₀^2 * η)/2 := by
      calc
        _ = (5 * t * r₀^2) * (t*e) := by ring
        _ = (5/32) * (t*r₀^2*η) := by rw [hTE]; ring
        _ ≤ _ := by nlinarith [show 0 ≤ t*r₀^2*η by positivity]
    have hDrop : 0 ≤ 4*t^2*r₀^2*η := by positivity
    linarith only [show κ * (normAmp f)^2 - (r₀^2 * e) * Real.log a ≤
        -t*r₀^2*η + 5*t^2*(r₀^2*e) by nlinarith [hA₁, hA₂, hA₃, hDrop], hGain, hOver]
  have hExp :
      (a⁻¹)^(r₀^2 * e) * Real.exp (κ * (normAmp f)^2) * (q⁻¹)^K ≤
        Real.exp (-(r₀/128)) := by
    rw [Real.rpow_def_of_pos (show 0 < a⁻¹ by positivity),
      Real.rpow_def_of_pos (show 0 < q⁻¹ by dsimp only [q]; positivity),
      Real.log_inv, ← Real.exp_add, ← Real.exp_add]
    have hLog₂ : Real.log (q⁻¹) ≤ 1 := by
      norm_num [q] at ⊢
      exact (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))).trans_eq (by norm_num)
    have hK : K * Real.log (q⁻¹) ≤ r₀/128 := by
      simpa only [K, mul_one] using mul_le_mul_of_nonneg_left hLog₂ (show 0 ≤ K by dsimp only [K]; positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [hCost, hK]
  have hG : 0 ≤ G := ((norm_nonneg _).trans (number_graph_split F (show 0 ≤ K by dsimp only [K]; positivity) hv).1)
  refine (displaced_window_le F b j (sq_pos_of_pos hr) ha (by norm_num [q]) haq hα hβ
    (show 0 ≤ K by dsimp only [K]; positivity) hf hv).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hExp) hG

/-- A lower comparison between the native dyad and the physical
radius gives polynomial and exponential decay of the window cost. -/
theorem dyad_window_price_eventually {C d n : ℝ} (hC : 0 ≤ C) {L : ℝ} (hL : 0 < L)
    (p : ℕ) (hGap : d+n < (p : ℝ)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, R / L ≤ r j →
      ((1 + r j/128) ^ (-(p : ℝ)) + Real.exp (-(r j/128))) * (C * R^d) ≤ R^(-n) := by
  let D := 128 * L
  have hD : 0 < D := by dsimp only [D]; positivity
  have hp : 0 < (p : ℝ) - (d+n) := sub_pos.mpr hGap
  have hPow : Tendsto (fun R : ℝ => (C * D^(p : ℝ)) * R^(d+n-p)) atTop (𝓝 0) := by
    rw [show d+n-(p : ℝ) = -((p : ℝ) - (d+n)) by ring]
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul (C * D^(p : ℝ))
  have hExp : Tendsto (fun R : ℝ => C * (R^(d+n) * Real.exp (-(R/D)))) atTop (𝓝 0) := by
    rw [show (fun R : ℝ => C * (R^(d+n) * Real.exp (-(R/D)))) =
      (fun R : ℝ => C * (R^(d+n) * Real.exp (-(1/D)*R))) by
        funext R
        rw [show -(R/D) = -(1/D)*R by ring]]
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d+n) (1/D) (by positivity)).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hPow).2 _ (by norm_num : (0 : ℝ) < 1/2),
    (tendsto_order.1 hExp).2 _ (by norm_num : (0 : ℝ) < 1/2)] with R hR hP hE j ha
  have hCompare : R/D ≤ r j / 128 := by
    rw [show R / D = (R / L) / 128 by dsimp only [D]; ring]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  have hDyad : R / D ≤ 1 + r j/128 := by linarith
  have hPowBound : (1 + r j/128) ^ (-(p : ℝ)) ≤ D^(p : ℝ) * R^(-(p : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hDyad (neg_nonpos.mpr (Nat.cast_nonneg p))).trans_eq ?_
    rw [Real.div_rpow hR.le hD.le, Real.rpow_neg hD.le, div_inv_eq_mul, mul_comm]
  have hExpBound : Real.exp (-(r j/128)) ≤ Real.exp (-(R/D)) :=
    Real.exp_le_exp.mpr (neg_le_neg hCompare)
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR n)).mp
  calc
    _ ≤ ((D^(p : ℝ) * R^(-(p : ℝ)) + Real.exp (-(R/D))) *
        (C * R^d)) * R^n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hPowBound hExpBound) (by positivity)) (by positivity)
    _ = (C * D^(p : ℝ)) * R^(d+n-p) + C * (R^(d+n) * Real.exp (-(R/D))) := by
      rw [sub_eq_add_neg, Real.rpow_add hR (d+n), Real.rpow_add hR d n]
      ring
    _ ≤ 1 := by linarith
    _ = R^(-n) * R^n := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]

/-- The lower comparison on the original active dyads is four. -/
theorem active_window_price_eventually {C d n : ℝ} (hC : 0 ≤ C)
    (p : ℕ) (hGap : d+n < (p : ℝ)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      ((1 + r j/128) ^ (-(p : ℝ)) + Real.exp (-(r j/128))) * (C * R^d) ≤ R^(-n) :=
  (dyad_window_price_eventually hC (L := 4) (by norm_num) p hGap).mono
    fun _ h j hj => h j hj.1

/-- The physical scale here is a single number multiplier at (r_j^2). -/
def physicalWindow {c : Constants} (x : Realized c) (b : Plateau) (j : ℕ) : Op x.H :=
  b.window x.F.number j ((r j)^2)

private theorem physical_amp_eq {c : Constants} {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp) :
    r j • dilate (length c (r j)) (native R j y) = R • dilate (length c R) (toAmp units y) := by
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hRatio : 0 < R/r j := div_pos hR hr
  have hScale : length c (r j) * (R/r j) = length c R := by unfold length; field_simp
  have hComm (L a : ℝ) (f : Amp) : dilate L (a • f) = a • dilate L f := by
    funext k i
    simp only [dilate, Pi.smul_apply, Complex.real_smul]
    ring
  have hComp : dilate (length c (r j)) (dilate (R/r j) (toAmp units y)) =
      dilate (length c (r j) * (R/r j)) (toAmp units y) := by
    funext k i
    rw [dilate, dilate, dilate, Real.mul_rpow hL.le hRatio.le, Complex.ofReal_mul, mul_assoc,
      smul_smul, mul_comm (R/r j) (length c (r j))]
  rw [native, hComm, smul_smul, show r j * (R/r j) = R by field_simp, hComp, hScale]

/-- Empty product in the number half of the applied window test. The
input is the same residual ball and the same physical displacement. -/
theorem physical_window_empty_eventually {c : Constants} (x : Realized c) (b : Plateau)
    (centres : ℝ → Set Amp)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (b.edge j - η) ∧ b.edge j ≤ r j * η^2)
    (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j → ∀ v,
      QG.Canonical.BH.residualBall x R (n+1) v →
      let u := x.F.D (R • dilate (length c R) (toAmp units y)) v
      ‖physicalWindow x b j u - u‖ ≤ (R^n)⁻¹ := by
  have hRapid := active_window_price_eventually (C := 1) (d := 0) (n := (n : ℝ)) zero_le_one
    (n+1) (by push_cast; linarith)
  filter_upwards [hCentres, hRapid, eventually_gt_atTop (0 : ℝ)] with R hY hDecay hR y hy j ha v hv
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j ha
  let f := R • dilate (length c R) (toAmp units y)
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hf : Amplitude f := amplitude_smul (R : ℂ) (dilate_valid hL hAmp)
  have hr : 0 < r j := by unfold r; positivity
  change rawMean x.F.number (x.F.D (r j • dilate (length c (r j)) (native R j y)) x.F.o) ≤ _ at hMean
  rw [physical_amp_eq hR j y, NativeCoherentPlane.coherent_mean_eq x.F hf] at hMean
  have hPrice := displaced_window_scaled_le x.F b j hr hη hf hMean hMargin hv.1
  refine hPrice.trans ?_
  simpa only [Real.rpow_zero, one_mul, mul_one, Real.rpow_neg hR.le, Real.rpow_natCast] using hDecay j ha

private theorem number_graph_mono (F : Fock H hbar) {p q : ℕ} {G G' : ℝ} (hpq : p ≤ q)
    (hG : G ≤ G') {v : H.E} (hv : F.number.graphBound q v G) :
    F.number.graphBound p v G' := by
  obtain ⟨w, hw, hW⟩ := hv
  change Graph (F.number.mult (powerSymbol q)) v w at hw
  obtain ⟨u, hu, hU⟩ := graphOfDomination (powerMeas p) (powerMeas q) hw (C := 1)
    zero_le_one (by
      filter_upwards [positiveAE (number_nonnegative F) v] with x hx
      have hBase : 1 ≤ 1+x := by linarith
      have hBase₀ : 0 ≤ 1+x := by linarith
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase₀ _), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hBase (Nat.cast_le.mpr hpq))
  exact ⟨u, hu, (by simpa only [one_mul] using hU.trans (mul_le_mul_of_nonneg_left (hW.trans hG) zero_le_one))⟩

/-- Each letter pays its own input-order increase and multiplies the graph
radius in the same displaced frame. The tail of the list acts first. -/
theorem displaced_product_graph (F : Fock H hbar) (f : Amp)
    (a : List (Op H)) (loss : Op H → ℕ) (price : Op H → ℝ) {p : ℕ}
    (hLetter : ∀ U ∈ a, ∀ k ∈ Set.Icc p (p + (a.map loss).sum), ∀ w D,
      F.number.graphBound (k + loss U : ℕ) w D →
        F.number.graphBound k ((F.D f).symm (U (F.D f w))) (price U * D))
    {G : ℝ} {v : H.E}
    (hv : F.number.graphBound (p + (a.map loss).sum : ℕ) v G) :
    F.number.graphBound p ((F.D f).symm (a.prod (F.D f v))) ((a.map price).prod * G) := by
  induction a generalizing p with
  | nil =>
    simpa only [List.map_nil, List.sum_nil, add_zero, List.prod_nil, one_mul,
      one_apply_eq_self, LinearIsometryEquiv.symm_apply_apply] using hv
  | cons U tail ih =>
    have hTail : F.number.graphBound (p + loss U + (tail.map loss).sum : ℕ) v G := by
      simpa only [List.map_cons, List.sum_cons, add_assoc] using hv
    have hUnder (k : ℕ) (hk : k ∈ Set.Icc (p + loss U) (p + loss U + (tail.map loss).sum)) :
        k ∈ Set.Icc p (p + ((U :: tail).map loss).sum) :=
      ⟨(Nat.le_add_right p (loss U)).trans hk.1, by
        simpa only [List.map_cons, List.sum_cons, add_assoc] using hk.2⟩
    have hIH := ih (fun V hV k hk => hLetter V (List.mem_cons_of_mem U hV) k (hUnder k hk)) hTail
    have hStep := hLetter U List.mem_cons_self p ⟨le_rfl, Nat.le_add_right _ _⟩ _ _ hIH
    simpa only [LinearIsometryEquiv.apply_symm_apply, List.prod_cons, mul_apply_eq_comp,
      List.map_cons, mul_assoc] using hStep

/-- A fixed maximum word length can use one loss and one graph norm
bound for all five letters, always in the original displaced frame. -/
theorem displaced_product_window_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {r₀ η : ℝ} (hr : 0 < r₀) (hη : 0 < η)
    {f : Amp} (hf : Amplitude f) (hMean : (normAmp f)^2 ≤ r₀^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r₀ * η^2)
    {a : List (Op H)} {m ℓ p : ℕ} (ha : a.length ≤ m) {B : ℝ} (hB : 1 ≤ B)
    (hLetter : ∀ U ∈ a, ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D, F.number.graphBound (k + ℓ : ℕ) w D →
      F.number.graphBound k ((F.D f).symm (U (F.D f w))) (B * D))
    {v : H.E} (hv : F.number.graphBound (p + m*ℓ : ℕ) v 1) :
    let u := a.prod (F.D f v)
    ‖b.window F.number j (r₀^2) u - u‖ ≤
      ((1+r₀/128)^(-(p : ℝ)) + Real.exp (-(r₀/128))) * B^m := by
  have hSum : (a.map (fun _ => ℓ)).sum = a.length*ℓ := by simp
  have hProd : (a.map (fun _ => B)).prod = B^a.length := by simp
  have hIn : F.number.graphBound (p + (a.map (fun _ => ℓ)).sum : ℕ) v 1 := by
    rw [hSum]
    exact number_graph_mono F (Nat.add_le_add_left (Nat.mul_le_mul_right ℓ ha) p) le_rfl hv
  have hUnder (k : ℕ) (hk : k ∈ Set.Icc p (p + (a.map (fun _ => ℓ)).sum)) :
      k ∈ Set.Icc p (p + m*ℓ) := ⟨hk.1,
    hk.2.trans (hSum.symm ▸ Nat.add_le_add_left (Nat.mul_le_mul_right ℓ ha) p)⟩
  have hMapped := displaced_product_graph F f a (fun _ => ℓ) (fun _ => B)
    (fun U hU k hk => hLetter U hU k (hUnder k hk)) hIn
  rw [hProd, mul_one] at hMapped
  have hOut := number_graph_mono F le_rfl (pow_le_pow_right₀ hB ha) hMapped
  have hT := displaced_window_scaled_le F b j hr hη hf hMean hMargin hOut
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hT

/-- The number half of the applied graph test for arbitrary words of
fixed length, conditional on mapping estimates for the actual five
letters. Every stated graph bound is in the same physical displacement
frame, and a fixed-order loss is allowed at each letter. -/
theorem physical_window_products_eventually {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (centres : ℝ → Set Amp) (A : ℕ → Op x.H)
    (hA : ∀ j ≥ d.s.floor, (d.data.windows.fit j).operator = everywhere (A j))
    {m ℓ p n : ℕ} {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 ≤ γ)
    (hGap : (m : ℝ)*γ + n < (p : ℝ))
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧ d.data.windows.counts.edge j ≤ r j * η^2)
    (hMap : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      let E := h.energy.window (h.activeEnergy j) j 1
      let N := physicalWindow x h.counts j
      ∀ U ∈ [A j, h.correction j, h.Z j, E, N], ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D,
        x.F.number.graphBound (k + ℓ : ℕ) w D →
          x.F.number.graphBound k ((x.F.D g).symm (U (x.F.D g w))) ((C * R^γ) * D)) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor,
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      let E := h.energy.window (h.activeEnergy j) j 1
      let N := physicalWindow x h.counts j
      (h.fit j).operator = everywhere (A j) ∧
      ∀ a : List (Op x.H), a.length ≤ m → (∀ U ∈ a, U ∈ [A j, h.correction j, h.Z j, E, N]) →
        ∀ v, QG.Canonical.BH.residualBall x R (p + m*ℓ) v →
          active R j → ‖N (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ (R^n)⁻¹ := by
  have hRapid := active_window_price_eventually (C := C^m) (d := (m : ℝ)*γ) (n := (n : ℝ))
    (pow_nonneg (by linarith) _) p hGap
  filter_upwards [hCentres, hMap, hRapid, eventually_ge_atTop (1 : ℝ)] with R hY hM hD hR₁ y hy j hj
  refine ⟨hA j hj, ?_⟩
  intro a ha hMem v hv hActive
  let g := R • dilate (length c R) (toAmp units y)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j hj hActive
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hg : Amplitude g := amplitude_smul (R : ℂ) (dilate_valid hL hAmp)
  have hr : 0 < r j := by unfold r; positivity
  change rawMean x.F.number (x.F.D (r j • dilate (length c (r j)) (native R j y)) x.F.o) ≤ _ at hMean
  rw [physical_amp_eq hR j y, NativeCoherentPlane.coherent_mean_eq x.F hg] at hMean
  have hB : 1 ≤ C * R^γ := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hR₁ hγ)
  have hT := displaced_product_window_le x.F d.data.windows.counts j hr hη hg hMean hMargin ha hB
    (fun U hU => hM y hy j hj hActive U (hMem U hU)) hv.1
  refine hT.trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hR.le, mul_comm γ]
  simpa only [Real.rpow_neg hR.le, Real.rpow_natCast] using hD j hActive

end QG.Scalar.Geometry.PhysicalNumberWindow
