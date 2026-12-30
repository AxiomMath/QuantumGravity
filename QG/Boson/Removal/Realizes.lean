import QG.Boson.Removal.GraphBounds
import QG.Boson.Removal.Linear
import QG.Boson.White

/-! Coherent symbols with a bounded realization on an inverse-energy graph. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Boson.Removal
open ScalarModel

def Realizes {H : Hilbert} (S : Sectors H) (G : ℕ → Op H) (m : ℕ)
    (F : realFrameSpace → realFrameSpace → ℂ) (B : ℝ) : Prop :=
  ∃ T U Q : Op H, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ ‖Q‖ ≤ B ∧
    (∀ (u v : realFrameSpace) w, G 1 w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u), T w⟫_ℂ =
        F u v * Complex.exp (pairAmp (configuration u) (configuration v))) ∧
    (∀ v, T (G m v) = G m (U v)) ∧
    (∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v)))

namespace Realizes

variable {H : Hilbert} {S : Sectors H} {G : ℕ → Op H} {m : ℕ}
  {F F' : realFrameSpace → realFrameSpace → ℂ} {B B' : ℝ}

theorem add (h : Realizes S G m F B) (h' : Realizes S G m F' B') :
    Realizes S G m (fun u v => F u v + F' u v) (B + B') := by
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := h
  obtain ⟨T', U', Q', ht', hu', hq', hpair', hU', hQ'⟩ := h'
  refine ⟨T + T', U + U', Q + Q',
    (norm_add_le _ _).trans (add_le_add ht ht'),
    (norm_add_le _ _).trans (add_le_add hu hu'),
    (norm_add_le _ _).trans (add_le_add hq hq'), ?_, ?_, ?_⟩
  · intro u v w hw
    rw [add_apply, inner_add_right, hpair u v w hw, hpair' u v w hw, add_mul]
  · intro v
    simp only [add_apply, map_add, hU, hU']
  · intro v
    simp only [add_apply, map_add, ← hQ v, ← hQ' v]
    abel

theorem smul (h : Realizes S G m F B) (z : ℂ) :
    Realizes S G m (fun u v => z * F u v) (‖z‖ * B) := by
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := h
  refine ⟨z • T, z • U, z • Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg z)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg z)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg z)
  · intro u v w hw
    rw [smul_apply, inner_smul_right, hpair u v w hw, mul_assoc]
  · intro v
    simp only [smul_apply, map_smul, hU]
  · intro v
    simp only [smul_apply, map_smul, ← smul_sub, hQ]

theorem mono (h : Realizes S G m F B) (hB : B ≤ B') : Realizes S G m F B' := by
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := h
  exact ⟨T, U, Q, ht.trans hB, hu.trans hB, hq.trans hB, hpair, hU, hQ⟩

private theorem zero : Realizes S G m (fun _ _ => 0) 0 := by
  refine ⟨0, 0, 0, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro u v w _
    simp
  · intro v
    simp
  · intro v
    simp

end Realizes

theorem realizes_sum {H : Hilbert} {S : Sectors H} {G : ℕ → Op H} {m : ℕ}
    {ι : Type*} [Fintype ι] {F : ι → realFrameSpace → realFrameSpace → ℂ} {B : ι → ℝ}
    (h : ∀ i, Realizes S G m (F i) (B i)) :
    Realizes S G m (fun u v => ∑ i, F i u v) (∑ i, B i) := by
  classical
  have hsum (I : Finset ι) :
      Realizes S G m (fun u v => ∑ i ∈ I, F i u v) (∑ i ∈ I, B i) := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Realizes.zero (S := S) (G := G) (m := m))
    | insert i I hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
  exact hsum Finset.univ

theorem realizes_kernel {H : Hilbert} (S : Sectors H) {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h s) G)
    (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 2 → ∀ (K : Modes d × Modes e → ℂ) {B : ℝ}, 0 ≤ B →
      MemLp K 2 ((dm d).prod (dm e)) → MemLp (costly (m + 1) K) 2 ((dm d).prod (dm e)) →
      (∫ p, ‖costly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ B ^ 2 →
      Realizes S G m (fun u v => symbol K (configuration u) (configuration v)) (C * B) := by
  obtain ⟨C, hC, hbounds⟩ := normal_bounds S hh hs G hG hw m
  refine ⟨C, hC, ?_⟩
  intro d e hde K B hB hK hcK hnorm
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := hbounds hde K hcK
  have hnorm' : C * Real.sqrt (∫ p, ‖costly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      C * B := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (Real.sqrt_le_sqrt hnorm).trans_eq (Real.sqrt_sq hB)
  refine ⟨T, U, Q, ht.trans hnorm', hu.trans hnorm', hq.trans hnorm', ?_, hU, hQ⟩
  intro u v w hv
  rw [hpair, hv, normal_coherent S hK (config_valid u) (config_valid v)]
  rfl

theorem realizes_linear {H : Hilbert} (S : Sectors H) {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h s) G)
    (m : ℕ) :
    ∃ C > 0, ∀ a : Amp, Amplitude a → Amplitude (weightAmp (labelWeight (m + 1)) a) →
      Realizes S G m (fun u v => -Complex.I *
        (pairAmp (configuration u) a - pairAmp a (configuration v)))
        (C * normAmp (weightAmp (labelWeight (m + 1)) a)) := by
  obtain ⟨C, hC, hkernel⟩ := realizes_kernel S hh hs G hG hw m
  obtain ⟨D, hD, hlinear⟩ := linear_symbols (m + 1)
  refine ⟨2 * C * Real.sqrt D, by positivity, ?_⟩
  intro a ha haw
  obtain ⟨K10, K01, ⟨h10, hc10, hn10⟩, ⟨h01, hc01, hn01⟩, hsymbol⟩ := hlinear a ha haw
  let B := Real.sqrt D * normAmp (weightAmp (labelWeight (m + 1)) a)
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB_sq : B ^ 2 = D * normAmp (weightAmp (labelWeight (m + 1)) a) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hD.le]
  have hr10 := hkernel (by decide : 1 + 0 ≤ 2) K10 hB h10 hc10 (hn10.trans_eq hB_sq.symm)
  have hr01 := hkernel (by decide : 0 + 1 ≤ 2) K01 hB h01 hc01 (hn01.trans_eq hB_sq.symm)
  convert (hr10.smul (-Complex.I)).add (hr01.smul Complex.I) using 1
  · funext u v
    obtain ⟨hpu, hpv⟩ := hsymbol _ _ (config_valid u) (config_valid v)
    rw [hpu, hpv]
    ring
  · simp only [norm_neg, Complex.norm_I, one_mul, B]
    ring

end QG.Boson.Removal
