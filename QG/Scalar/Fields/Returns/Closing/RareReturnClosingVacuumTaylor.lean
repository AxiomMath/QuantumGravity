import QG.Scalar.Fields.Returns.Laws.CoherentPowers
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentCoherent

/-! The vacuum quadratic remainder for the restored displacement. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private energyWeight expVec_energy_bound from QG.Scalar.Fields.Returns.Laws.CoherentPowers
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
open private wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

variable {H : Hilbert}

/-- The vacuum displacement after subtracting the normalized single
column costs the square of the strength in every fixed shifted energy
graph. An upper support bound on the label suffices. -/
theorem rareReturn_closing_coherent_vacuum_taylor (S : Sectors H) (c : Constants)
    (m : ℕ) {R N : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ (0 : ℝ), ∀ {g : Amp}, Amplitude g → normAmp g ≤ N →
      (∀ᵐ k ∂volume, R < ‖k‖ → g k = 0) → ∀ {v : H.E},
      S.wave 1 v =ᵐ[volume] rareSingleSector g →
      (∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) →
      ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        (S.fock c.hbar).energy.graphBound m
          (S.displacement (s • g) S.vac - (S.vac + (s : ℂ) • v)) (K*s^2) := by
  let E := (S.fock c.hbar).energy
  let B := (1+c.hbar*R)^m
  let M := max 1 (N^2/2)
  let K := M * Real.sqrt (Real.exp ((B*N)^2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity [c.quantum]
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro g hg hgN hSupp v hv hv₀ s hs
  by_cases hs₀ : s = 0
  · subst s
    refine ⟨0, ?_, by simp⟩
    simp only [zero_smul, S.displacement_zero, Complex.ofReal_zero, add_zero, sub_self]
    exact graphMem.mpr ((E.power m).graph.zero_mem)
  have hg₀ : 0 ≤ normAmp g := by unfold normAmp; positivity
  have hW : Amplitude (energyWeight c m g) ∧ normAmp (energyWeight c m g) ≤ B*normAmp g := by
    have h := closing_weighted_amplitude hg
      (w := fun k => (1+c.hbar*‖k‖)^m) (by fun_prop) hB
      (hSupp.mono fun k hk hne => by
        rw [abs_of_nonneg (by positivity [c.quantum])]
        simpa only [B, add_comm (c.hbar*‖k‖), add_comm (c.hbar*R)] using
          pow_le_pow_left₀ (by positivity [c.quantum])
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (le_of_not_gt (fun h => hne (hk h))) c.quantum.le) 1) m)
    have he : energyWeight c m g = weightAmp (fun k => (1+c.hbar*‖k‖)^m) g := by
      funext k i
      simp [energyWeight, weightAmp, weightedAmp, Complex.real_smul]
    rwa [he]
  obtain ⟨z, hz, hzN⟩ := expVec_energy_bound c S m hg hW.1
  have hwSq : ‖S.expVec (energyWeight c m g)‖^2 =
      Real.exp ((normAmp (energyWeight c m g))^2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), S.coherent_pair hW.1 hW.1, pair_norm_sq hW.1,
      ← Complex.ofReal_pow, ← Complex.ofReal_exp]
    rfl
  have hzB : ‖z‖ ≤ Real.sqrt (Real.exp ((B*N)^2)) := by
    apply hzN.trans
    have hNorm : normAmp (energyWeight c m g) ≤ B*N :=
      hW.2.trans (mul_le_mul_of_nonneg_left hgN hB)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hwSq, Real.sq_sqrt (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by unfold normAmp; positivity) hNorm 2)
  let α : ℝ := Real.exp (-(s*normAmp g)^2/2)
  let a : ℂ := α
  let ξ : ℂ := s
  have hξ : ‖ξ‖ ≤ 1 := by simpa only [ξ, Complex.norm_real, Real.norm_of_nonneg hs.1] using hs.2
  have hξ₀ : ξ ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀
  have ha₁ : α ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have ha₀ : 0 ≤ α := Real.exp_nonneg _
  have haDiff : ‖a-1‖ ≤ s^2 * (N^2/2) := by
    rw [show a-1 = ((α-1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ha₁)]
    have hExp := Real.add_one_le_exp (-(s*normAmp g)^2/2)
    have hS := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg₀ hgN 2) (sq_nonneg s)
    rw [mul_pow] at hExp
    simp only [α, mul_pow]
    linarith only [hExp, hS]
  have hNormA : ‖a‖ ≤ 1 := by simpa only [a, Complex.norm_real, Real.norm_of_nonneg ha₀] using ha₁
  let q : ℕ → ℂ
    | 0 => (a-1)/ξ^2
    | 1 => ξ*((a-1)/ξ^2)
    | n+2 => a*ξ^n
  have hq₀ : ‖(a-1)/ξ^2‖ ≤ M := by
    rw [norm_div, norm_pow, show ‖ξ‖ = s by simp [ξ, Real.norm_of_nonneg hs.1]]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hs₀), mul_comm M]
    exact haDiff.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hq (n : ℕ) : ‖q n‖ ≤ M := by
    match n with
    | 0 => exact hq₀
    | 1 =>
      change ‖ξ*((a-1)/ξ^2)‖ ≤ M
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hξ).trans hq₀
    | n+2 =>
      change ‖a*ξ^n‖ ≤ M
      rw [norm_mul, norm_pow]
      exact ((mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hξ)).trans hNormA).trans (le_max_left _ _)
  let D := ShellObservable.number
  let p (e : ℝ) := q ⌊e⌋₊
  have hp : IsBoundedBorel p := ⟨(measurable_of_countable q).comp Nat.measurable_floor, M, fun e => hq _⟩
  let U := (D.spectral S).bounded p
  have hDisp : S.displacement (s • g) S.vac = a • S.expVec (ξ • g) := by
    have hsG : Amplitude (s • g) := line_valid hg s
    change S.displacement (s • g) (S.expVec 0) = _
    rw [S.displacement_vac hsG, pair_norm_sq hsG, ← ampLp_norm hsG]
    have hscale : ‖ampLp (s • g)‖ = s*normAmp g := by
      rw [← Complex.coe_smul, ampLp_smul _ hg,
        norm_smul, ampLp_norm hg, Complex.norm_real, Real.norm_of_nonneg hs.1]
    rw [hscale]
    have he : -((s*normAmp g : ℝ) : ℂ)^2/2 = ((-(s*normAmp g)^2/2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, ← Complex.ofReal_exp]
    rfl
  have hVec : S.displacement (s • g) S.vac - (S.vac + ξ • v) =
      ξ^2 • U (S.expVec g) := by
    rw [hDisp]
    apply S.ext
    intro n
    let w : Sector n := if h : n = 1 then h.symm ▸ rareSingleSector g else 0
    have hw : S.wave n v =ᵐ[volume] w := by
      by_cases h : n = 1
      · subst n
        simpa only [w, dite_eq_left rfl] using hv
      · simpa only [w, dite_eq_right h] using hv₀ n h
    filter_upwards [wave_sub_ae S n (a • S.expVec (ξ • g)) (S.vac + ξ • v),
      S.wave_smul n a (S.expVec (ξ • g)), S.wave_add n S.vac (ξ • v), S.wave_smul n ξ v,
      S.wave_smul n (ξ^2) (U (S.expVec g)), S.exponential (amplitude_smul ξ hg) n,
      S.exponential hg n, S.exponential zero_amplitude n, D.spectral_bounded S hp n (S.expVec g),
      hw] with k hSub ha hAdd hsV hMul hScale hRaw hVac hU hSingle
    rw [hSub, Pi.sub_apply, hAdd, Pi.add_apply, ha, hsV, hMul]
    simp only [Pi.smul_apply]
    rw [hScale, exponential_scale]
    change S.wave n S.vac k = _ at hVac
    change S.wave n (U (S.expVec g)) k = p (D.value n k) • S.wave n (S.expVec g) k at hU
    rw [hU, hRaw, hVac]
    simp only [Pi.smul_apply, p, D, ShellObservable.number, Nat.floor_natCast, smul_smul]
    cases n with
    | zero =>
      have hZero : exponentialSector (0 : Amp) 0 k = exponentialSector g 0 k := by
        funext σ
        simp [exponentialSector]
      rw [hZero]
      simp only [q, hSingle, w, show (0 : ℕ) ≠ 1 by decide, dite_false, Pi.zero_apply,
        smul_zero, add_zero, pow_zero, mul_one]
      calc
        _ = (a-1) • exponentialSector g 0 k := by rw [sub_smul, one_smul]
        _ = _ := by rw [mul_div_cancel₀ _ (pow_ne_zero _ hξ₀)]
    | succ n =>
      have hZero : exponentialSector (0 : Amp) (n+1) k = 0 := by
        rw [← zero_smul ℂ g, exponential_scale, zero_pow (Nat.succ_ne_zero _), zero_smul]
        rfl
      rw [hZero, zero_add]
      cases n with
      | zero =>
        simp only [q, w, Nat.zero_add, dite_eq_left rfl] at hSingle ⊢
        rw [hSingle, rareSingleSector_exponential, pow_one, ← sub_smul]
        congr 1
        field_simp
      | succ n =>
        simp only [q, w, show n.succ.succ ≠ 1 by omega, dite_false, Pi.zero_apply] at hSingle ⊢
        rw [hSingle, smul_zero, sub_zero]
        congr 1
        rw [show n+1+1 = n+2 by omega, pow_add]
        ring
  have hGraph : Graph (E.power m) (U (S.expVec g)) (U z) := by
    apply (S.energy_graph (powerMeas m) _ _).mpr
    intro n
    filter_upwards [(S.energy_graph (powerMeas m) _ _).mp hz n,
      D.spectral_bounded S hp n (S.expVec g), D.spectral_bounded S hp n z] with k hz hu hw
    rw [hw, hu, hz, smul_comm]
  rw [show (s : ℂ) = ξ from rfl, hVec]
  refine ⟨ξ^2 • U z, graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hGraph)), ?_⟩
  have hU : ‖U‖ ≤ M := boundedNorm _ hp hM (fun e => hq _)
  have hUz : ‖U z‖ ≤ K := ((U.le_of_opNorm_le hU z).trans
    (mul_le_mul_of_nonneg_left hzB hM))
  rw [norm_smul, norm_pow, show ‖ξ‖ = s by simp [ξ, Real.norm_of_nonneg hs.1], mul_comm K]
  exact mul_le_mul_of_nonneg_left hUz (sq_nonneg _)

end QG.Scalar.Fields
