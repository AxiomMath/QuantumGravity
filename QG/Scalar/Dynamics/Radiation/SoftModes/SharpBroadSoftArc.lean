import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc

/-! The near profiles are constant along a sufficiently small opening arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false

private theorem broad_soft_retained {d j : ℕ} {z : Bool} {l : ℝ} {M T : Finset ℕ}
    (hl : 1 ≤ l) (hm : r j^(2/3 : ℝ) ≤ l^(98/100 : ℝ))
    (h : OpeningRetained d j z l M T) :
    Disjoint M T ∧ (∀ i ∈ M, r (d+i) < l^(102/100 : ℝ)) ∧
      ∀ i, i ∈ M ∪ T ↔ Nat.sqrt (d+i) % 2 = z.toNat ∧
        l^(98/100 : ℝ) ≤ r (d+i) ∧ r (d+i) ≤ l^32 := by
  obtain ⟨I, hI, hM, hT⟩ := h
  have near (i : ℕ) : i ∈ M ↔ i ∈ I ∧ r (d+i) < l^(102/100 : ℝ) ∧ l^(98/100 : ℝ) ≤ r (d+i) := by
    rw [hM]
    simp only [Finset.mem_filter, and_assoc]
  have far (i : ℕ) : i ∈ T ↔ i ∈ I ∧ l^(102/100 : ℝ) ≤ r (d+i) := by
    rw [hT, Finset.mem_filter]
  have hOrder : l^(98/100 : ℝ) ≤ l^(102/100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine ⟨Finset.disjoint_left.mpr ?_, fun i hi => ((near i).mp hi).2.1, ?_⟩
  · intro i hiM hiT
    exact ((near i).mp hiM).2.1.not_ge ((far i).mp hiT).2
  · intro i
    rw [Finset.mem_union, near i, far i]
    constructor
    · rintro (⟨hi, _, hLower⟩ | ⟨hi, hFar⟩)
      · obtain ⟨hRaw, hUpper⟩ := (hI i).mp hi
        exact ⟨hRaw.1, hLower, hUpper⟩
      · obtain ⟨hRaw, hUpper⟩ := (hI i).mp hi
        exact ⟨hRaw.1, hOrder.trans hFar, hUpper⟩
    · rintro ⟨hColour, hLower, hUpper⟩
      have hi := (hI i).mpr ⟨⟨hColour, hm.trans hLower⟩, hUpper⟩
      by_cases hNear : r (d+i) < l^(102/100 : ℝ)
      · exact Or.inl ⟨hi, hNear, hLower⟩
      · exact Or.inr ⟨hi, le_of_not_gt hNear⟩

theorem broad_soft_arc {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hx : BroadEntry c L b x)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) :
    ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (I : Finset ℕ),
      (∀ i, i ∈ I ↔ Nat.sqrt (w.d+i) % 2 = z.toNat ∧
        (L n)^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ (L n)^32) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ m,
        HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L n • f n u)))
          (ampLp (weightAmp (labelWeight m) (middleSpeed C w I hl (h.valid n t)))) t := by
  obtain ⟨ε, hε, hPlateau⟩ := broad_soft_plateau C w hδ ha
  obtain ⟨A, _, hSize⟩ := hx.input.size 2
  have hPrice : Tendsto (fun n => (2*A)^2 * ((b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul ((2*A)^2)
  filter_upwards [h.motion, h.growth 2, hSize, hPrice.eventually_le_const hε, hm]
    with n ⟨hl, M, T, hRet, hMotion⟩ hGrowth hSize hPrice hm
  obtain ⟨hDisjoint, hNear, hMembers⟩ := broad_soft_retained hl hm hRet
  refine ⟨hl, M ∪ T, hMembers, ?_⟩
  intro t ht m
  have hNorm : normAmp (weightAmp (labelWeight 2) (f n t)) ≤ (2*A)*|b n| :=
    (hGrowth t ht).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSize (by norm_num))
  have hScale : (L n)^(102/100 : ℝ) ≤ (L n)^5 := by
    rw [← Real.rpow_natCast (L n) 5]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hSoft (i : ℕ) (hi : i ∈ M) :
      broadNearDirection C w δ a (j n) hl (h.valid n t) i =
        newtonCubicVelocity C w i hl (h.valid n t) := by
    have hStage : w.J i ≤ (W.stage ((L n)^5) : ℝ) := by
      rw [hw.index]
      exact Nat.cast_le.mpr (W.increasing ((hNear i hi).le.trans hScale))
    apply hPlateau hl i (j n) (h.valid n t) (h.weighted n t 2)
    calc
      _ ≤ ((2*A)*|b n|)^2 * (1 + (W.stage ((L n)^5) : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2)
          (add_le_add le_rfl hStage) (by positivity [(w.stage i).1]) (sq_nonneg _)
      _ = (2*A)^2 * ((b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) := by
        rw [mul_pow, sq_abs, mul_assoc]
      _ ≤ ε := hPrice
  have hSpeed : openingSpeed C w δ a (j n) M T hl (h.valid n t) =
      middleSpeed C w (M ∪ T) hl (h.valid n t) := by
    unfold openingSpeed middleSpeed
    rw [Finset.sum_union hDisjoint]
    congr 1
    exact Finset.sum_congr rfl hSoft
  simpa only [hSpeed] using (hMotion t ht).2 m

end QG.Scalar.Dynamics.Radiation
