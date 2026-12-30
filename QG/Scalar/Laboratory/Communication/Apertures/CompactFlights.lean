import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Scalar.Laboratory.Communication.Apertures.PacketMap

/-! Compact tests for the complete position-dependent ordinary itinerary
of a finite family of countable preparations. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private dialFlow_continuous from QG.Scalar.Laboratory.Communication.WorkingSpace.PreflightLists
open private dialOp_exp_ae from QG.Scalar.Laboratory.Communication.Controllers.DialFlow

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {I : Type} [Finite I]

/-- A single fibre packet at unit scale, including its two signed waits. -/
def unitFlightColumn (E : Envelopes) (d : Op x.H) (v : x.H.E)
    (p : Op x.H × ℝ × ℝ) : FrameSpace x.H :=
  dialFlow x 0 d p.2.2 (p.1.compLp (dialFlow x 0 d (p.2.1 + 1) (packetMap x E 0 v)))

private theorem unitFlightColumn_continuous (E : Envelopes) (d : Op x.H) (v : x.H.E) :
    Continuous (unitFlightColumn E d v) := by
  have hR : Continuous (fun C : Op x.H => C.compLpL 2 (volume : Measure Forty)) :=
    ((ContinuousLinearMap.id ℂ (Op x.H)).compLpL₂ 2 volume).continuous
  have ht := dialFlow_continuous x 0 d
  exact (ht.comp continuous_snd.snd).clm_apply ((hR.comp continuous_fst).clm_apply
    ((ht.comp (continuous_snd.fst.add continuous_const)).clm_apply continuous_const))

private theorem unitFlightColumn_zero (E : Envelopes) (d : Op x.H) (v : x.H.E)
    (p : Op x.H × ℝ × ℝ) :
    ∀ᵐ X ∂volume, packet E 0 X = 0 → unitFlightColumn E d v p X = 0 := by
  let f := packetMap x E 0 v
  let u := dialFlow x 0 d (p.2.1 + 1) f
  let r := p.1.compLp u
  let q (a : ℝ) := -Complex.I * (a / physicalS 0 : ℝ)
  filter_upwards [dialOp_exp_ae (j := 0) d (q p.2.2) r, p.1.coeFn_compLp u,
    dialOp_exp_ae (j := 0) d (q (p.2.1 + 1)) f, packetMap_ae E 0 v] with X h₁ h₂ h₃ h₄ hX
  change unitFlightColumn E d v p X = _ at h₁
  change r X = _ at h₂
  change u X = _ at h₃
  change f X = _ at h₄
  rw [h₁, h₂, h₃, h₄, hX, zero_smul, map_zero, map_zero, map_zero]

private theorem unitFlightColumn_norm (E : Envelopes) {d : Op x.H} (hd : IsSelfAdjoint d)
    (v : x.H.E) {p : Op x.H × ℝ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    ‖unitFlightColumn E d v p‖ ≤ ‖v‖ := by
  rw [unitFlightColumn, dialFlow_norm d hd]
  refine (p.1.norm_compLp_le _).trans ?_
  rw [dialFlow_norm d hd, LinearIsometry.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hp

/-- Only finitely many columns need uniform approximation. The given
pulse probabilities pay for the rest, uniformly in the row and dates. -/
theorem exists_compact_flights (E : Envelopes) {d : Op x.H} (hd : IsSelfAdjoint d)
    (τ : I → State x.H) {V : Set (Op x.H)} (hV : IsCompact V)
    (hNorm : ∀ Q ∈ V, ‖Q‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set (FrameSpace x.H)) (δ : ℝ), IsCompact K ∧
      (∀ u ∈ K, ∀ᵐ X ∂volume, packet E 0 X = 0 → u X = 0) ∧ 0 < δ ∧
      ∀ (H : Hilbert) (B : FrameSpace x.H →L[ℂ] H.E), (∀ u, ‖B u‖ ≤ 2 * ‖u‖) →
        (∀ u ∈ K, ‖B u‖ ≤ δ) → ∀ s : I, ∀ Q ∈ returns V,
        ∀ t ∈ Icc (-1 : ℝ) 4, ∀ h : ℝ, |h| ≤ 5 →
          (∑' i, ENNReal.ofReal (‖B (unitFlightColumn E d ((τ s).vec i) (Q,t,h))‖ ^ 2)) ≤
            ENNReal.ofReal ε := by
  let mass (s : I) (i : ℕ) := ENNReal.ofReal (‖(τ s).vec i‖ ^ 2)
  have hTail (s : I) : ∀ᶠ F : Finset ℕ in atTop,
      (∑' i : {i // i ∉ F}, mass s i) < ENNReal.ofReal (ε / 8) := by
    have hm : (∑' i, mass s i) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (τ s).trace_one.summable]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.tendsto_tsum_compl_atTop_zero hm).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨F, hTail⟩ := (eventually_all.mpr hTail).exists
  let δ := Real.sqrt (ε / 2 / ((F.card : ℝ) + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let D := returns V ×ˢ Icc (-1 : ℝ) 4 ×ˢ Icc (-5 : ℝ) 5
  let K := ⋃ s, ⋃ i ∈ F, unitFlightColumn E d ((τ s).vec i) '' D
  have hD : IsCompact D := (returns_compact hV).prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K, δ, isCompact_iUnion fun s => F.finite_toSet.isCompact_biUnion
    (fun i _ => hD.image (unitFlightColumn_continuous E d ((τ s).vec i))), ?_, hδ, ?_⟩
  · intro u hu
    obtain ⟨s, hs⟩ := mem_iUnion.mp hu
    obtain ⟨i, _, p, _, rfl⟩ := mem_iUnion₂.mp hs
    exact unitFlightColumn_zero _ _ _ _
  intro H B hB hSmall s Q hQ t ht h hh
  let f (i : ℕ) := unitFlightColumn E d ((τ s).vec i) (Q,t,h)
  let a (i : ℕ) := ENNReal.ofReal (‖B (f i)‖^2)
  have hHead : (∑ i ∈ F, a i) ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ∑ _ ∈ F, ENNReal.ofReal (δ ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
        have hMem : f i ∈ K := mem_iUnion.mpr ⟨s, mem_iUnion₂.mpr
          ⟨i, hi, (Q,t,h), ⟨hQ, ht, abs_le.mp hh⟩, rfl⟩⟩
        exact pow_le_pow_left₀ (norm_nonneg _) (hSmall _ hMem) 2
      _ = ENNReal.ofReal ((F.card : ℝ) * δ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg δ)]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show δ ^ 2 = ε / 2 / ((F.card : ℝ) + 1) from Real.sq_sqrt (by positivity)]
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hRest : (∑' i : {i // i ∉ F}, a i) ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ∑' i : {i // i ∉ F}, ENNReal.ofReal 4 * mass s i := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        have hf : ‖f i‖ ≤ ‖(τ s).vec i‖ :=
          unitFlightColumn_norm E hd _ (p := (Q,t,h)) (returns_norm hNorm Q hQ)
        have hBound := (hB (f i)).trans (mul_le_mul_of_nonneg_left hf zero_le_two)
        unfold mass
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans_eq (by ring))
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (ε / 8) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hTail s).le _
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]; congr 1; ring
  change (∑' i, a i) ≤ _
  rw [← ENNReal.sum_add_tsum_compl F a]
  exact (add_le_add hHead hRest).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

end QG.Scalar.Measurements.Laboratory
