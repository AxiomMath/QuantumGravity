import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContactShift
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTranslate
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand

/-! Summing spectator blocks gives the translated cubic pairing on finite
total count, with the physical Fourier normalization. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

open private countOuterRow countMiddleTranslate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private hitTranslate_lower_sum from QG.Scalar.Laboratory.Newton.Probes.NewtonHitTranslate
open private hitLower_block_right from QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {N : ℕ} (C : WickVertexCubeFamily N) (l : Fin 3 → WickVertexCubeLabel N)

private abbrev hitCubeMiddle (ħ : ℝ) (cap : ℕ) (F : ℕ → ℝ) :=
  countMiddleTranslate completedSectors ħ
    (relativeEntry_countMiddle (wickVertexCubeColumns C l completedSectors) cap
      (wickVertexCubeSlot l 1) F)

private abbrev hitContactBlock (ħ : ℝ) (cap : ℕ) (F : ℕ → ℝ)
    (u v : completedHilbert.E) (n m : ℕ) (b : Space3) : ℂ :=
  ⟪countOuterRow completedSectors n (C.amplitude (l 0)) u b,
    hitCubeMiddle C l ħ cap F b (countOuterRow completedSectors m (C.amplitude (l 2)) v b)⟫_ℂ

private abbrev hitContactKernel (ħ : ℝ) (r cap : ℕ) (F : ℕ → ℝ)
    (u v : completedHilbert.E) (b : Space3) : ℂ :=
  ⟪newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 0))) u,
    hitCubeMiddle C l ħ cap F b
      (newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 2))) v)⟫_ℂ

private theorem hit_contact_block_integrable {ħ : ℝ} (hħ : ħ ≠ 0)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (u v : completedHilbert.E) (n m : ℕ) :
    Integrable (hitContactBlock C l ħ cap F u v n m) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hSup (j : Fin 3) : ∃ M : ℝ, ∀ a, ∀ᵐ k ∂volume, ‖C.mode (l j) k a‖ ≤ M := by
    let b := l j
    obtain ⟨M, _, hM⟩ := wickVertexCubeMode_uniform (C.patch b.cell)
      (by positivity : 0 < (2 : ℝ)^b.ring * (1 / (N : ℝ))) b.cell.val b.spin
    exact ⟨M, fun a => ae_of_all _ fun k => hM b.cosine k a⟩
  obtain ⟨Mf, hMf⟩ := hSup 0
  obtain ⟨Mg, hMg⟩ := hSup 2
  exact (relativeEntry_countPhysical_contact completedSectors hħ
    (wickVertexCubeColumns C l completedSectors) cap (wickVertexCubeSlot l 1) F hF n m
    (C.amplitude (l 0)) (C.amplitude (l 2)) hMf hMg u v).1

set_option maxHeartbeats 1000000 in
private theorem hit_contact_kernel_sum {ħ : ℝ} (hħ : ħ ≠ 0)
    (r cap : ℕ) (F : ℕ → ℝ) (u v : completedHilbert.E) (b : Space3) :
    hitContactKernel C l ħ r cap F u v b =
      ∑ m ∈ Finset.range (r - 1), hitContactBlock C l ħ cap F u v (m + 1) m b := by
  let H (n m : ℕ) := hitContactBlock C l ħ cap F u v n m b
  have hOff (n m : ℕ) (hn : n ≠ m + 1) : H n m = 0 :=
    newton_hit_contact_cross_zero (wickVertexCubeModes C l) (fun _ => C.amplitude _)
      (wickVertexCubeModes_pair C l) hħ cap (wickVertexCubeSlot l 1) F n m hn
      (C.amplitude (l 0)) (C.amplitude (l 2)) u v b
  have hSum (m : ℕ) : (∑ n ∈ Finset.range r, H n m) =
      if m + 1 < r then H (m + 1) m else 0 := by
    by_cases hm : m + 1 < r
    · rw [ite_eq_left hm]
      exact Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hm) fun n _ hn => hOff n m hn
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun n hn => hOff n m fun he => hm (he ▸ Finset.mem_range.mp hn)
  change ⟪newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 0))) u,
    hitCubeMiddle C l ħ cap F b (newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 2))) v)⟫_ℂ = _
  rw [hitTranslate_lower_sum, hitTranslate_lower_sum, map_sum, inner_sum]
  simp_rw [sum_inner]
  change (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range r, H n m) =
    ∑ m ∈ Finset.range (r - 1), H (m + 1) m
  simp_rw [hSum]
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The clipped translated cubic contact is integrable in the spatial
translation parameter for every pair of physical input vectors. -/
theorem newton_hit_contact_integrable {ħ : ℝ} (hħ : ħ ≠ 0)
    (r cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (u v : completedHilbert.E) :
    Integrable (fun b : Space3 =>
      ⟪newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 0))) u,
        countMiddleTranslate completedSectors ħ
          (relativeEntry_countMiddle (wickVertexCubeColumns C l completedSectors) cap
            (wickVertexCubeSlot l 1) F) b
          (newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 2))) v)⟫_ℂ) := by
  change Integrable (hitContactKernel C l ħ r cap F u v)
  rw [funext (hit_contact_kernel_sum C l hħ r cap F u v)]
  exact integrable_finsetSum _ fun m _ => hit_contact_block_integrable C l hħ cap F hF u v (m + 1) m

private theorem hit_contact_left_zero (r n : ℕ) (hn : ¬n < r)
    {u : completedHilbert.E} (hu : newtonHitQ r u = u) (b : Space3) :
    countOuterRow completedSectors n (C.amplitude (l 0)) u b = 0 := by
  have h := hitLower_block_right n r (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b)
  rw [ite_eq_right hn] at h
  have he := DFunLike.congr_fun h u
  change relativeEntry_countAnnihilation completedSectors n
    (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b) (newtonHitQ r u) = 0 at he
  rwa [hu] at he

set_option maxHeartbeats 1000000 in
/-- On a finite total output cut the spectator-number sum reduces to the
integral of the two clipped translated annihilations and the translated
middle creator. -/
theorem newton_hit_contact_sum {ħ : ℝ} (hħ : ħ ≠ 0)
    (r cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (u v : completedHilbert.E)
    (hu : newtonHitQ r u = u) :
    (∑' m, wickVertexCubeTranslatedForm C l completedSectors ħ m cap F u v) =
      (∫ b, ⟪newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 0))) u,
        countMiddleTranslate completedSectors ħ
          (relativeEntry_countMiddle (wickVertexCubeColumns C l completedSectors) cap
            (wickVertexCubeSlot l 1) F) b
          (newtonHitLower r (newtonHitTranslate_valid b (C.amplitude (l 2))) v)⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ) := by
  change (∑' m, wickVertexCubeTranslatedForm C l completedSectors ħ m cap F u v) =
    (∫ b, hitContactKernel C l ħ r cap F u v b) / ((2 * Real.pi)^3 : ℝ)
  rw [tsum_eq_sum (s := Finset.range (r - 1)), funext (hit_contact_kernel_sum C l hħ r cap F u v),
    integral_finsetSum _ (fun m _ => hit_contact_block_integrable C l hħ cap F hF u v (m + 1) m),
    Finset.sum_div]
  · rfl
  · intro m hm
    have hm' : ¬m + 1 < r := by
      simp only [Finset.mem_range] at hm
      omega
    change (∫ b, hitContactBlock C l ħ cap F u v (m + 1) m b) / ((2 * Real.pi)^3 : ℝ) = 0
    have he (b : Space3) : hitContactBlock C l ħ cap F u v (m + 1) m b = 0 := by
      unfold hitContactBlock
      rw [hit_contact_left_zero C l r (m + 1) hm' hu b, inner_zero_left]
    simp only [he, integral_zero, zero_div]

end QG.Scalar.Laboratory
