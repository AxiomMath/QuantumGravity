import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableLocalize
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open QG.Scalar.Measurements.Stations
local notation "Phase" => Space3 × Space3

private theorem frame_translated_section_iterated {Q : E × Phase → ℂ} (hI : IsOpen I)
    (hQ : ContDiffOn ℝ ∞ Q (I ×ˢ univ)) {p : E × Phase} (hp : p.1 ∈ I) (n : ℕ) :
    iteratedFDeriv ℝ n (fun w : Phase => Q (p.1, p.2 + w)) 0 =
      (iteratedFDeriv ℝ n Q p).compContinuousLinearMap
        (fun _ : Fin n => ContinuousLinearMap.inr ℝ E Phase) := by
  let L := ContinuousLinearMap.inr ℝ E Phase
  let U := I ×ˢ (univ : Set Phase)
  let A (q : E × Phase) := p + q
  let S := A ⁻¹' U
  have hA : ContDiff ℝ ∞ A := contDiff_const.add contDiff_id
  have hS : IsOpen S := (hI.prod isOpen_univ).preimage hA.continuous
  have hPre : L ⁻¹' S = univ := by
    apply eq_univ_of_forall
    intro w
    change (p + L w).1 ∈ I ∧ (p + L w).2 ∈ (univ : Set Phase)
    exact ⟨by simpa [L] using hp, mem_univ _⟩
  have hL0 : L 0 ∈ S := by
    change 0 ∈ L ⁻¹' S
    rw [hPre]
    exact mem_univ _
  have hQA : ContDiffOn ℝ ∞ (Q ∘ A) S := hQ.comp hA.contDiffOn (fun _ hq => hq)
  have he : (fun w : Phase => Q (p.1, p.2 + w)) = (Q ∘ A) ∘ L := by
    funext w
    rcases p with ⟨t, z⟩
    change Q (t, z + w) = Q (t + 0, z + w)
    rw [add_zero]
  have hDeriv := L.iteratedFDerivWithin_comp_right hQA hS.uniqueDiffOn
    (by rw [hPre]; exact uniqueDiffOn_univ) hL0 (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [hPre] at hDeriv
  rw [he, ← iteratedFDerivWithin_univ, hDeriv, iteratedFDerivWithin_of_isOpen n hS hL0]
  rw [show Q ∘ A = (fun q : E × Phase => Q (p + q)) from rfl,
    iteratedFDeriv_comp_add_left, L.map_zero, add_zero]


theorem FlightFrameSeparable.translated {F : E → Space3 → Space3 → ℂ} {G : Space3 → ℂ}
    (h : FlightFrameSeparable I F G) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {χ : Space3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ)
    (hzero : (0:Space3) ∉ tsupport χ) :
    let H := fun t (z w : Phase) => χ (z.2+w.2) * F t (z.1+w.1) (z.2+w.2)
    (∀ n, ContinuousOn (fun p : E × Phase => iteratedFDeriv ℝ n (H p.1 p.2) 0) (I ×ˢ univ)) ∧
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ t ∈ K, ∀ z, ∀ l d : ℝ, ∀ k : ℕ,
      PilotGrazingSymbolBounds l d k 0 0 T (H t z) := by
  dsimp only
  obtain ⟨hLocal, T, hT, hBound⟩ := h.localize hI hK hKI hχ hcomp hzero
  let Q (q : E × Phase) := χ q.2.2 * F q.1 q.2.1 q.2.2
  have hQ : ContDiffOn ℝ ∞ Q (I ×ˢ univ) := hLocal
  refine ⟨fun n => ?_, T, hT, ?_⟩
  · have hCont : ContinuousOn (iteratedFDeriv ℝ n Q) (I ×ˢ univ) :=
      ContinuousOn.continuousOn_iteratedFDeriv hQ (hI.prod isOpen_univ) (by simp)
    refine ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ E Phase)).continuous.comp_continuousOn hCont).congr ?_
    intro p hp
    exact frame_translated_section_iterated hI hQ hp.1 n
  · intro t ht z l d k
    have hSlice : ContDiff ℝ ∞ (fun w : Phase => Q (t, w)) :=
      contDiffOn_univ.mp (hQ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun w hw => show (t, w) ∈ I ×ˢ univ from ⟨hKI ht, hw⟩))
    have hAll (n : ℕ) (w : Phase) :
        ‖iteratedFDeriv ℝ n (fun u : Phase => Q (t, z + u)) w‖ ≤ T n := by
      have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun v : Phase => Q (t, v)) n z w
      exact (congrArg norm he).le.trans (hBound t ht n (z + w))
    refine ⟨hSlice.comp (contDiff_const.add contDiff_id), fun n w _ => hAll n w, ?_⟩
    intro n w _
    refine (hAll n w).trans ?_
    simp only [Pi.zero_apply, pow_zero, one_mul, zero_add]
    exact le_mul_of_one_le_right (hT n) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w)))

end QG.Scalar.Fields
