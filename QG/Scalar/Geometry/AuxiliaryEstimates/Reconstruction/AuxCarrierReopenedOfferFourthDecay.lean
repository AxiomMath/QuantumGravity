import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferHigherDecay

/-! Two exterior induction steps on the same reopened graph. -/

noncomputable section
open MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private wordAux_regular from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordEquation

set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

private def ExteriorPointWords (a : Aux) (n : ℕ) : Prop :=
  ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ x : Space3, T ≤ ‖x‖ →
    ∀ w : List Axis, w.length ≤ n → ∀ j,
      ‖spatialDifferentialWord (auxiliarySlot a j) w x‖ ≤ C / ‖x‖ ^ (w.length+1)

private def ExteriorCutoffWords (a : Aux) (n : ℕ) (η : ℝ) : Prop :=
  ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
    ∀ (r : ℝ) (z : Space3), R ≤ r → η ≤ ‖z‖ → ∀ w : List Axis, w.length = n →
      let d := cutAux (entranceBallCutoff z 0) (entranceSpatialAuxWord w (dilatedAux a r))
      auxiliaryValueL4 d + auxiliaryHessianL4 d ≤ C / r

private theorem exterior_local_of_cutoff {a : Aux} {n : ℕ} {η : ℝ}
    (ha : ∀ j, ContDiff ℝ (↑(2+n) : ℕ∞ω) (auxiliarySlot a j))
    (h : ExteriorCutoffWords a n η) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → η + 1/4 ≤ ‖z‖ →
      ∀ w : List Axis, w.length = n →
        auxiliaryLocalHessianL4 (entranceSpatialAuxWord w (dilatedAux a r)) z ≤ C/r := by
  obtain ⟨R,C,hR,hC,hCut⟩ := h
  obtain ⟨K,hK,hCover⟩ := exists_auxiliaryLocalHessianL4_le
  refine ⟨R,K*C,hR,by positivity,fun r z hr hz w hw => ?_⟩
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (entranceSpatialAuxWord w (dilatedAux a r)) j) :=
    wordAux_regular w (fun l => by
      rw [funext (auxiliarySlot_dilatedAux _ _ _), hw]
      exact (ha l).comp (contDiff_id.const_smul r)) j
  have hBound (y : Space3) (hy : η ≤ ‖y‖) :
      auxiliaryHessianL4 (cutAux (entranceBallCutoff y 0) (entranceSpatialAuxWord w (dilatedAux a r))) ≤ C/r := by
    refine (le_add_of_nonneg_left ?_).trans (hCut r y hr hy w hw)
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact (hCover hb (η := η) z (by linarith) hBound).trans_eq (by ring)

private theorem exterior_point_succ {a : Aux} {n : ℕ} {η : ℝ} (hη : 0 < η)
    (ha : ∀ j, ContDiff ℝ (↑(2+n) : ℕ∞ω) (auxiliarySlot a j))
    (hPrev : ExteriorPointWords a n) (h : ExteriorCutoffWords a n η) :
    ExteriorPointWords a (n+1) := by
  classical
  obtain ⟨T,B,hT,hB,hPrev⟩ := hPrev
  obtain ⟨R,C,hR,hC,h⟩ := h
  have hNext (u : Fin n → Axis) :
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Space3, η * R ≤ ‖x‖ → ∀ j i,
        ‖spatialDifferentialWord (auxiliarySlot a j) (i :: List.ofFn u) x‖ ≤ C' / ‖x‖ ^ (n+2) := by
    have hu : (List.ofFn u).length = n := List.length_ofFn
    have hReg (j : AuxiliarySlot) :
        ContDiff ℝ (↑(2+(List.ofFn u).length) : ℕ∞ω) (auxiliarySlot a j) := by rw [hu]; exact ha j
    simpa only [hu] using reopenedOffer_next_decay_of_annular (List.ofFn u) hReg hη hR hC
      (fun r z hr hz => h r z hr hz.ge _ hu)
  choose C' hC' hNext using hNext
  let D := ∑ u : Fin n → Axis, C' u
  have hD : 0 ≤ D := Finset.sum_nonneg fun u _ => hC' u
  refine ⟨max T (η*R),B+D,hT.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx w hw j
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact (hPrev x ((le_max_left _ _).trans hx) w (by omega) j).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · cases w with
    | nil => simp at heq
    | cons i w =>
      have hw' : w.length = n := by simpa only [List.length_cons] using Nat.succ.inj heq
      let u : Fin n → Axis := fun k => w.get (Fin.cast hw'.symm k)
      have he : List.ofFn u = w := by
        apply List.ext_getElem
        · simpa using hw'.symm
        · intro l hl hr
          simp only [List.getElem_ofFn]
          rfl
      have hB' : C' u ≤ B+D :=
        (Finset.single_le_sum (fun k _ => hC' k) (Finset.mem_univ u)).trans
          (le_add_of_nonneg_left hB)
      rw [List.length_cons, hw', ← he]
      exact (hNext u x ((le_max_right _ _).trans hx) j i).trans
        (div_le_div_of_nonneg_right hB' (by positivity))

private theorem reopenedOffer_word_step {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (m : ℕ) (hm : m+1 ≤ 17) {η Rback Bback : ℝ} (hη : 1 ≤ η) (hBback : 0 ≤ Bback)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularWordBackground c v (Z θ) t r x (m+2) (Bback/r))
    (hPoint : ExteriorPointWords (A θ) (m+1)) (hCut : ExteriorCutoffWords (A θ) m η) :
    ExteriorPointWords (A θ) (m+2) ∧ ExteriorCutoffWords (A θ) (m+1) (η+1/4) := by
  have ha {n : ℕ} (hn : n ≤ 20) (j : AuxiliarySlot) :
      ContDiff ℝ n (auxiliarySlot (A θ) j) := (hAux θ j).of_le (by exact_mod_cast hn)
  have hPrevious := hPoint
  obtain ⟨T,B,_,hB,hPoint'⟩ := hPrevious
  obtain ⟨R₀,C₀,_,hC₀,hLocal⟩ := exterior_local_of_cutoff (ha (by omega)) hCut
  have hη' : 1 ≤ η+1/4 := by linarith
  have hSrc := reopenedOffer_exteriorWordSourcePrice hv hAux hWeak θ hOld m hm hη'
    hB hC₀ hBback hBack hPoint' hLocal
  have hNext : ExteriorCutoffWords (A θ) (m+1) (η+1/4) :=
    exterior_cutoffWords_of_source (ha (by omega)) hη' hSrc hB (fun x hx w hw => by simpa only [hw] using hPoint' x hx w hw.le)
  exact ⟨exterior_point_succ (zero_lt_one.trans_le hη') (ha (by omega)) hPoint hNext,hNext⟩

/-- Ordered Cartesian derivatives of every auxiliary slot of the actual
reopened graph have sharp exterior decay through order four. The constants
are uniform in the exterior point, the word, and the slot, at fixed phase. -/
theorem CarrierOfferFourierReopening.auxiliary_sharp_through_four {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {q : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I q) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y))) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ 4 → ∀ j,
        ‖spatialDifferentialWord (auxiliarySlot (F.auxiliary θ) j) w x‖ ≤ C / ‖x‖ ^ (w.length+1) := by
  obtain ⟨Rb,Bb,_,hBb,hBack₂⟩ := exists_reopenedOffer_annularSecondBackground hFlight ht hv hOld
  obtain ⟨T₁,C₁,hT₁,hC₁,hPoint₁⟩ := F.auxiliary_sharp_end hJ hv θ hOld hBb
    (fun r x hr hx => (hBack₂ r x hr hx).first)
  obtain ⟨T₂,C₂,_,_,hPoint₂⟩ :=
    F.auxiliary_sharp_second_of_background hJ hv θ hOld (Rback := Rb) hBb hBack₂
  have hPoint : ExteriorPointWords (F.auxiliary θ) 2 := by
    refine ⟨max T₁ T₂,max C₁ C₂,hT₁.trans (le_max_left _ _),hC₁.trans (le_max_left _ _),?_⟩
    intro x hx w hw j
    have h₁ := hPoint₁ x ((le_max_left _ _).trans hx) j
    have h₂ := hPoint₂ x ((le_max_right _ _).trans hx) j
    rcases w with _ | ⟨i,w⟩
    · simpa using h₁.1.trans (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg x))
    · rcases w with _ | ⟨k,w⟩
      · change ‖partialD (auxiliarySlot (F.auxiliary θ) j) i x‖ ≤ max C₁ C₂ / ‖x‖^2
        exact (h₁.2 i).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · have he : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
        subst w
        change ‖partialD (partialD (auxiliarySlot (F.auxiliary θ) j) k) i x‖ ≤ max C₁ C₂ / ‖x‖^3
        exact (h₂ k i).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨R₁,B₁,hR₁,hB₁,hCut₁⟩ := reopenedOffer_sharp_commuted_annular_L4 hv F.auxiliary_regular
    F.residual θ hOld (fun j => (F.auxiliary_spatial_energy θ j).1) hBb hBack₂ hC₁ hPoint₁
  have hCut : ExteriorCutoffWords (F.auxiliary θ) 1 1 := by
    refine ⟨R₁,B₁,hR₁,hB₁,?_⟩
    intro r z hr hz w hw
    rcases w with _ | ⟨k,w⟩
    · simp at hw
    · have he : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      subst w
      exact hCut₁ r z hr hz k
  obtain ⟨R₃,B₃,_,hB₃,hBack₃⟩ := exists_reopenedOffer_annularWordBackground hFlight ht hv hOld 3
  obtain ⟨hPoint₃,hCut₂⟩ := reopenedOffer_word_step hv F.auxiliary_regular F.residual θ hOld 1
    (by decide) le_rfl hB₃ (Rback := R₃) hBack₃ hPoint hCut
  obtain ⟨R₄,B₄,_,hB₄,hBack₄⟩ := exists_reopenedOffer_annularWordBackground hFlight ht hv hOld 4
  exact (reopenedOffer_word_step hv F.auxiliary_regular F.residual θ hOld 2 (by decide)
    (by norm_num) hB₄ (Rback := R₄) hBack₄ hPoint₃ hCut₂).1

end QG.Scalar.Geometry.AuxiliaryPrice
