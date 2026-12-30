import QG.Scalar.Laboratory.Newton.Probes.NewtonHitArc
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens

/-! A finite menu of high-occupation projections at each dyad works
for every sufficiently close centre and every joint fluctuation. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One finite detector menu works for every incident family
with a fixed positive overlap along one of the countably many
dilated test modes. The choice precedes the joint fluctuation. -/
theorem newton_hit_detectors_of_modes (c : Constants) {M : Set Amp} (hM : M.Countable)
    (modes : ∀ e ∈ M, Annular e ∧ pairAmp e e = 1) :
    ∃ G : ℕ → Set (Op completedHilbert),
      (∀ j, (G j).Finite ∧ ∀ P ∈ G j, IsStarProjection P ∧
        P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
        ∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) ∧
      ∀ e ∈ M, ∀ m > (0:ℝ), ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D → ∀ q : ℕ,
        ∀ᶠ L : ℝ in atTop, ∀ j, a * L ≤ r j → r j ≤ b * L →
        ∀ f : Amp, Amplitude f → normAmp f ≤ D * L ^ (1 / 4 : ℝ) →
          m ≤ |(pairAmp (dilate L f) (dilate L e)).re| →
          ∃ P ∈ G j, ∀ v : completedHilbert.E,
            (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
            ‖v‖ ≤ 1 →
            let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
            ‖u - P u‖ ≤ (L^q)⁻¹ := by
  classical
  obtain ⟨E,hE,screen⟩ := newton_hit_screens_of_modes c hM modes
  let e (j : ℕ) (g : ↥(E j)) (_ : Fin 1) := g.val
  have he (j : ℕ) (g : ↥(E j)) (i : Fin 1) : Amplitude (e j g i) :=
    (hE j _ g.property).1.1
  have ho (j : ℕ) (g : ↥(E j)) (i k : Fin 1) :
      pairAmp (e j g i) (e j g k) = if i = k then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i k)]
    exact (hE j _ g.property).2.1
  let P (j : ℕ) (g : ↥(E j)) :=
    1 - newton_hit_occupation_cut completedSectors (e j g) (he j g) (ho j g) ⌊r j⌋₊
  refine ⟨fun j => range (P j),?_,?_⟩
  · intro j
    refine ⟨finite_range _,?_⟩
    rintro _ ⟨g,rfl⟩
    exact ⟨newton_hit_occupation_complement_star _ _ _ _,
      newton_hit_occupation_complement_number _ _ _ c (show 0 ≤ r j by unfold r; positivity),
      newton_hit_detector (e j g) (he j g) (ho j g) (fun _ => (hE j _ g.property).2.2) _⟩
  · intro mode hm δ hδ a b D ha hb hD q
    filter_upwards [screen mode hm δ hδ a b D ha hb hD, newton_hit_incident c (half_pos hδ) hb q]
      with L pick suppress
    intro j hlo hhi f hf hD' margin
    obtain ⟨g,hg,hOverlap⟩ := pick j hlo hhi f hf hD' margin
    let x : ↥(E j) := ⟨g,hg⟩
    refine ⟨P j x,mem_range_self _,?_⟩
    intro v hv hv' u
    have hs := suppress (show 0 ≤ r j by unfold r; positivity) hhi
      (e j x) (he j x) (ho j x) 0 hf hOverlap v hv hv'
    change ‖u - (u - newton_hit_occupation_cut completedSectors
      (e j x) (he j x) (ho j x) ⌊r j⌋₊ u)‖ ≤ _
    rw [sub_sub_cancel]
    exact hs

/-- The scale and the centre select one detector before the vector
and the subsequent partial rotation are tested. -/
theorem newton_hit_detectors (c : Constants) :
    ∃ G : ℕ → Set (Op completedHilbert),
      (∀ j, (G j).Finite ∧ ∀ P ∈ G j, IsStarProjection P ∧
        P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
        ∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0:ℝ), ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D → ∀ q : ℕ,
          ∀ᶠ L : ℝ in atTop, ∀ j, a * L ≤ r j → r j ≤ b * L →
          ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
            normAmp f ≤ D * L ^ (1 / 4 : ℝ) → normAmp (toEnergy c f - y) ≤ η →
            ∃ P ∈ G j, ∀ v : completedHilbert.E,
              (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
              ‖v‖ ≤ 1 →
              let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
              ‖u - P u‖ ≤ (L^q)⁻¹ := by
  obtain ⟨M,hM,modes,test⟩ := newton_hit_modes c
  obtain ⟨G,hG,detect⟩ := newton_hit_detectors_of_modes c hM modes
  refine ⟨G,hG,?_⟩
  intro y hy hy₀
  obtain ⟨e,he,m,hm,η,hη,margin⟩ := test y hy hy₀
  refine ⟨η,hη,?_⟩
  intro a b D ha hb hD q
  filter_upwards [detect e he m hm a b D ha hb hD q, eventually_gt_atTop (0:ℝ)] with L pick hL
  intro j hlo hhi f hf he' hSize hClose
  exact pick j hlo hhi f hf hSize (margin f hf he' hClose L hL)

end QG.Scalar.Laboratory
