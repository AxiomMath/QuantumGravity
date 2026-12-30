import QG.Scalar.Geometry.Flow.CutExtension
import Mathlib.Topology.Order.IntermediateValue

/-! A signed interior estimate prevents the bounded cutoff continuation
from leaving the physical ball. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1300000

private theorem stay_below_level {g : ℝ → ℝ} {T b : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (h₀ : g 0 < b)
    (himp : ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc 0 t, g s ≤ b) → g t < b) :
    ∀ t ∈ Icc 0 T, g t < b := by
  intro t ht
  by_contra! hgt
  let S := Icc 0 T ∩ g ⁻¹' {b}
  have hpre {u : ℝ} (hu : u ∈ Icc 0 T) (hub : b ≤ g u) :
      ∃ s ∈ Icc 0 u, g s = b := by
    have hs : Icc (0 : ℝ) u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
    exact intermediate_value_Icc hu.1 (hg.mono hs) ⟨h₀.le, hub⟩
  obtain ⟨v, hv, hvb⟩ := hpre ht hgt
  have hS : S.Nonempty := ⟨v, ⟨hv.1, hv.2.trans ht.2⟩, hvb⟩
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ha, ham⟩ := hk.exists_isMinOn hS continuous_id.continuousOn
  have hab : g a = b := ha.2
  have ha₀ : 0 < a := by
    have halen : 0 ≤ a := ha.1.1
    by_contra! hna
    have he : a = 0 := le_antisymm hna halen
    exact h₀.ne (he ▸ hab)
  have hlow (s : ℝ) (hs : s ∈ Icc 0 a) : g s ≤ b := by
    by_contra! hsb
    obtain ⟨u, hu, hub⟩ := hpre ⟨hs.1, hs.2.trans ha.1.2⟩ hsb.le
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans (hs.2.trans ha.1.2)⟩, hub⟩
    have hmin : a ≤ u := ham huS
    have hsa := le_antisymm hs.2 (hmin.trans hu.2)
    exact hsb.ne (hsa ▸ hab).symm
  exact (himp a ⟨ha₀, ha.1.2⟩ hlow).ne hab

/-- A uniform interior estimate for shorter signed Galerkin solutions
continues the cutoff solution through the entire signed time interval. The
initial radius is fixed before the frequency cutoff is chosen. -/
theorem PhaseGradient.cut_continue {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∀ {r T : ℝ} {y : Amp} (n : ℕ),
      0 < r → r ≤ r₀ → 0 < T → inBall (r / 2) y →
      (∀ t, 0 < t → t ≤ T → ∀ f,
        solves r (fun z => energyCutoff n (G.grad z)) (energyCutoff n y) f t →
        (∀ s, |s| ≤ t → energyCutoff n (f s) =ᵐ[volume] f s) →
        ∀ s, |s| ≤ t → xNorm 2 (f s) ≤ r / 2) →
      ∃ f, solves r (fun z => energyCutoff n (G.grad z)) (energyCutoff n y) f T ∧
        ∀ s, |s| ≤ T → energyCutoff n (f s) =ᵐ[volume] f s := by
  obtain ⟨r₀, hr₀, hr₀G, σ, hσ, hsolve⟩ := G.cutVector_extension
  refine ⟨r₀, hr₀, hr₀G, ?_⟩
  intro r T y n hr hrR hT hy hestimate
  have hTbig : 0 < T + 1 := by linarith
  obtain ⟨q, hq₀, hq⟩ := hsolve n (coordinates 2 (energyCutoff n y)) hTbig
  obtain ⟨f, hf₀, hsupp, hcoord⟩ := G.cutFlow_phase_realize n hy.1 hq₀ hTbig hq
  have hbig {t : ℝ} (ht : |t| ≤ T) : t ∈ Ioo (-(T + 1)) (T + 1) := by
    obtain ⟨ha, hb⟩ := abs_le.mp ht
    exact ⟨by linarith, by linarith⟩
  have hnorm {t : ℝ} (ht : |t| ≤ T) : xNorm 2 (f t) = phaseXTwo (q t) := by
    rw [← phaseXTwo_coordinates ((hsupp t).1 2), hcoord t (hbig ht)]
  have haecut (t : ℝ) : energyCutoff n (f t) =ᵐ[volume] f t :=
    EventuallyEq.of_eq (hsupp t).2
  have hrealize {t : ℝ} (ht : t ≤ T) (hinside : ∀ s, |s| ≤ t → xNorm 2 (f s) < r) :
      solves r (fun z => energyCutoff n (G.grad z)) (energyCutoff n y) f t := by
    apply G.cutFlow_solves_of_coordinates n hf₀
    · intro s hs
      exact ⟨(hsupp s).1 2, hinside s (abs_le.mpr hs)⟩
    · intro s _
      exact Eventually.of_forall fun u => ⟨(hsupp u).1 2, haecut u⟩
    · intro s hs
      have hst := abs_le.mpr hs
      have hsT := hst.trans ht
      have hsb := hbig hsT
      have hp : ‖q s‖ ≤ r₀ := by
        rw [← hcoord s hsb]
        exact (coordinates_norm_le_xNorm ((hsupp s).1 2)).trans
          ((hinside s hst).le.trans hrR)
      have hd := hq s hsb
      rw [hσ _ hp, ← hcoord s hsb, G.cutVector_apply] at hd
      exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hsb.1 hsb.2)
        fun u hu => hcoord u hu)
  let g := fun t : ℝ => max (phaseXTwo (q t)) (phaseXTwo (q (-t)))
  have hg : ContinuousOn g (Icc 0 T) := by
    intro t ht
    have hN {s : ℝ} (hs : |s| ≤ T) : ContinuousAt (fun u => phaseXTwo (q u)) s :=
      phaseXTwo_continuous.continuousAt.comp' (hq s (hbig hs)).continuousAt
    have htT : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hnegT : |-t| ≤ T := by rwa [abs_neg]
    have htcont : ContinuousAt g t := (hN htT).max ((hN hnegT).comp' continuous_neg.continuousAt)
    exact htcont.continuousWithinAt
  have hphase_le (t : ℝ) : phaseXTwo (q t) ≤ g |t| := by
    change phaseXTwo (q t) ≤ max (phaseXTwo (q |t|)) (phaseXTwo (q (-|t|)))
    by_cases hp : 0 ≤ t
    · rw [abs_of_nonneg hp]
      exact le_max_left _ _
    · rw [abs_of_neg (lt_of_not_ge hp), neg_neg]
      exact le_max_right _ _
  let b := 3 * r / 4
  have hbr : b < r := by dsimp [b]; linarith
  have hhalf : r / 2 < b := by dsimp [b]; linarith
  have h₀ : g 0 < b := by
    change max (phaseXTwo (q 0)) (phaseXTwo (q (-0))) < b
    rw [neg_zero, max_self, hq₀, phaseXTwo_coordinates (cutoff_inBall hy n).1]
    exact ((cutoff_inBall hy n).2).trans hhalf
  have hbelow := stay_below_level hg h₀ (fun t ht hsmall => by
    have hins (s : ℝ) (hs : |s| ≤ t) : xNorm 2 (f s) < r := by
      rw [hnorm (hs.trans ht.2)]
      exact (hphase_le s).trans_lt ((hsmall |s| ⟨abs_nonneg _, hs⟩).trans_lt hbr)
    have hbd := hestimate t ht.1 ht.2 f (hrealize ht.2 hins) (fun s _ => haecut s)
    have hpos := hbd t (by rw [abs_of_pos ht.1])
    have hneg := hbd (-t) (by rw [abs_neg, abs_of_pos ht.1])
    have htT : |t| ≤ T := by rw [abs_of_pos ht.1]; exact ht.2
    have hnegT : |-t| ≤ T := by rwa [abs_neg]
    rw [hnorm htT] at hpos
    rw [hnorm hnegT] at hneg
    exact (max_le hpos hneg).trans_lt hhalf)
  refine ⟨f, hrealize le_rfl ?_, fun s _ => haecut s⟩
  intro s hs
  rw [hnorm hs]
  exact (hphase_le s).trans_lt ((hbelow |s| ⟨abs_nonneg _, hs⟩).trans hbr)

end QG.Scalar.Geometry.Dirichlet
