import QG.Scalar.Fields.Newton.Angular.HighDirectionalOrdered
import QG.Scalar.Fields.Newton.Angular.HighDirectionalRead
import QG.Scalar.Fields.Newton.Angular.HighPhysicalRow
import QG.Scalar.Fields.Newton.Angular.HighLowLine

/-! The low-frequency and restricted phase tests use the same
two copies and subtraction plateau on translated lines. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm weakNorm_nonneg weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

/-- A normalized first variation of the actual ordered pair retains
a full strong factor, even in the height-dependent subtraction. -/
theorem high_test_pair (c : Constants) {a B C₀ b₀ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L),
    ∀ (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
    ∀ {p v : E} {t : ℝ}, ‖p‖ ≤ ρ → 0 < weakNorm p → weakNorm p ≤ t → t ≤ ρ →
      let s := L / scale i
      let hr : 0 < scale i := by unfold scale; positivity
      let hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
      let T := highLowDirection v
      let e := newtonPhysicalEdge c a hj hb hbj hℓ ∘ newtonPhaseDilation (div_pos hL hr)
      1 ≤ s → s ≤ K*(j:ℝ)^2 → s * weakNorm p^2 ∈ Icc (c.mass*a/2) (2*(c.mass*a)) →
      (∀ q : ℝ, 1 ≤ q → ∀ l, HighDirectionalJets 1 0 T 0
        (fun z => highPhaseOrdered c F j q hr hL hh l (p + z)) B) →
      (∀ q : ℝ, 1 ≤ q → q = 1 ∨ q = 2 →
        HighDirectionalJets 1 0 T 0 (fun z => (e (p + z) q).1) (B*t) ∧
        HighDirectionalJets 1 0 T 0 (fun z => (e (p + z) q).2.1) B ∧
        HighDirectionalJets 1 0 T 0 (fun z => (e (p + z) q).2.2) (B/b)) →
      HighDirectionalJets 1 0 T 0
        (fun z => highPhysicalPair d F a i hL hj hb hbj hℓ W.saturation W.slack (p + z)) (C*t) := by
  intro K
  have hm := planck_pos c
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA : 0 < c.mass*a/2 := by positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨J,hJ,hSine⟩ := high_directional_ordered_fixed 1 a hB.le
  obtain ⟨G,hG,hCopies⟩ := high_directional_ordered c 1 ha hA hK hB hC₀ hb₀
  let r := (high_phase_plateau c ha).choose
  let ρ := min 1 (min r (b₀*a^3/B))
  let Q := 4 * (2:ℝ)^1
  let C := G + Q * (1/7 * (Q*J*J)) * (G+G)
  have hr : 0 < r := (high_phase_plateau c ha).choose_spec.1
  refine ⟨ρ,C,by dsimp only [ρ]; positivity,by dsimp only [C,Q]; positivity,?_⟩
  filter_upwards [hCopies] with j hCopy
  intro M d F i hi L hL hj b ℓ hb hbj hℓ hb₁ x loss ps W hW p v t hp hd hdt ht
    s hr₀ hh T e hs hSoft hScale hRead hEdge
  subst j
  let j := d.windows.stage (scale i)
  let m (q : ℝ) (z : E) := newtonOrderedPoint (fun k => highPhaseOrdered c F j q hr₀ hL hh k (p+z))
  let w (q : ℝ) (z : E) := e (p+z) q
  let copy (q : ℝ) (z : E) :=
    newtonOrderedCopyValue c a j b W.saturation W.slack (m q z) (w q z)
  have hBig : s * strongFree p ≤ 2*(c.mass*a) := by rw [strongFree_weakNorm]; exact hScale.2
  have hPlateau : ‖p‖ ≤ r := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMass : B*t ≤ b₀*a^3 :=
    (le_div_iff₀' hB).mp (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hJet (q : ℝ) (hq : 1 ≤ q) (hCase : q = 1 ∨ q = 2) :
      HighDirectionalJets 1 0 T 0 (copy q) (G*t) := by
    obtain ⟨h₁,h₂,h₃⟩ := hEdge q hq hCase
    refine (hCopy hj hb hbj hℓ hb₁ W hW (d' := 0) (w := w q) hs hd hdt (ht.trans (min_le_left _ _))
      hMass hScale.1 hSoft (hRead q hq) h₁ h₂ h₃ ?_ ?_).1
    · simpa only [map_zero, add_zero] using
        high_ordered_point_bound c F j q hr₀ hL hh ha p hBig
    · intro hOff
      have hContinuous : ContinuousAt (fun z : E => p + z) (T 0) :=
        continuousAt_const.add continuousAt_id
      have hShift : Tendsto (fun z : E => p + z) (𝓝 (T 0)) (𝓝 p) := by
        simpa only [map_zero, add_zero] using hContinuous.tendsto
      exact (high_ordered_subtraction_zero d F i hj q hL hh ha p hPlateau hOff).comp_tendsto hShift
  have h₁ := hJet 1 le_rfl (Or.inl rfl)
  have h₂ := hJet 2 (by norm_num) (Or.inr rfl)
  have hS := (hSine (hRead 1 le_rfl)).1
  have hS₂ : HighDirectionalJets 1 0 T 0 (fun z => trialOrderedSineSymbol a (m 1 z)^2)
      (Q*J*J) := by
    simp only [pow_two]
    exact hS.mul hS
  refine (h₁.add ((hS₂.const_mul (1/7)).mul (h₁.sub h₂))).mono ?_
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/7)]
  dsimp only [C,Q]
  exact le_of_eq (by ring)

end QG.Scalar.Fields
