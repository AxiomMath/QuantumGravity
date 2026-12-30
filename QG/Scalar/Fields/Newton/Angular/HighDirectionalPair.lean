import QG.Scalar.Fields.Newton.Angular.HighDirectionalOrdered
import QG.Scalar.Fields.Newton.Angular.HighDirectionalRead
import QG.Scalar.Fields.Newton.Angular.HighDirectionalWindow
import QG.Scalar.Fields.Newton.Angular.HighPhysicalRow

/-! The normalized two-copy jets on the actual mass shell. All
constants are chosen before the reserve sequence and the windows. -/

noncomputable section

open Filter Set
open scoped Polynomial Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

private abbrev E := ↥freeSpace

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The signed sum on the two physical edges gains the same strong
factor as the Taylor mass. The plateau pays the reserve price on
its support and turns off the subtraction elsewhere. -/
theorem high_directional_pair (c : Constants) (k : ℕ) {a A B C₀ b₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
    d.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L),
    ∀ (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
    ∀ (T : P →L[ℝ] E) (u : P) {D t : ℝ}, ‖u‖ ≤ 1 → 0 < D → D ≤ t → t ≤ ρ →
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ D) → (∀ z, ‖z‖ ≤ 12 → ‖T z‖ ≤ t) →
      let s := L / scale i
      1 ≤ s → s ≤ ℓ → s ≤ K * (j:ℝ)^2 → s * D^2 ∈ Icc A B →
      s * strongFree (T u) ≤ 2 * (c.mass * a) →
      let hr : 0 < scale i := by unfold scale; positivity
      let hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
      let z (q : ℝ) (y : E) :=
        newtonOrderedPoint (fun l => highPhaseOrdered c F j q hr hL hh l y)
      let w (q : ℝ) (y : E) :=
        newtonPhysicalEdge c a hj hb hbj hℓ (newtonPhaseDilation (div_pos hL hr) y) q
      let copy (q : ℝ) (y : E) :=
        newtonOrderedCopyValue c a j b W.saturation W.slack (z q y) (w q y)
      HighDirectionalJets k u T D
        (highPhysicalPair d F a i hL hj hb hbj hℓ W.saturation W.slack) (C*t) ∧
      (∀ q : ℝ, 1 ≤ q → HighDirectionalJets k u T D
        (fun y => copy q y -
          c.mass⁻¹ ^ 2 * ((1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval (w q y).1))
        (C*(t/trialOrderedHeight b))) ∧
      HighDirectionalJets k u T D (fun y => trialOrderedSineSymbol a (z 1 y)^2) C := by
  intro K
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hm := planck_pos c
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨r,C,hR,hC,hEdge⟩ := high_directional_window P c k
  obtain ⟨B₁,hB₁,hRead⟩ := high_directional_ordered_read P c k hB
  let B₂ := B₁ + C*B^3
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; positivity
  obtain ⟨J,hJ,hSine⟩ := high_directional_ordered_fixed k a hB₁.le
  obtain ⟨G,hG,hCopies⟩ := high_directional_ordered c k ha hA hK hB₂ hC₀ hb₀
  obtain ⟨_,_,hBias⟩ := high_height_price ha hA hK 0
  let R := min 1 (min r (min (high_phase_plateau c ha).choose (b₀*a^3/B₂)))
  let Q := 4 * (2:ℝ)^k
  let V := G + Q * (1/7 * (Q*J*J)) * (G+G)
  let U := V + Q*J*J
  have hRadius : 0 < R := lt_min zero_lt_one
    (lt_min hR (lt_min (high_phase_plateau c ha).choose_spec.1 (by positivity)))
  refine ⟨R,U,hRadius,by dsimp only [U,V,Q]; positivity,?_⟩
  filter_upwards [hCopies,hBias] with j hCopy hβ
  intro M d F i hi L hL hj b ℓ hb hbj hℓ hb₁ x loss ps W hW T u D t hu hD hDt ht hWeak hStrong
    s hs hsℓ hsK hScale hShell hr hh z w copy
  subst j
  let j := d.windows.stage (scale i)
  let h := trialOrderedHeight b
  have hβ' := (hβ b hb₁ hbj hs hD hScale.1 hsK).2.2.2.2
  obtain ⟨ht₁,htr,hPlateau,hMass⟩ := (show t ≤ 1 ∧ t ≤ r ∧
      t ≤ (high_phase_plateau c ha).choose ∧ t ≤ b₀*a^3/B₂ by
    simpa only [R,le_min_iff] using ht)
  have ht₀ := hD.le.trans hDt
  have hx := (hStrong u (hu.trans (by norm_num))).trans hPlateau
  have hPoint (q : ℝ) := hRead F j q hr hL hh T hWeak hScale.2 u hu
  have hJet (q : ℝ) (hq : 1 ≤ q) : HighDirectionalJets k u T D (copy q) (G*t) ∧
      HighDirectionalJets k u T D (fun y => copy q y -
        c.mass⁻¹ ^ 2 * ((1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval (w q y).1)) (G*(t/h)) := by
    obtain ⟨h₁,h₂,h₃⟩ := hEdge hj hb hbj hℓ hq hs hsℓ T (hβ'.trans hDt) htr
      hWeak hStrong u hu
    have hBound : C * (s*D^2)^3 ≤ B₂ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (zero_le_one.trans hs) (sq_nonneg _)) hScale.2 3) hC.le).trans
        (le_add_of_nonneg_left hB₁.le)
    refine hCopy hj hb hbj hℓ hb₁ W hW (w := w q) hs hD hDt ht₁
      ((le_div_iff₀' hB₂).mp hMass) hScale.1 hsK
      (fun l => (hPoint q l).mono (le_add_of_nonneg_right (by positivity)))
      (h₁.mono (mul_le_mul_of_nonneg_right hBound ht₀)) (h₂.mono hBound) (h₃.mono ?_)
      (high_ordered_point_bound c F j q hr hL hh ha (T u) hShell)
      (high_ordered_subtraction_zero d F i hj q hL hh ha (T u) hx)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hBound (inv_nonneg.mpr hb.le)
  have h₁ := (hJet 1 le_rfl).1
  have h₂ := (hJet 2 (by norm_num)).1
  have hS := (hSine (hPoint 1)).1
  have hS₂ : HighDirectionalJets k u T D (fun y => trialOrderedSineSymbol a (z 1 y)^2)
      (Q*J*J) := by
    simp only [pow_two]
    exact hS.mul hS
  have hPair : HighDirectionalJets k u T D
      (highPhysicalPair d F a i hL hj hb hbj hℓ W.saturation W.slack) (V*t) := by
    refine (h₁.add ((hS₂.const_mul (1/7)).mul (h₁.sub h₂))).mono ?_
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/7)]
    dsimp only [V,Q]
    ring_nf
    exact le_rfl
  have hVU : V ≤ U := le_add_of_nonneg_right (by positivity)
  have hGU : G ≤ U := (le_add_of_nonneg_right (by positivity : 0 ≤ Q * (1/7 * (Q*J*J)) * (G+G))).trans hVU
  exact ⟨hPair.mono (mul_le_mul_of_nonneg_right hVU ht₀),
    fun q hq => (hJet q hq).2.mono (mul_le_mul_of_nonneg_right hGU (by positivity)),
    hS₂.mono (le_add_of_nonneg_left (by dsimp only [V]; positivity))⟩

end QG.Scalar.Fields
