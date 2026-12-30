import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCubePlane

/-! Integrated coefficients in the original momentum, spin and occupation
measure for the explicit half-open modes. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private wickVertexCubeUnitCoordinates_mem from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

set_option maxHeartbeats 1500000

private theorem wickVertexContactMomenta_measurable (m : ℕ) :
    Measurable (wickVertexContactMomenta (m := m)) := by
  have h : Measurable (fun p : RegularWickShellCoordinates m => regularPairChart p.2) :=
    regularPairChart.measurable.comp measurable_snd
  exact ((measurable_pi_apply 0).comp h.fst).prodMk
    (((measurable_pi_apply 1).comp h.fst).prodMk measurable_snd.fst)

private theorem wickVertexCubeContactChart_measurable (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ)
    (m : ℕ) : Measurable (fun p : RegularWickShellCoordinates m =>
      wickVertexCubeUnitCoordinates w i (wickVertexContactMomenta p)) := by
  have hleg (j : Fin 3) : Measurable (fun q : WickVertexMomenta => wickVertexMomenta q j) := by
    fin_cases j <;> first | exact measurable_fst | exact measurable_snd.fst | exact measurable_snd.snd
  apply measurable_pi_iff.mpr
  intro l
  let j := (wickVertexCubeAxis.symm l).1
  let a := (wickVertexCubeAxis.symm l).2
  have ha : Measurable (fun k : Space3 => k a) :=
    (measurable_pi_apply a).comp (PiLp.volume_preserving_ofLp Axis).measurable
  exact (((ha.comp (hleg j)).comp (wickVertexContactMomenta_measurable m)).div_const
    (w j)).sub measurable_const

/-- The integrable wave factor with the exact occupied-cube indicator and
frame entries, on the original momentum plane. -/
def wickVertexCubeContactWeight {m : ℕ} (P : Fin 3 → WickVertexFramePatch) (s t : Fin 3 → ℝ)
    (i : Fin 3 → Axis → ℤ) (spin : Fin 3 → Option Bool)
    (b : RegularWickShellCoordinates m → Fin 3 → Component)
    (v : RegularWickShellCoordinates m → ℂ) (p : RegularWickShellCoordinates m) : ℂ :=
  let q := wickVertexContactMomenta p
  if ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (s j * t j) (i j) then
    (∏ j, wickVertexCubePatchFibre (P j) (spin j) ((s j)⁻¹ • wickVertexMomenta q j) (b p j)) * v p
  else 0

/-- On the original contact measure the nine-dimensional normalized
coefficient weights precisely the product of the three literal physical
cube modes. The wave factor can include the unchanged spectator rows. -/
theorem wickVertexCubeContact_hasSum {m : ℕ}
    (P : Fin 3 → WickVertexFramePatch) (s t : Fin 3 → ℝ)
    (i : Fin 3 → Axis → ℤ) (spin : Fin 3 → Option Bool)
    (b : RegularWickShellCoordinates m → Fin 3 → Component)
    (v : RegularWickShellCoordinates m → ℂ)
    (hV : Integrable (wickVertexCubeContactWeight P s t i spin b v) (relativeEntry_wickShellMeasure m))
    (F : (Fin 9 → ℝ) → ℂ) (hF : Continuous F) {A : ℝ}
    (hC : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths (fun j => s j * t j)) F n‖ ≤
      A * ∏ j, relativeEntry_wickShellCosineWeight (n j))
    (hw : ∀ j, 0 < s j * t j) :
    let w := wickVertexCubeWidths (fun j => s j * t j)
    let x (p : RegularWickShellCoordinates m) :=
      wickVertexCubeUnitCoordinates (fun j => s j * t j) i (wickVertexContactMomenta p)
    HasSum (fun n : Fin 9 → ℕ => ∫ p,
      relativeEntry_wickShell_normalizedCoeff w F n *
        ((∏ j, wickVertexCubeMode (P j) (s j) (t j) (i j) (spin j)
          (fun a => n (wickVertexCubeAxis (j, a)))
          (wickVertexMomenta (wickVertexContactMomenta p) j) (b p j)) * v p)
        ∂relativeEntry_wickShellMeasure m)
      (∫ p, F (x p) * wickVertexCubeContactWeight P s t i spin b v p ∂relativeEntry_wickShellMeasure m) := by
  classical
  intro w x
  let W := wickVertexCubeContactWeight P s t i spin b v
  have hχ : Measurable x := wickVertexCubeContactChart_measurable (fun j => s j * t j) i m
  have hPatch : ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      W p ≠ 0 → ∀ j, x p j ∈ Icc (0 : ℝ) 1 := by
    apply ae_of_all
    intro p hp j
    have hcube : ∀ l, wickVertexMomenta (wickVertexContactMomenta p) l ∈
        wickVertexHalfOpenCube (s l * t l) (i l) := by
      by_contra hn
      exact hp (by simp only [W, wickVertexCubeContactWeight, ite_eq_right hn])
    exact wickVertexCubeUnitCoordinates_mem hw i _ hcube j
  let D := ∏ j, Real.sqrt 2 / Real.sqrt (w j)
  have hw' (j : Fin 9) : 0 < w j := hw _
  have hRaw (n : Fin 9 → ℕ) : ‖relativeEntry_wickShellCubeCoeff F n‖ ≤
      (A * D) * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    have he := relativeEntry_wickShell_normalizedTerm w hw' F n (fun _ => 0)
    have hzero : (∏ j, wickShellCosine (n j) (0 : ℝ)) = 1 := by simp [wickShellCosine]
    change relativeEntry_wickShell_normalizedCoeff w F n *
      relativeEntry_wickShell_normalizedMode w n (fun _ => 0) =
      relativeEntry_wickShellCubeCoeff F n * (∏ j, wickShellCosine (n j) 0) at he
    rw [hzero, mul_one] at he
    rw [← he, norm_mul]
    refine (mul_le_mul (hC n)
      (relativeEntry_wickShell_normalizedMode_sup w hw' n (fun _ => 0))
      (norm_nonneg _) ((norm_nonneg _).trans (hC n))).trans_eq ?_
    change A * _ * D = _
    ring
  have hsum := relativeEntry_wickShellSeries_cubePlane F hF hRaw x hχ W hV hPatch
  apply hsum.congr_fun
  intro n
  apply integral_congr_ae
  apply ae_of_all
  intro p
  let q := wickVertexContactMomenta p
  change relativeEntry_wickShell_normalizedCoeff w F n *
    ((∏ j, wickVertexCubeMode (P j) (s j) (t j) (i j) (spin j)
      (fun a => n (wickVertexCubeAxis (j, a))) (wickVertexMomenta q j) (b p j)) * v p) =
    relativeEntry_wickShellCubeCoeff F n * ((∏ j, wickShellCosine (n j) (x p j)) * W p)
  by_cases hp : ∀ l, wickVertexMomenta q l ∈ wickVertexHalfOpenCube (s l * t l) (i l)
  · let B := ∏ j, wickVertexCubePatchFibre (P j) (spin j) ((s j)⁻¹ • wickVertexMomenta q j) (b p j)
    have hW : W p = B * v p := by
      change (if ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (s j * t j) (i j)
        then B * v p else 0) = B * v p
      exact ite_eq_left hp
    rw [wickVertexCubeMode_product P s t i spin (b p) q n hp, hW]
    change relativeEntry_wickShell_normalizedCoeff w F n *
      ((relativeEntry_wickShell_normalizedMode w n (x p) * B) * v p) = _
    calc
      _ = (relativeEntry_wickShell_normalizedCoeff w F n *
          relativeEntry_wickShell_normalizedMode w n (x p)) * (B * v p) := by ring
      _ = _ := by
        rw [relativeEntry_wickShell_normalizedTerm w (fun j => hw _) F n (x p), mul_assoc]
  · have hW : W p = 0 := by
      change (if ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (s j * t j) (i j)
        then _ else 0) = 0
      exact ite_eq_right hp
    obtain ⟨j, hj⟩ := not_forall.mp hp
    have hg : (∏ l, wickVertexCubeMode (P l) (s l) (t l) (i l) (spin l)
        (fun a => n (wickVertexCubeAxis (l, a))) (wickVertexMomenta q l) (b p l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [wickVertexCubeMode, indicator_of_notMem hj, Pi.zero_apply]
    simp only [hg, hW, zero_mul, mul_zero]

/-- Replacing a mode's half-open support by its closed coefficient cube
preserves the amplitude simultaneously at every momentum of any fixed
occupation. The equality retains every spin component. -/
theorem wickVertexCubeMode_occupation_closed (P : WickVertexFramePatch) (s t : ℝ)
    (i : Axis → ℤ) (spin : Option Bool) (n : Axis → ℕ) (d : ℕ) :
    ∀ᵐ x ∂dm d, ∀ j, wickVertexCubeMode P s t i spin n (x.1 j) =
      (wickVertexClosedCube (s * t) i).indicator
        (fun k => relativeEntry_wickShell_normalizedMode (fun _ : Axis => s * t) n
          (fun a => k a / (s * t) - i a) • wickVertexCubePatchFibre P spin (s⁻¹ • k)) (x.1 j) := by
  filter_upwards [wickVertexCube_occupation_ae (wickVertexHalfOpenCube_ae_closed (s * t) i) d]
    with x hx j
  by_cases h : x.1 j ∈ wickVertexHalfOpenCube (s * t) i
  · rw [wickVertexCubeMode, indicator_of_mem h, indicator_of_mem ((hx j).1 h)]
  · rw [wickVertexCubeMode, indicator_of_notMem h, indicator_of_notMem (mt (hx j).2 h)]

end QG.Scalar.Fields
