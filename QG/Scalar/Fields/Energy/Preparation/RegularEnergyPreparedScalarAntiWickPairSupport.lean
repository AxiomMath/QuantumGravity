import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract
import QG.Scalar.Fields.Energy.Traces.RegularCoherentPhysical

/-! Exact support of the original active-energy cutoff through the two
physical removals, before estimating the remaining spectral tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal

open private regularPairContract_ae from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

variable {H : Hilbert}

private theorem regularActive_join (c : Constants) (s : Schedule) (j : ℕ)
    {n : ℕ} (a : Modes 2) (x : Modes n) :
    let D := activeObservable c (s.band j) (r j)
    D.value (2 + n) (Removal.join a x).1 = D.value 2 a.1 + D.value n x.1 := by
  simp only [activeObservable, sumEnergy, Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem regularActive_nonneg (c : Constants) (s : Schedule) (j : ℕ)
    {n : ℕ} (q : Shell n) : 0 ≤ (activeObservable c (s.band j) (r j)).value n q := by
  change 0 ≤ ∑ i, scaledEdge (s.band j) (r j) (frequency c (q i))
  apply Finset.sum_nonneg
  intro i _
  unfold scaledEdge
  have hr : 0 < r j := by unfold r; positivity
  have hFreq : 0 ≤ frequency c (q i) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  split <;> positivity

private theorem regularActive_removed_le (c : Constants) (s : Schedule) (j : ℕ)
    (L : ℝ) (a : Modes 2) (ha : ∀ i : Fin 2, a.1 i ∈ regularRemovalAnnulus c s j L) :
    (activeObservable c (s.band j) (r j)).value 2 a.1 ≤ 2 * ((s.band j) ^ 2 / (r j) ^ 2) := by
  have hr : 0 < r j := by unfold r; positivity
  have hLeg (i : Fin 2) : scaledEdge (s.band j) (r j) (frequency c (a.1 i)) ≤
      (s.band j) ^ 2 / (r j) ^ 2 := by
    have hFreq := (ha i).2
    rw [scaledEdge, ite_eq_left hFreq, pow_two (r j), ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hr).mpr (by rwa [mul_comm])) hr.le
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hLeg i
  simpa [activeObservable, sumEnergy, Finset.sum_const, nsmul_eq_mul] using hSum

/-- The uncut expression uses the same divided pair contraction and
inverse translations as the installed (A), on the original sectors. -/
def regularUncutPairSector (S : Sectors H) (j n : ℕ) (f g : Amp) (v : H.E)
    (y : Space3) : Sector n :=
  fun q p =>
    (∫ a, regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a *
      Removal.raw (S.wave (2 + n) v) a (q, p) ∂dm 2) / ((r j : ℂ) ^ 2)

private theorem regularPairProbe_eq_zero_of_off_annulus (c : Constants) (s : Schedule)
    (j : ℕ) (L : ℝ) (f g : Amp)
    (hf : ∀ k p, k ∉ regularRemovalAnnulus c s j L → f k p = 0)
    (hg : ∀ k p, k ∉ regularRemovalAnnulus c s j L → g k p = 0)
    (y : Space3) (a : Modes 2)
    (ha : ¬ ∀ i : Fin 2, a.1 i ∈ regularRemovalAnnulus c s j L) :
    regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a = 0 := by
  by_cases h₀ : a.1 0 ∈ regularRemovalAnnulus c s j L
  · have h₁ : a.1 1 ∉ regularRemovalAnnulus c s j L := by
      intro hi
      apply ha
      intro i
      fin_cases i
      · exact h₀
      · exact hi
    simp [regularPairProbe, DS.translate, hg _ _ h₁]
  · simp [regularPairProbe, DS.translate, hf _ _ h₀]

/-- Below the plateau edge minus the maximal energy of the two removed
legs, the cut wave is exactly the uncut wave. This applies to the
installed spatial map by its physical sector identity. -/
theorem regularCutPairSector_eq_uncut_below (S : Sectors H) (c : Constants)
    (s : Schedule) (j n : ℕ) (wide : Plateau) (L : ℝ) (f g : Amp)
    (hf : ∀ k p, k ∉ regularRemovalAnnulus c s j L → f k p = 0)
    (hg : ∀ k p, k ∉ regularRemovalAnnulus c s j L → g k p = 0)
    (v : H.E) (y : Space3) :
    let D := activeObservable c (s.band j) (r j)
    ∀ᵐ q : Shell n ∂volume,
      D.value n q ≤ wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2) →
      regularCutPairSector S c s j n wide f g v y q =
        regularUncutPairSector S j n f g v y q := by
  intro D
  let η := wide.window (D.spectral S) j 1
  let m (u : ℝ) : ℂ := ↑(1 - wide.taper j u : ℝ)
  have hm : IsBoundedBorel m := by
    simpa only [m, div_one] using plateauWindow_borel wide j 1
  have he : ∀ᵐ q : Shell (2+n) ∂volume, S.wave (2+n) (η v) q = m (D.value (2+n) q) • S.wave (2+n) v q := by
    simpa only [η, Plateau.window, div_one] using D.spectral_bounded S hm (2+n) v
  have hJoined := regularPairContract_ae (P := fun (a : Modes 2) (x : Modes n) =>
    S.wave (2+n) (η v) (Removal.join a x).1 (Removal.join a x).2 =
      (m (D.value (2+n) (Removal.join a x).1) • S.wave (2+n) v (Removal.join a x).1)
        (Removal.join a x).2) (ae_join he)
  filter_upwards [hJoined] with q hq hlow
  funext p
  dsimp only [regularCutPairSector, regularUncutPairSector]
  apply congrArg (fun z : ℂ => z / ((r j : ℂ) ^ 2))
  apply integral_congr_ae
  filter_upwards [hq p] with a hA
  by_cases hAnn : ∀ i : Fin 2, a.1 i ∈ regularRemovalAnnulus c s j L
  · have hEdge : D.value (2+n) (Removal.join a (q,p)).1 ≤ wide.edge j := by
      rw [regularActive_join c s j]
      have hRemoved := regularActive_removed_le c s j L a hAnn
      change D.value 2 a.1 ≤ _ at hRemoved
      linarith
    have hOne : m (D.value (2+n) (Removal.join a (q,p)).1) = 1 := by
      simp [m, (wide.smooth j).2.2.2.2.1 _ hEdge]
    rw [hOne, one_smul] at hA
    change _ * Removal.raw (S.wave (2+n) (η v)) a (q,p) = _
    simp only [Removal.raw, hA]
  · rw [regularPairProbe_eq_zero_of_off_annulus c s j L f g hf hg y a hAnn, zero_mul, zero_mul]

/-- Input with sharp active energy at most the cap gives zero output
above that same cap. The two removed legs have nonnegative active energy. -/
theorem regularCutPairSector_sharp_input_zero_above (S : Sectors H) (c : Constants)
    (s : Schedule) (j n : ℕ) (wide : Plateau) (f g : Amp)
    (cap : ℝ) (v : H.E) (y : Space3) :
    let D := activeObservable c (s.band j) (r j)
    ∀ᵐ q : Shell n ∂volume, cap < D.value n q →
      regularCutPairSector S c s j n wide f g (((D.spectral S).P (Iic cap)) v) y q = 0 := by
  intro D
  let u := (D.spectral S).P (Iic cap) v
  let η := wide.window (D.spectral S) j 1
  let m (e : ℝ) : ℂ := ↑(1 - wide.taper j e : ℝ)
  have hm : IsBoundedBorel m := by
    simpa only [m, div_one] using plateauWindow_borel wide j 1
  have he : ∀ᵐ q : Shell (2+n) ∂volume, S.wave (2+n) (η u) q = m (D.value (2+n) q) • S.wave (2+n) u q := by
    simpa only [η, Plateau.window, div_one] using D.spectral_bounded S hm (2+n) u
  have hs := D.spectral_event S (Iic cap) measurableSet_Iic (2+n) v
  have ht : ∀ᵐ q : Shell (2+n) ∂volume, S.wave (2+n) (η u) q =
      m (D.value (2+n) q) • (if D.value (2+n) q ∈ Iic cap then S.wave (2+n) v q else 0) := by
    filter_upwards [he,hs] with q hu hq
    rw [hu, show S.wave (2+n) u q = _ from hq]
    rfl
  have hJoined := regularPairContract_ae (P := fun (a : Modes 2) (x : Modes n) =>
    S.wave (2+n) (η u) (Removal.join a x).1 (Removal.join a x).2 =
      (m (D.value (2+n) (Removal.join a x).1) •
        (if D.value (2+n) (Removal.join a x).1 ∈ Iic cap then
          S.wave (2+n) v (Removal.join a x).1 else 0)) (Removal.join a x).2) (ae_join ht)
  filter_upwards [hJoined] with q hq hhigh
  funext p
  change (∫ a, regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a *
      Removal.raw (S.wave (2+n) (η u)) a (q,p) ∂dm 2) / _ = 0
  have hOff : (fun a => regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a *
      Removal.raw (S.wave (2+n) (η u)) a (q,p)) =ᵐ[dm 2] 0 := by
    filter_upwards [hq p] with a hA
    have hEdge : D.value (2+n) (Removal.join a (q,p)).1 ∉ Iic cap := by
      rw [regularActive_join c s j, mem_Iic]
      have hPos : 0 ≤ D.value 2 a.1 := regularActive_nonneg c s j a.1
      linarith
    have hZero : S.wave (2+n) (η u) (Removal.join a (q,p)).1 (Removal.join a (q,p)).2 = 0 := by
      simpa [hEdge] using hA
    simp [Removal.raw, hZero]
  rw [integral_congr_ae hOff]
  simp

end QG.Scalar.Fields
