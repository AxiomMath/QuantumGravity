import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBlock

/-! The fixed input and output occupations of every physical contact block. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

variable {H : Hilbert} (S : Sectors H)

private def countNumberSector (n : ℕ) : Op H :=
  (ShellObservable.number.spectral S).P {(n : ℝ)}

private theorem countNumberSector_adjoint (n : ℕ) : (countNumberSector S n).adjoint = countNumberSector S n := by
  unfold countNumberSector
  rw [← boundedInd _ (measurableSet_singleton _), boundedAdj _ (indBB (measurableSet_singleton _))]
  congr 1
  funext k
  change conj (({(n : ℝ)} : Set ℝ).indicator (1 : ℝ → ℂ) k) =
    ({(n : ℝ)} : Set ℝ).indicator (1 : ℝ → ℂ) k
  by_cases hk : k ∈ ({(n : ℝ)} : Set ℝ)
  · rw [Set.indicator_of_mem hk]
    simp
  · rw [Set.indicator_of_notMem hk]
    simp

/-- The one-leg annihilator uses only the input sector with one more
particle. Its adjoint therefore lands in exactly that sector. -/
theorem relativeEntry_countAnnihilation_input (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (v : H.E) :
    relativeEntry_countAnnihilation S n hK (countNumberSector S (1+n) v) =
      relativeEntry_countAnnihilation S n hK v := by
  let P := countNumberSector S (1+n)
  have hP : S.wave (1+n) (P v) =ᵐ[volume] S.wave (1+n) v :=
    ((ShellObservable.number).spectral_event S {((1+n : ℕ) : ℝ)}
      (measurableSet_singleton _) (1+n) v).mono fun k hk => hk.trans (by simp [ShellObservable.number])
  have h := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
    S.wave (1+n) (P v) (join a x).1 (join a x).2 =
      S.wave (1+n) v (join a x).1 (join a x).2) (ae_join (d := 1) (n := n) hP)
  apply S.ext
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [relativeEntry_countAnnihilation_wave S n hK (P v),
      relativeEntry_countAnnihilation_wave S n hK v, h] with k hk hl hj
    change S.wave n (relativeEntry_countAnnihilation S n hK (P v)) k = _
    rw [hk, hl]
    funext i
    apply integral_congr_ae
    filter_upwards [hj i] with a ha
    simp only [raw, ha]
  · exact (countAnnihilation_other S n m hm hK (P v)).trans
      (countAnnihilation_other S n m hm hK v).symm

/-- Any operator realizing the translated contact form has the two fixed
outer occupations. For the upward term the left annihilator uses the
sector above the right annihilator's sector. -/
theorem relativeEntry_countPhysical_block_support (n m : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (P : Space3 → Op H) (B : Op H)
    (hB : ∀ u v, ⟪u, B v⟫_ℂ = ∫ b, ⟪u, (relativeEntry_countAnnihilation S n
      (relativeEntry_countProbe_memLp hf b)).adjoint
      (P b (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b) v))⟫_ℂ) :
    (countNumberSector S (1+n)).comp (B.comp (countNumberSector S (1+m))) = B := by
  ext v
  apply ext_inner_left ℂ
  intro u
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, countNumberSector_adjoint, hB, hB]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    change ⟪countNumberSector S (1+n) u, (relativeEntry_countAnnihilation S n
        (relativeEntry_countProbe_memLp hf b)).adjoint
        (P b (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b)
          (countNumberSector S (1+m) v)))⟫_ℂ =
      ⟪u, (relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)).adjoint
        (P b (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b) v))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      relativeEntry_countAnnihilation_input, relativeEntry_countAnnihilation_input]

end QG.Scalar.Fields
