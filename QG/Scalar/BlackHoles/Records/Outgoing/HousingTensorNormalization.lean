import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave

/-! The sector comparison for the canonical product formula reduces
to the finite coherent normalization on disjoint amplitude masks. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Boson Recognition
open QG.Canonical.BH.Driven

variable {c : Constants} (x : Realized c)

/-- The inputs are sector arrays so that the normalization is a finite
identity on amplitudes, independent of any choice of Fock representative. -/
def occupationTensorWave (v w : (n : ℕ) → Sector n) (n : ℕ) : Sector n :=
  fun k j => ∑ m : Fin (n+1),
    let a := m.val
    let b := n-a
    let e : a+b=n := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let head := fun i : Fin a => Fin.cast e (Fin.castAdd b i)
    let tail := fun i : Fin b => Fin.cast e (Fin.natAdd a i)
    (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      ∑ π : Equiv.Perm (Fin n), v a (k ∘ π ∘ head) (j ∘ π ∘ head) *
        w b (k ∘ π ∘ tail) (j ∘ π ∘ tail)

open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave

theorem occupationTensorWave_congr {v v' w w' : (n : ℕ) → Sector n}
    (hv : ∀ n, v n =ᵐ[volume] v' n) (hw : ∀ n, w n =ᵐ[volume] w' n) (n : ℕ) :
    occupationTensorWave v w n =ᵐ[volume] occupationTensorWave v' w' n := by
  have he (m : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
      ∀ᵐ k : Shell n ∂volume,
        let e := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
        v m.val (shellParts e π k).1 = v' m.val (shellParts e π k).1 ∧
          w (n-m.val) (shellParts e π k).2 = w' (n-m.val) (shellParts e π k).2 := by
    let e := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let P := (shellParts_preserving e π).quasiMeasurePreserving
    exact (P.ae (Measure.quasiMeasurePreserving_fst.ae (hv m.val))).and
      (P.ae (Measure.quasiMeasurePreserving_snd.ae (hw (n-m.val))))
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (he m)] with k hk
  funext σ
  unfold occupationTensorWave
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  apply congrArg₂ (· * ·) rfl
  apply Finset.sum_congr rfl
  intro π _
  exact congrArg₂ (· * ·) (congrFun (hk m π).1 _) (congrFun (hk m π).2 _)

theorem tensorWave_expVec_ae (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) (n : ℕ) :
    tensorWave (x.F.expVec f) (x.F.expVec g) n =ᵐ[volume]
      occupationTensorWave (exponentialSector f) (exponentialSector g) n :=
  occupationTensorWave_congr (x.F.exponential f hf) (x.F.exponential g hg) n

open private housingFrequencyBand_measurable from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-- A finite normalization theorem on ordinary coherent amplitudes
identifies every physical product column with the literal wave formula. -/
theorem housingFrequencySplit_wave_of_normalization (R : ℝ)
    (h : ∀ f g : ValidAmp, ∀ n,
      let V := housingFrequencyBand (c := c) R
      occupationTensorWave (exponentialSector (Vᶜ.indicator (f : Amp)))
        (exponentialSector (V.indicator (g : Amp))) n =
        exponentialSector (Vᶜ.indicator (f : Amp) + V.indicator (g : Amp)) n)
    (a : (housingHighFock x R).E) (b : (housingLowFock x R).E) (n : ℕ) :
    x.F.wave n ((housingFrequencySplit x R).pair a b) =ᵐ[volume]
      tensorWave (a : x.H.E) (b : x.H.E) n := by
  apply housingFrequencySplit_wave_of_coherent x R _ a b n
  intro f g m
  obtain ⟨hf, hg, hfg⟩ := housingFrequencySplit_coherent x R f g
  rw [hf, hg, hfg]
  let V := housingFrequencyBand (c := c) R
  have hV : MeasurableSet V := housingFrequencyBand_measurable R
  have h₁ := amplitude_offBand hV f.property
  have h₂ : Amplitude (V.indicator (g : Amp)) := by
    simpa only [compl_compl] using amplitude_offBand hV.compl g.property
  have he := x.F.exponential _ (amplitude_add h₁ h₂) m
  have hp := tensorWave_expVec_ae x _ _ h₁ h₂ m
  rw [h f g m] at hp
  exact he.trans hp.symm

end QG.Scalar.Records
