import QG.Witness.ProbeFamily
import QG.Witness.ScalarLimits
import QG.Approximation.Regulators.MatchedBlocks

/-! The operator family of the chosen series, including its oriented
ground at infinity. Use the same site spaces over each shape box. -/

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace QG.Witness
open ScalarModel QG.Approximation Cutoffs

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand} {m : ℕ → ℕ}
    (b : TestedSeries c P L t m) (A : Counts) {g s : ℕ}

theorem measuredProbe (f : Label) :
    StronglyMeasurable (β := (oscillatorSpace (A.g+A.s)).E) fun θ : Box g s =>
      siteProbe b.data.regulator b.visits.values (A.box θ) f := by
  let J := b.series.threshold A.g A.s
  let w : Wall := ⟨1,by norm_num⟩
  have hd : Even (J+J) := ⟨J,rfl⟩
  have he (θ : Box g s) :
      siteProbe b.data.regulator b.visits.values (A.box θ) f =
        (bandOscillator P c L b.series hd w (A.box θ)).dyn.displaced f := by
    refine (probe_eq (b.visits.runs (A.box θ) (J+J) hd w) f).trans ?_
    rw [Visits.walled, dite_eq_left hd]
    rfl
  simp only [he]
  exact bandProbes P A c L b.series hd w f

def bottomVacuum (θ : Box g s) (l : Level) : ℝ × (oscillatorSpace (A.g+A.s)).E :=
  let T := b.data.regulator.law (A.box θ) l
  (T.bottom,T.dyn.S.vacuum)

def siteData (θ : Box g s) (l : Level) :
    Op (oscillatorSpace (A.g+A.s)) × ℝ × (oscillatorSpace (A.g+A.s)).E :=
  (ScalarModel.resolvent (b.data.regulator.law (A.box θ) l),bottomVacuum b A θ l)

theorem measuredFinite {d : ℕ} (hd : Even d) :
    StronglyMeasurable fun p : Box g s × Wall => siteData b A p.1 (some (d,p.2)) := by
  have he (a : Site) (w : Wall) :
      b.data.regulator.law a (some (d,w)) = bandOscillator P c L b.series hd w a :=
    Oscillator.siteLaw_even b.plan b.visits.ref b.data.infinite a d hd w
  simp only [siteData,bottomVacuum,he]
  have h := bandFamily (a := g) (b := s) P A c L b.series hd
  exact h.1.stronglyMeasurable.prodMk (h.2.1.stronglyMeasurable.prodMk h.2.2)

private theorem dataAlong (θ : Box g s) (w : Wall) :
    Tendsto (fun n : ℕ => siteData b A θ (some (n+n,w))) atTop
      (𝓝 (siteData b A θ none)) := by
  let a := A.box θ
  have h := (b.data.site a).2.1
  have hn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hp := degreePath a b.series hn (.of_forall fun n => ⟨n,rfl⟩) (fun _ => w)
  exact ((b.data.normResolvent a).prodMk_nhds (h.2.2.1.prodMk_nhds (fixedGround a h))).comp hp

private theorem limitFamily {Θ E : Type} [MeasurableSpace Θ] [TopologicalSpace E]
    [PseudoMetrizableSpace E] (X : Θ → Level → E) (w : Wall)
    (hf : ∀ n, StronglyMeasurable fun p : Θ × Wall => X p.1 (some (n+n,p.2)))
    (h : ∀ x, Tendsto (fun n : ℕ => X x (some (n+n,w))) atTop (𝓝 (X x none))) :
    StronglyMeasurable fun x => X x none :=
  stronglyMeasurable_of_tendsto atTop (f := fun n x => X x (some (n+n,w)))
    (fun n => (hf n).comp_measurable (measurable_id.prodMk (measurable_const (a := w))))
    (tendsto_pi_nhds.mpr h)

theorem measuredEntire :
    StronglyMeasurable fun θ : Box g s => siteData b A θ none :=
  limitFamily (siteData b A) ⟨1,by norm_num⟩
    (fun n => measuredFinite b A (d := n+n) ⟨n,rfl⟩)
    (fun θ => dataAlong b A θ ⟨1,by norm_num⟩)

variable {Y : Type} [MeasurableSpace Y] {θ : Y → Box g s}
    {w : Y → Wall} {d : Y → Option ℕ}

private theorem byDegree {E : Type} [TopologicalSpace E] [PseudoMetrizableSpace E]
    (F : Option ℕ → Y → E)
    (hd : ∀ n, MeasurableSet {y | d y = n}) (hm : ∀ n, StronglyMeasurable (F n)) :
    StronglyMeasurable fun y => F (d y) y := by
  borelize E
  apply stronglyMeasurable_iff_measurable_separable.mpr
  refine ⟨?_,(IsSeparable.iUnion fun n => (hm n).isSeparable_range).mono ?_⟩
  swap
  · rintro _ ⟨y,rfl⟩
    exact Set.mem_iUnion.mpr ⟨d y,y,rfl⟩
  intro S hS
  have hu : (fun y => F (d y) y) ⁻¹' S = ⋃ n, {y | d y = n} ∩ (F n ⁻¹' S) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩
  rw [hu]
  exact MeasurableSet.iUnion fun n => (hd n).inter ((hm n).measurable hS)

private theorem selectLevel {E : Type} [TopologicalSpace E] [PseudoMetrizableSpace E]
    (X : Box g s → Level → E)
    (hf : ∀ n, Even n → StronglyMeasurable fun p : Box g s × Wall => X p.1 (some (n,p.2)))
    (hi : StronglyMeasurable fun x => X x none)
    (ho : ∀ n, ¬ Even n → ∀ x w, X x (some (n,w)) = X x none)
    (hθ : Measurable θ) (hw : Measurable w) (hd : ∀ n, MeasurableSet {y | d y = n}) :
    StronglyMeasurable fun y => X (θ y) ((d y).map (·,w y)) := by
  let F (n : Option ℕ) (y : Y) := X (θ y) (n.map (·,w y))
  apply byDegree F hd
  rintro (_ | n)
  · exact hi.comp_measurable hθ
  by_cases he : Even n
  · exact (hf n he).comp_measurable (hθ.prodMk hw)
  rw [show F (some n) = F none from funext fun y => ho n he (θ y) (w y)]
  exact hi.comp_measurable hθ

private theorem otherSlot (n : ℕ) (he : ¬ Even n) (x : Box g s) (u : Wall) :
    siteData b A x (some (n,u)) = siteData b A x none := by
  have h : b.data.regulator.law (A.box x) (some (n,u)) =
      b.data.regulator.law (A.box x) none := by
    exact dite_eq_right (α := ScalarModel.Oscillator (b.plan.H (A.box x)) c.hbar A.g A.s)
      (t := fun hn => Oscillator.atDegree b.plan b.visits.ref (A.box x) n hn u)
      (e := fun _ => b.data.infinite.law (A.box x)) he
  simp only [siteData,bottomVacuum,h]

/-- The outcome may specify a new degree and wall, or infinity.
Only the measurable fibres of the countable degree choice matter. -/
theorem measuredData (hθ : Measurable θ) (hw : Measurable w)
    (hd : ∀ n, MeasurableSet {y | d y = n}) :
    StronglyMeasurable fun y => siteData b A (θ y) ((d y).map (·,w y)) :=
  selectLevel (siteData b A) (fun _ => measuredFinite b A)
    (measuredEntire b A) (otherSlot b A) hθ hw hd

theorem measuredGround (hθ : Measurable θ) (hw : Measurable w)
    (hd : ∀ n, MeasurableSet {y | d y = n}) :
    StronglyMeasurable fun y => bottomVacuum b A (θ y) ((d y).map (·,w y)) :=
  (measuredData b A hθ hw hd).snd

end QG.Witness
