import QG.Boson.Removal.Cost
import QG.Boson.Removal.Pair.Plane

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Boson.Removal
open ScalarModel

private def momenta : Shell 2 ≃ᵐ MomentumPair :=
  MeasurableEquiv.piFinTwo (fun _ => Space3)

private theorem momenta_preserving :
    MeasurePreserving momenta (volume : Measure (Shell 2)) volume :=
  volume_preserving_piFinTwo _

def spinEmbed (a b : Component) (p : MomentumPair) : Modes 2 :=
  (momenta.symm p, ![a,b])

private theorem spinEmbed_measurableEmbedding (a b : Component) :
    MeasurableEmbedding (spinEmbed a b) :=
  momenta.symm.measurableEmbedding.prodMk_right _

private def spinSet (a b : Component) : Set (Modes 2) :=
  Prod.snd ⁻¹' {![a,b]}

private theorem spinSet_measurable (a b : Component) : MeasurableSet (spinSet a b) :=
  measurable_snd (measurableSet_singleton _)

private theorem spinMeasure (a b : Component) :
    (dm 2).restrict (spinSet a b) = Measure.map (spinEmbed a b) volume := by
  have hs : spinSet a b = Set.univ ×ˢ {![a,b]} := by
    ext x
    simp [spinSet]
  rw [hs, dm, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.prod_dirac, ← momenta_preserving.symm.map_eq,
    Measure.map_map measurable_prodMk_right momenta.symm.measurable]
  rfl

private theorem integral_spin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Component) (F : Modes 2 → E) :
    (∫ x, (spinSet a b).indicator F x ∂dm 2) = ∫ p, F (spinEmbed a b p) := by
  rw [integral_indicator (spinSet_measurable a b), spinMeasure,
    (spinEmbed_measurableEmbedding a b).integral_map]

private def spinLift (a b : Component) (L : MomentumPair → ℂ) : Modes 2 → ℂ :=
  (spinSet a b).indicator (fun x => L (momenta x.1))

private theorem spinLift_memLp (a b : Component) {L : MomentumPair → ℂ} (hL : MemLp L 2 volume) :
    MemLp (spinLift a b L) 2 (dm 2) := by
  rw [spinLift, memLp_indicator_iff_restrict (spinSet_measurable a b).nullMeasurableSet,
    spinMeasure, (spinEmbed_measurableEmbedding a b).memLp_map_measure_iff]
  have he : (fun x : Modes 2 => L (momenta x.1)) ∘ spinEmbed a b = L :=
    funext fun p => congrArg L (momenta.apply_symm_apply p)
  rwa [he]

private def castModes {n k : ℕ} (h : n = k) : Modes n ≃ᵐ Modes k := by
  subst k
  exact MeasurableEquiv.refl _

private theorem castModes_preserving {n k : ℕ} (h : n = k) :
    MeasurePreserving (castModes h) (dm n) (dm k) := by
  subst k
  exact MeasurePreserving.id _

private theorem cost_castModes {n k : ℕ} (h : n = k) (m : ℕ) (x : Modes n) :
    cost m (castModes h x) = cost m x := by
  subst k
  rfl

def pairJoin {d e : ℕ} (h : d + e = 2) : (Modes d × Modes e) ≃ᵐ Modes 2 :=
  (joinEquiv d e).trans (castModes h)

private theorem pairJoin_preserving {d e : ℕ} (h : d + e = 2) :
    MeasurePreserving (pairJoin h) ((dm d).prod (dm e)) (dm 2) := by
  have hj : MeasurePreserving (joinEquiv d e) ((dm d).prod (dm e)) (dm (d + e)) := by
    convert join_preserving d e using 1
    exact funext joinEquiv_apply
  exact (castModes_preserving h).comp hj

private theorem cost_pairJoin {d e : ℕ} (h : d + e = 2) (m : ℕ) (p : Modes d × Modes e) :
    cost m (pairJoin h p) = cost m p.1 * cost m p.2 := by
  change cost m (castModes h (joinEquiv d e p)) = _
  rw [cost_castModes, joinEquiv_apply]
  simp only [cost, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem cost_momenta (m : ℕ) (x : Modes 2) :
    cost m x = ((1 + ‖(momenta x.1).1‖)^m * removalWeight (momenta x.1).1) *
      ((1 + ‖(momenta x.1).2‖)^m * removalWeight (momenta x.1).2) := by
  simp only [cost, Fin.prod_univ_two]
  rfl

def pairLift {d e : ℕ} (h : d + e = 2) (a b : Component) (L : MomentumPair → ℂ) :
    Modes d × Modes e → ℂ :=
  spinLift a b L ∘ pairJoin h

theorem pairLift_memLp {d e : ℕ} (h : d + e = 2) (a b : Component)
    {L : MomentumPair → ℂ} (hL : MemLp L 2 volume) :
    MemLp (pairLift h a b L) 2 ((dm d).prod (dm e)) :=
  (spinLift_memLp a b hL).comp_measurePreserving (pairJoin_preserving h)

theorem costly_pairLift {d e : ℕ} (h : d + e = 2) (a b : Component)
    (m : ℕ) (L : MomentumPair → ℂ) :
    costly m (pairLift h a b L) = pairLift h a b (costPlane m L) := by
  funext p
  change spinLift a b L (pairJoin h p) * (cost m p.1 : ℂ) * (cost m p.2 : ℂ) =
    spinLift a b (costPlane m L) (pairJoin h p)
  rw [mul_assoc, ← Complex.ofReal_mul, ← cost_pairJoin h m p, cost_momenta]
  unfold spinLift
  by_cases hp : pairJoin h p ∈ spinSet a b
  · simp only [Set.indicator_of_mem hp, costPlane, Complex.ofReal_mul]
    ring
  · simp only [Set.indicator_of_notMem hp, zero_mul]

theorem pairLift_normSq {d e : ℕ} (h : d + e = 2) (a b : Component) (L : MomentumPair → ℂ) :
    (∫ p, ‖pairLift h a b L p‖ ^ 2 ∂(dm d).prod (dm e)) = ∫ p, ‖L p‖ ^ 2 := by
  change (∫ p, ‖spinLift a b L (pairJoin h p)‖ ^ 2 ∂(dm d).prod (dm e)) = _
  rw [(pairJoin_preserving h).integral_comp' (fun x => ‖spinLift a b L x‖ ^ 2)]
  calc
    _ = ∫ x, (spinSet a b).indicator (fun x => ‖L (momenta x.1)‖ ^ 2) x ∂dm 2 := by
      congr 1
      funext x
      by_cases hx : x ∈ spinSet a b <;> simp [spinLift, Set.indicator, hx]
    _ = _ := by
      rw [integral_spin]
      simp only [spinEmbed, MeasurableEquiv.apply_symm_apply]

theorem symbol_pairLift {d e : ℕ} (h : d + e = 2) (a b : Component)
    (L : MomentumPair → ℂ) (f g : Amp) :
    symbol (pairLift h a b L) f g =
      ∫ p, L p * conj (modeProd f ((pairJoin h).symm (spinEmbed a b p)).1) *
        modeProd g ((pairJoin h).symm (spinEmbed a b p)).2 := by
  let F (x : Modes 2) := conj (modeProd f ((pairJoin h).symm x).1) *
    modeProd g ((pairJoin h).symm x).2
  calc
    _ = ∫ p, (spinLift a b L (pairJoin h p) * F (pairJoin h p)) ∂(dm d).prod (dm e) := by
      unfold symbol
      congr 1
      funext p
      simp [pairLift, F, mul_assoc]
    _ = ∫ x, spinLift a b L x * F x ∂dm 2 :=
      (pairJoin_preserving h).integral_comp' (fun x => spinLift a b L x * F x)
    _ = ∫ x, (spinSet a b).indicator (fun x => L (momenta x.1) * F x) x ∂dm 2 := by
      congr 1
      funext x
      by_cases hx : x ∈ spinSet a b <;> simp [spinLift, Set.indicator, hx]
    _ = _ := by
      rw [integral_spin]
      simp only [F, spinEmbed, MeasurableEquiv.apply_symm_apply, mul_assoc]

theorem pairJoin_symm_20 (a b : Component) (p : MomentumPair) :
    (pairJoin (d := 2) (e := 0) rfl).symm (spinEmbed a b p) =
      ((![p.1,p.2], ![a,b]), (Fin.elim0, Fin.elim0)) := by
  apply (pairJoin (d := 2) (e := 0) rfl).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change _ = castModes rfl (joinEquiv 2 0 _)
  rw [joinEquiv_apply]
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem pairJoin_symm_11 (a b : Component) (p : MomentumPair) :
    (pairJoin (d := 1) (e := 1) rfl).symm (spinEmbed a b p) =
      ((![p.1], ![a]), (![p.2], ![b])) := by
  apply (pairJoin (d := 1) (e := 1) rfl).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change _ = castModes rfl (joinEquiv 1 1 _)
  rw [joinEquiv_apply]
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem pairJoin_symm_02 (a b : Component) (p : MomentumPair) :
    (pairJoin (d := 0) (e := 2) rfl).symm (spinEmbed a b p) =
      ((Fin.elim0, Fin.elim0), (![p.1,p.2], ![a,b])) := by
  apply (pairJoin (d := 0) (e := 2) rfl).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change _ = castModes rfl (joinEquiv 0 2 _)
  rw [joinEquiv_apply]
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

end QG.Boson.Removal
