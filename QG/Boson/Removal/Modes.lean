import QG.Boson.Sectors
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson.Removal
open ScalarModel

instance : MeasurableSingletonClass Component where
  measurableSet_singleton := by
    rintro (a | a)
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton a).inl_image
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton a).inr_image

abbrev Modes (n : ℕ) := Shell n × Spins n

def dm (n : ℕ) : Measure (Modes n) := volume.prod Measure.count

instance (n : ℕ) : SigmaFinite (dm n) := by
  change SigmaFinite ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n)))
  infer_instance

def join {d n : ℕ} (a : Modes d) (x : Modes n) : Modes (d + n) :=
  (Fin.append a.1 x.1, Fin.append a.2 x.2)

def J (ω : Space3 → ℝ) {n : ℕ} (x : Modes n) : ℝ := 1 + ∑ i, ω (x.1 i)

def raw {d n : ℕ} (u : Sector (d + n)) (a : Modes d) (x : Modes n) : ℂ :=
  (Real.sqrt (((d + n).factorial : ℝ) / n.factorial) : ℂ) * u (join a x).1 (join a x).2

def weight (ω : Space3 → ℝ) {d n : ℕ} (a : Modes d) (x : Modes n) : ℝ :=
  Real.sqrt ((∏ i, min 1 (ω (a.1 i))) / J ω x ^ d)

private abbrev Mode := Space3 × Component

private def modeMeasure : Measure Mode := volume.prod Measure.count

private instance : SigmaFinite modeMeasure := by unfold modeMeasure; infer_instance

private theorem count_spins (n : ℕ) :
    (Measure.count : Measure (Spins n)) = Measure.pi (fun _ : Fin n => Measure.count) := by
  apply Measure.ext_of_singleton
  intro a
  simp

private def modesEquiv (n : ℕ) : (Fin n → Mode) ≃ᵐ Modes n :=
  MeasurableEquiv.arrowProdEquivProdArrow Space3 Component (Fin n)

private theorem modesEquiv_preserving (n : ℕ) :
    MeasurePreserving (modesEquiv n) (Measure.pi (fun _ : Fin n => modeMeasure)) (dm n) := by
  unfold dm
  rw [count_spins]
  exact measurePreserving_arrowProdEquivProdArrow Space3 Component (Fin n)
    (fun _ => volume) (fun _ => Measure.count)

private def appendEquiv (d n : ℕ) :
    ((Fin d → Mode) × (Fin n → Mode)) ≃ᵐ (Fin (d + n) → Mode) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => Mode)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Mode) finSumFinEquiv)

private theorem appendEquiv_preserving (d n : ℕ) :
    MeasurePreserving (appendEquiv d n)
      ((Measure.pi (fun _ : Fin d => modeMeasure)).prod (Measure.pi (fun _ : Fin n => modeMeasure)))
      (Measure.pi (fun _ : Fin (d + n) => modeMeasure)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (d + n) => modeMeasure) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin n => modeMeasure))

private theorem appendEquiv_apply (d n : ℕ) (a : Fin d → Mode) (x : Fin n → Mode) :
    appendEquiv d n (a, x) = Fin.append a x := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin n ≃ Fin (d + n)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ => Mode) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => Mode)).symm (a, x))
    (finSumFinEquiv j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-- The joining map is a measurable equivalence of removed modes and surviving modes. -/
def joinEquiv (d n : ℕ) : (Modes d × Modes n) ≃ᵐ Modes (d + n) :=
  ((modesEquiv d).symm.prodCongr (modesEquiv n).symm).trans
    ((appendEquiv d n).trans (modesEquiv (d + n)))

@[simp] theorem joinEquiv_apply {d n : ℕ} (p : Modes d × Modes n) :
    joinEquiv d n p = join p.1 p.2 := by
  rcases p with ⟨⟨k, i⟩, ⟨q, j⟩⟩
  have h : Fin.append (fun l => (k l, i l)) (fun l => (q l, j l)) =
      fun l => (Fin.append k q l, Fin.append i j l) := by
    funext l
    refine Fin.addCases (motive := fun b =>
      Fin.append (fun c => (k c, i c)) (fun c => (q c, j c)) b =
        (Fin.append k q b, Fin.append i j b)) (fun b => ?_) (fun b => ?_) l <;>
      simp only [Fin.append_left, Fin.append_right]
  change modesEquiv (d + n) (appendEquiv d n ((fun l => (k l, i l)), (fun l => (q l, j l)))) = _
  rw [appendEquiv_apply, h]
  rfl

theorem join_preserving (d n : ℕ) :
    MeasurePreserving (Function.uncurry (@join d n)) ((dm d).prod (dm n)) (dm (d + n)) := by
  have h := (modesEquiv_preserving (d + n)).comp <| (appendEquiv_preserving d n).comp <|
    ((modesEquiv_preserving d).symm).prod ((modesEquiv_preserving n).symm)
  change MeasurePreserving (joinEquiv d n) _ _ at h
  simpa only [funext (joinEquiv_apply (d := d) (n := n)), Function.uncurry_def] using h

theorem ae_join {d n : ℕ} {u v : Sector (d + n)} (h : u =ᵐ[volume] v) :
    ∀ᵐ p ∂(dm d).prod (dm n), u (join p.1 p.2).1 (join p.1 p.2).2 =
      v (join p.1 p.2).1 (join p.1 p.2).2 := by
  have h' : ∀ᵐ x : Modes (d + n) ∂dm (d + n), u x.1 = v x.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  exact ((join_preserving d n).quasiMeasurePreserving.ae h').mono fun p hp =>
    congrFun hp (join p.1 p.2).2

private theorem sector_aestronglyMeasurable {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    AEStronglyMeasurable (fun x : Modes n => u x.1 x.2) (dm n) := by
  classical
  let fixSpin (i : Spins n) : Set (Modes n) := Prod.snd ⁻¹' {i}
  have he (x : Modes n) : u x.1 x.2 =
      ∑ i, (fixSpin i).indicator (fun p => u p.1 i) x := by
    rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _)]
    · simp [fixSpin]
    · intro i _ hi
      simp [fixSpin, Ne.symm hi]
  simp_rw [he]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact ((hu.1 i).aestronglyMeasurable.comp_fst).indicator
    (measurable_snd (measurableSet_singleton i))

theorem sector_memLp {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    MemLp (fun x : Modes n => u x.1 x.2) 2 (dm n) := by
  rw [memLp_two_iff_integrable_sq_norm (sector_aestronglyMeasurable hu)]
  apply (integrable_prod_iff (((sector_aestronglyMeasurable hu).norm).pow 2)).2
  refine ⟨ae_of_all _ (fun k => integrable_count_iff.2 (hasSum_fintype _).summable), ?_⟩
  simp only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), integral_count]
  exact integrable_finsetSum _ fun i _ => (hu.1 i).integrable_norm_pow (by decide)

theorem sector_integral_sq {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    (∫ x : Modes n, ‖u x.1 x.2‖ ^ 2 ∂dm n) = (sectorInner u u).re := by
  rw [dm, integral_prod _ ((sector_memLp hu).integrable_norm_pow (by decide))]
  simp only [integral_count, sectorInner, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_re]

end QG.Boson.Removal
