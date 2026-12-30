import QG.ScalarModel.BlackHoles.Axial
import QG.Boson.AmpSpace

/-! The undilated axial exchange fixes the symplectic complement and rotates
the two canonical packets with the signs of the physical column formula. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped ComplexConjugate

namespace QG.Scalar.Binding.AxialSymplecticSwap

private theorem amp_real_smul {u : Amp} (t : ℝ) (hu : Amplitude u) :
    Amplitude (t • u) := by
  simpa only [Complex.coe_smul] using amplitude_smul (t : ℂ) hu

private theorem amp_sum {ι : Type*} (s : Finset ι) (u : ι → Amp)
    (h : ∀ i ∈ s, Amplitude (u i)) : Amplitude (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => by simp, Filter.Eventually.of_forall fun _ => screen_zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem skew_flip (u v : Amp) : skew v u = -skew u v := by
  unfold skew
  rw [← pair_conj u v, Complex.conj_im, mul_neg]

private theorem skew_add_left {u v w : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (hw : Amplitude w) : skew (u + v) w = skew u w + skew v w := by
  simp only [skew, pair_add_left hu hv hw, Complex.add_im, mul_add]

private theorem skew_real_smul (t : ℝ) (u v : Amp) :
    skew (t • u) v = t * skew u v := by
  simp only [← Complex.coe_smul, skew, pair_smul_left, Complex.conj_ofReal,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

private theorem skew_sub_left {u v w : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (hw : Amplitude w) : skew (u - v) w = skew u w - skew v w := by
  rw [sub_eq_add_neg, skew_add_left hu (amplitude_neg hv) hw,
    ← neg_one_smul ℝ v, skew_real_smul]
  ring

private theorem skew_sum_left {ι : Type*} (s : Finset ι) (u : ι → Amp) (v : Amp)
    (hu : ∀ i ∈ s, Amplitude (u i)) (hv : Amplitude v) :
    skew (∑ i ∈ s, u i) v = ∑ i ∈ s, skew (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [skew, pairAmp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      skew_add_left (hu i (Finset.mem_insert_self _ _))
        (amp_sum s u fun j hj => hu j (Finset.mem_insert_of_mem hj)) hv,
      ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))]

private def synth (a : Frame5) (q p : Fin 5 → ℝ) : Amp :=
  ∑ i, (q i • a i false + p i • a i true)

/-- The two canonical skew coordinates of each axial component. -/
def coord (a : Frame5) (u : Amp) : (Fin 5 → ℝ) × (Fin 5 → ℝ) :=
  (fun i => skew u (a i true), fun i => skew (a i false) u)

private theorem synth_valid {a : Frame5} (ha : canonical a) (q p : Fin 5 → ℝ) :
    Amplitude (synth a q p) :=
  amp_sum _ _ fun j _ => amplitude_add (amp_real_smul _ (ha.1 j).1) (amp_real_smul _ (ha.1 j).2)

private theorem skew_synth {a : Frame5} (ha : canonical a) (q p : Fin 5 → ℝ)
    {v : Amp} (hv : Amplitude v) :
    skew (synth a q p) v =
      ∑ j, (q j * skew (a j false) v + p j * skew (a j true) v) := by
  unfold synth
  rw [skew_sum_left _ _ _ (fun j _ =>
    amplitude_add (amp_real_smul _ (ha.1 j).1) (amp_real_smul _ (ha.1 j).2)) hv]
  apply Finset.sum_congr rfl
  intro j _
  rw [skew_add_left (amp_real_smul _ (ha.1 j).1) (amp_real_smul _ (ha.1 j).2) hv,
    skew_real_smul, skew_real_smul]

private theorem coord_synth {a : Frame5} (ha : canonical a) (q p : Fin 5 → ℝ) :
    coord a (synth a q p) = (q, p) := by
  classical
  have hqq (i j) : skew (a i false) (a j false) = 0 := by
    simp only [skew, (ha.2 i j).1, mul_zero]
  have hpp (i j) : skew (a i true) (a j true) = 0 := by
    simp only [skew, (ha.2 i j).2.1, mul_zero]
  have hqp (i j) : skew (a i false) (a j true) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simpa [skew, hij] using (ha.2 i j).2.2
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change skew (synth a q p) (a i true) = q i
    simp [skew_synth ha q p (ha.1 i).2, hqp, hpp, mul_ite]
  · change skew (a i false) (synth a q p) = p i
    rw [skew_flip (synth a q p), skew_synth ha q p (ha.1 i).1]
    simp only [hqq, mul_zero, zero_add, skew_flip (a i false), hqp, mul_neg,
      Finset.sum_neg_distrib, neg_neg, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]

private theorem coord_synth_off {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) (q p : Fin 5 → ℝ) :
    coord b (synth a q p) = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change skew (synth a q p) (b i true) = 0
    simp [skew_synth ha q p (hb.1 i).2, h]
  · change skew (b i false) (synth a q p) = 0
    rw [skew_flip (synth a q p), skew_synth ha q p (hb.1 i).1]
    simp [h]

private theorem coord_add {a : Frame5} (ha : canonical a) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) :
    coord a (u + v) = coord a u + coord a v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact skew_add_left hu hv (ha.1 i).2
  · change skew (a i false) (u + v) = skew (a i false) u + skew (a i false) v
    rw [skew_flip (u + v), skew_add_left hu hv (ha.1 i).1,
      skew_flip u, skew_flip v]
    ring

private theorem coord_sub {a : Frame5} (ha : canonical a) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) :
    coord a (u - v) = coord a u - coord a v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact skew_sub_left hu hv (ha.1 i).2
  · change skew (a i false) (u - v) = skew (a i false) u - skew (a i false) v
    rw [skew_flip (u - v), skew_sub_left hu hv (ha.1 i).1,
      skew_flip u, skew_flip v]
    ring

private theorem cross_valid {a b : Frame5} (ha : canonical a) (u : Amp) :
    Amplitude (crossProjection a b u) := synth_valid ha _ _

/-- The physical exchange preserves admissibility of every one-particle
amplitude whenever both input packets are canonical. -/
theorem valid {a b : Frame5} (ha : canonical a) (hb : canonical b) {u : Amp}
    (hu : Amplitude u) : Amplitude (symplecticSwap a b u) :=
  amplitude_sub (amplitude_sub (amplitude_sub (amplitude_add hu (cross_valid hb u))
    (cross_valid ha u)) (cross_valid ha u)) (cross_valid hb u)

private theorem coord_cross {a b : Frame5} (ha : canonical a) (u : Amp) :
    coord a (crossProjection a b u) = coord b u :=
  coord_synth ha _ _

private theorem coord_cross_off {a b c : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) (u : Amp) :
    coord b (crossProjection a c u) = 0 :=
  coord_synth_off ha hb h _ _

private theorem cross_of_coord_eq {a b c : Frame5} {u v : Amp}
    (h : coord b u = coord c v) :
    crossProjection a b u = crossProjection a c v := by
  exact congrArg (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => synth a z.1 z.2) h

private theorem cross_of_coord_neg {a b c : Frame5} {u v : Amp}
    (h : coord b u = -coord c v) :
    crossProjection a b u = -crossProjection a c v := by
  change synth a (coord b u).1 (coord b u).2 = -synth a (coord c v).1 (coord c v).2
  rw [h]
  simp only [Prod.fst_neg, Prod.snd_neg, synth, Pi.neg_apply, neg_smul, ← neg_add,
    Finset.sum_neg_distrib]

/-- The source and target skew coordinates of the exact pre-dilation
exchange are the negative target and the positive source coordinates. -/
theorem swapped_coordinates {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u : Amp} (hu : Amplitude u) :
    coord a (symplecticSwap a b u) = -coord b u ∧
      coord b (symplecticSwap a b u) = coord a u := by
  have hr (i p j q) : skew (b i p) (a j q) = 0 := by rw [skew_flip (a j q), h, neg_zero]
  have hba := cross_valid (b := a) hb u
  have hab := cross_valid (b := b) ha u
  have haa := cross_valid (b := a) ha u
  have hbb := cross_valid (b := b) hb u
  constructor <;> unfold symplecticSwap
  · rw [coord_sub ha (amplitude_sub (amplitude_sub (amplitude_add hu hba) hab) haa) hbb,
      coord_sub ha (amplitude_sub (amplitude_add hu hba) hab) haa,
      coord_sub ha (amplitude_add hu hba) hab, coord_add ha hu hba,
      coord_cross_off hb ha hr, coord_cross ha, coord_cross ha, coord_cross_off hb ha hr]
    abel
  · rw [coord_sub hb (amplitude_sub (amplitude_sub (amplitude_add hu hba) hab) haa) hbb,
      coord_sub hb (amplitude_sub (amplitude_add hu hba) hab) haa,
      coord_sub hb (amplitude_add hu hba) hab, coord_add hb hu hba,
      coord_cross hb, coord_cross_off ha hb h, coord_cross_off ha hb h, coord_cross hb]
    abel

/-- Exchanging the roles of the two packets gives the actual two-sided
inverse on all admissible amplitudes. -/
theorem inverse_apply {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u : Amp} (hu : Amplitude u) :
    symplecticSwap b a (symplecticSwap a b u) = u := by
  have ⟨hA, hB⟩ := swapped_coordinates ha hb h hu
  let v := symplecticSwap a b u
  change v + crossProjection a b v - crossProjection b a v -
    crossProjection b b v - crossProjection a a v = u
  rw [cross_of_coord_eq hB, cross_of_coord_neg hA,
    cross_of_coord_eq hB, cross_of_coord_neg hA]
  unfold v
  unfold symplecticSwap
  abel

private abbrev Coordinates := (Fin 5 → ℝ) × (Fin 5 → ℝ)

private def form (u v : Coordinates) : ℝ :=
  ∑ j, (u.1 j * v.2 j - u.2 j * v.1 j)

private theorem form_flip (u v : Coordinates) : form v u = -form u v := by
  unfold form
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem form_neg (u v : Coordinates) : form u (-v) = -form u v := by
  unfold form
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    ring

private theorem skew_cross_left {a b : Frame5} (ha : canonical a) (u : Amp)
    {v : Amp} (hv : Amplitude v) :
    skew (crossProjection a b u) v = form (coord b u) (coord a v) := by
  change skew (synth a (coord b u).1 (coord b u).2) v = _
  rw [skew_synth ha _ _ hv]
  unfold form
  refine Finset.sum_congr rfl fun j _ => ?_
  change skew u (b j true) * skew (a j false) v +
      skew (b j false) u * skew (a j true) v =
    skew u (b j true) * skew (a j false) v -
      skew (b j false) u * skew v (a j true)
  rw [skew_flip (a j true) v]
  ring

private theorem skew_swap_left {a b : Frame5} (ha : canonical a) (hb : canonical b)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    skew (symplecticSwap a b u) v =
      skew u v + form (coord a u) (coord b v) - form (coord b u) (coord a v) -
        form (coord a u) (coord a v) - form (coord b u) (coord b v) := by
  have hba := cross_valid (b := a) hb u
  have hab := cross_valid (b := b) ha u
  have haa := cross_valid (b := a) ha u
  have hbb := cross_valid (b := b) hb u
  unfold symplecticSwap
  rw [skew_sub_left (amplitude_sub (amplitude_sub (amplitude_add hu hba) hab) haa) hbb hv,
    skew_sub_left (amplitude_sub (amplitude_add hu hba) hab) haa hv,
    skew_sub_left (amplitude_add hu hba) hab hv, skew_add_left hu hba hv,
    skew_cross_left hb _ hv, skew_cross_left ha _ hv, skew_cross_left ha _ hv,
    skew_cross_left hb _ hv]

/-- The exact axial exchange preserves the original amplitude symplectic
form. The two frames are canonical and symplectically disjoint. -/
theorem preserves_skew {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) :
    skew (symplecticSwap a b u) (symplecticSwap a b v) = skew u v := by
  obtain ⟨hA, hB⟩ := swapped_coordinates ha hb h hv
  rw [skew_swap_left ha hb hu (valid ha hb hv), hA, hB, form_neg, form_neg,
    skew_flip (symplecticSwap a b v) u, skew_swap_left ha hb hv hu,
    skew_flip v u, form_flip (coord b u) (coord a v), form_flip (coord a u) (coord b v),
    form_flip (coord a u) (coord a v), form_flip (coord b u) (coord b v)]
  ring

end QG.Scalar.Binding.AxialSymplecticSwap
