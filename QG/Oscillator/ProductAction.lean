import QG.Oscillator.FittedModel
import QG.Oscillator.Products
import QG.Oscillator.StrongWeyl
import QG.Cutoffs.Words

/-! The cutoff word action in the oscillator product graphs. -/

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {g s n : ℕ} {hbar κ : ℝ}

def sampleDate (hbar : ℝ) (z : Cutoffs.Sample n) (i : Fin n) : Cutoffs.Date :=
  ⟨(z.1 i).2.2.val + Complex.I * (z.2 i / hbar : ℝ), by
    simpa [Complex.add_re, Complex.mul_re] using (z.1 i).2.2.property⟩

theorem continuous_sampleDate (hbar : ℝ) (i : Fin n) :
    Continuous (fun z : Cutoffs.Sample n => sampleDate hbar z i) := by
  unfold sampleDate
  fun_prop

def sampleLetter (hbar : ℝ) (z : Cutoffs.Sample n) : Cutoffs.Mark n → ProductLetter
  | .energy => .generator
  | .heat i => .time (sampleDate hbar z i)
  | .disp i => .displacement (Cutoffs.labelAt z i)
  | .gen i => .field (Cutoffs.labelAt z i)
  | .dir i => .field (z.1 i).2.1

variable {hh : 0 < hbar} {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g + s)}
  {A : Spectrum H} {v : H.E} {O : ScalarModel.Oscillator H hbar g s}

theorem MatrixModel.step_iff (h : MatrixModel hh B U A κ v O) (z : Cutoffs.Sample n)
    (m : Cutoffs.Mark n) (x y : H.E) :
    productStep hh B U (addSpectrum A (-κ)) (sampleLetter hbar z m) x y ↔
      Graph (Cutoffs.action O.dyn z m) x y := by
  cases m with
  | energy => simp only [sampleLetter, productStep, Cutoffs.action, h.energy]
  | heat i =>
    rw [Cutoffs.action, Recognition.everywhereGraph, Cutoffs.flight, h.energy]
    rfl
  | disp i =>
    rw [Cutoffs.action, Recognition.everywhereGraph, h.displacement]
    rfl
  | gen i => simp only [sampleLetter, productStep, Cutoffs.action, h.field]
  | dir i => simp only [sampleLetter, productStep, Cutoffs.action, h.field]

theorem MatrixModel.product_iff (h : MatrixModel hh B U A κ v O) (z : Cutoffs.Sample n)
    (w : Cutoffs.Mixed n) (x y : H.E) :
    productGraph hh B U (addSpectrum A (-κ)) (w.map (sampleLetter hbar z)) x y ↔
      Targets.Evaluates (w.map (Cutoffs.action O.dyn z)) x y := by
  induction w generalizing y with
  | nil => rfl
  | cons m w ih =>
    simp only [List.map_cons, productGraph]
    change _ ↔ ∃ u : (Cutoffs.action O.dyn z m).domain,
      Targets.Evaluates (w.map (Cutoffs.action O.dyn z)) x u ∧ Cutoffs.action O.dyn z m u = y
    constructor
    · rintro ⟨u, hu, hstep⟩
      obtain ⟨hd, he⟩ := (h.step_iff z m u y).mp hstep
      exact ⟨⟨u, hd⟩, (ih u).mp hu, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨u, (ih u).mpr hu, (h.step_iff z m u y).mpr ⟨u.property, he⟩⟩

theorem sampleLetter_bounded_family (hbar : ℝ) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : X → Resolution g s) (hD : Continuous (fun a : X × Slice => (D a.1).project a.2))
    {K : Set (Cutoffs.Sample n)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a z, z ∈ K → ∀ m : Cutoffs.Mark n,
      (sampleLetter hbar z m).bounded (D a) R := by
  let projectedNorm (a : X) (z : Label) := ‖(D a).project z.1‖ + ‖(D a).project z.2‖
  let size (a : X × Cutoffs.Sample n) (i : Fin n) :=
    max ‖(sampleDate hbar a.2 i).val‖
      (max (projectedNorm a.1 (Cutoffs.labelAt a.2 i)) (projectedNorm a.1 (a.2.1 i).2.1))
  have hproject {f : X × Cutoffs.Sample n → Label} (hf : Continuous f) :
      Continuous (fun a : X × Cutoffs.Sample n => projectedNorm a.1 (f a)) :=
    (hD.comp (continuous_fst.prodMk hf.fst)).norm.add
      (hD.comp (continuous_fst.prodMk hf.snd)).norm
  have hs (i : Fin n) : Continuous (fun a => size a i) := by
    have hparam := (continuous_apply i).comp (continuous_fst.comp
      (continuous_snd : Continuous (Prod.snd : X × Cutoffs.Sample n → Cutoffs.Sample n)))
    have htime := (continuous_apply i).comp (continuous_snd.comp
      (continuous_snd : Continuous (Prod.snd : X × Cutoffs.Sample n → Cutoffs.Sample n)))
    have hdate : Continuous (fun a : X × Cutoffs.Sample n => (sampleDate hbar a.2 i).val) :=
      (continuous_subtype_val.comp (continuous_sampleDate hbar i)).comp continuous_snd
    exact hdate.norm.max
      ((hproject (hparam.fst.add (htime.smul hparam.snd.fst))).max (hproject hparam.snd.fst))
  have hsum : Continuous (fun a => ∑ i, size a i) := continuous_finsetSum _ fun i _ => hs i
  obtain ⟨M, hM⟩ := (isCompact_univ.prod hK).bddAbove_image hsum.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun a z hz m => ?_⟩
  have hi (i : Fin n) : size (a, z) i ≤ max 0 M := by
    have hnonneg (j : Fin n) : 0 ≤ size (a, z) j :=
      (norm_nonneg _).trans (le_max_left _ _)
    have hle : (∑ j, size (a, z) j) ≤ M := hM ⟨(a, z), ⟨Set.mem_univ _, hz⟩, rfl⟩
    exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans
      (hle.trans (le_max_right _ _))
  cases m with
  | energy => trivial
  | heat i => exact (le_max_left _ _).trans (hi i)
  | disp i => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hi i)
  | gen i => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hi i)
  | dir i => exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hi i)

theorem sampleLetter_bounded (hbar : ℝ) (B : Resolution g s) {K : Set (Cutoffs.Sample n)}
    (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, z ∈ K → ∀ m : Cutoffs.Mark n, (sampleLetter hbar z m).bounded B R := by
  obtain ⟨R, hR, hr⟩ := sampleLetter_bounded_family hbar (fun _ : Unit => B)
    ((continuous_project B).comp continuous_snd) hK
  exact ⟨R, hR, hr ()⟩

end QG.Oscillator
