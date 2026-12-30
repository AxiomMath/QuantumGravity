import QG.Boson.Coordinates
import QG.Spectral.Sectors
import QG.Spectral.SectorGraph

/-! Joint charge and number on the symmetric screen. Each law is explicitly
the countable sum of pushforwards of the individual squared waves. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal ComplexConjugate Classical
namespace QG.Boson
open ScalarModel Recognition

variable {n : ℕ} {H : Hilbert} {X : Type} [MeasurableSpace X]

def sectorMass (v : Sector n) : Measure (Shell n) :=
  volume.withDensity (fun k => ENNReal.ofReal (∑ i, ‖v k i‖ ^ 2))

theorem sectorMass_integrable {v : Sector n} (hv : SymmetricSector v) :
    Integrable (fun k => ∑ i, ‖v k i‖ ^ 2) volume :=
  integrable_finsetSum _ fun i _ => sqInt (hv.1 i)

theorem sectorMass_finite {v : Sector n} (hv : SymmetricSector v) : IsFiniteMeasure (sectorMass v) :=
  isFiniteMeasure_withDensity_ofReal (sectorMass_integrable hv).hasFiniteIntegral

theorem sectorMass_real {v : Sector n} (hv : SymmetricSector v) {s : Set (Shell n)}
    (hs : MeasurableSet s) : (sectorMass v).real s = ∫ k in s, ∑ i, ‖v k i‖ ^ 2 := by
  rw [measureReal_def, sectorMass, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (sectorMass_integrable hv).integrableOn.aestronglyMeasurable]

theorem sectorMass_mask {v : Sector n} (hv : SymmetricSector v) {s : Set (Shell n)}
    (hs : MeasurableSet s) :
    sectorInner (s.indicator v) (s.indicator v) = ((sectorMass v).real s : ℂ) := by
  rw [sectorMass_real hv hs, ← integral_complex_ofReal, ← integral_indicator hs]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  by_cases hk : k ∈ s <;> simp [hk, Complex.conj_mul', Complex.ofReal_sum]

theorem sectorMass_univ {v : Sector n} (hv : SymmetricSector v) :
    (sectorMass v).real Set.univ = (sectorInner v v).re := by
  simpa using (congrArg Complex.re (sectorMass_mask hv MeasurableSet.univ)).symm

/-- Permutation-invariant observable on each shell, including the singleton shell. -/
structure ShellObservable (X : Type) [MeasurableSpace X] where
  value : ∀ n, Shell n → X
  measurable : ∀ n, Measurable (value n)
  perm : ∀ n (σ : Equiv.Perm (Fin n)) (k : Shell n), value n (k ∘ σ) = value n k

namespace ShellObservable
variable (A : ShellObservable X)

def mask (s : Set X) (v : Sector n) : Sector n := (A.value n ⁻¹' s).indicator v

theorem mask_valid {s : Set X} (hs : MeasurableSet s) {v : Sector n} (hv : SymmetricSector v) :
    SymmetricSector (A.mask s v) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · have he : (fun k => A.mask s v k i) = (A.value n ⁻¹' s).indicator (fun k => v k i) := by
      funext k
      by_cases hk : A.value n k ∈ s <;> simp [mask, Set.indicator, hk]
    rw [he]
    exact (hv.1 i).indicator (A.measurable n hs).nullMeasurableSet
  · filter_upwards [hv.2.1 σ] with k hk i
    by_cases h : A.value n k ∈ s <;> simp [mask, Set.indicator, A.perm, hk, h]
  · filter_upwards [hv.2.2] with k hk i j
    by_cases h : A.value n k ∈ s
    · simpa [mask, Set.indicator, h] using hk i j
    simp [mask, Set.indicator, h, Screen]

variable (S : Sectors H)

theorem mass_sum (v : H.E) :
    HasSum (fun n => (sectorMass (S.wave n v)).real Set.univ) (‖v‖ ^ 2) := by
  have h := Complex.hasSum_re (S.inner v v)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact h.congr_fun fun n => sectorMass_univ (S.valid n v)

theorem mask_summable (s : Set X) (v : H.E) :
    Summable (fun n => (sectorMass (S.wave n v)).real (A.value n ⁻¹' s)) := by
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => ?_)
    (mass_sum S v).summable
  let := sectorMass_finite (S.valid n v)
  exact measureReal_mono (Set.subset_univ _)

theorem mask_exists {s : Set X} (hs : MeasurableSet s) (v : H.E) :
    ∃ w, ∀ n, S.wave n w =ᵐ[volume] A.mask s (S.wave n v) := by
  apply S.full _ (fun n => A.mask_valid hs (S.valid n v))
  apply (A.mask_summable S s v).congr
  intro n
  rw [mask, sectorMass_mask (S.valid n v) (A.measurable n hs), Complex.ofReal_re]

/-- One observable per occupation, shared by the spin components. -/
def label (i : WaveIndex) : Shell i.1 → X := A.value i.1

theorem label_measurable (i : WaveIndex) : Measurable (A.label i) := A.measurable i.1

theorem spectral_exists :
    ∃ B : ScalarModel.Spectral H X, ∀ s, MeasurableSet s → ∀ (v : H.E) i, ∀ᵐ k ∂waveMeasure i,
      S.coordinate i (B.P s v) k = if A.label i k ∈ s then S.coordinate i v k else 0 := by
  refine QG.Spectral.sectorSpectral waveMeasure S.coordinate S.coordinate_sum A.label
    A.label_measurable ?_
  intro s hs v
  obtain ⟨w, hw⟩ := A.mask_exists S hs v
  refine ⟨w, fun i => ?_⟩
  filter_upwards [S.coordinate_ae i w, S.coordinate_ae i v, hw i.1] with k hk hv hm
  by_cases h : A.value i.1 k ∈ s <;> simp [hk, hv, hm, label, mask, Set.indicator, h]

def spectral : ScalarModel.Spectral H X := (A.spectral_exists S).choose

theorem coordinate_event (s : Set X) (hs : MeasurableSet s) (v : H.E) (i : WaveIndex) :
    ∀ᵐ k ∂waveMeasure i, S.coordinate i ((A.spectral S).P s v) k =
      if A.label i k ∈ s then S.coordinate i v k else 0 :=
  (A.spectral_exists S).choose_spec s hs v i

theorem spectral_law (v : H.E) : (A.spectral S).law v =
    Measure.sum fun i => (weight (waveMeasure i) (S.coordinate i v)).map (A.label i) :=
  QG.Spectral.sectorLaw S.coordinate_sum A.label_measurable (A.coordinate_event S) v

theorem spectral_event (s : Set X) (hs : MeasurableSet s) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((A.spectral S).P s v) k =
      if A.value n k ∈ s then S.wave n v k else 0 := by
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  filter_upwards [A.coordinate_event S s hs v ⟨n,i⟩,
    S.coordinate_ae ⟨n,i⟩ ((A.spectral S).P s v), S.coordinate_ae ⟨n,i⟩ v] with k h hv hw
  by_cases hk : A.value n k ∈ s <;> simpa [label, hv, hw, hk] using h

theorem spectral_bounded {f : X → ℂ} (hf : IsBoundedBorel f) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((A.spectral S).bounded f v) k =
      f (A.value n k) • S.wave n v k := by
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum A.label_measurable
      (A.coordinate_event S) hf v ⟨n,i⟩, S.coordinate_ae ⟨n,i⟩ ((A.spectral S).bounded f v),
      S.coordinate_ae ⟨n,i⟩ v] with k h hv hw
  exact hv.symm.trans (h.trans (congrArg (f (A.value n k) * ·) hw))

theorem spectral_graph {f : X → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((A.spectral S).mult f) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = f (A.value n k) • S.wave n v k := by
  rw [QG.Spectral.sectorGraph S.coordinate_sum A.label_measurable (A.coordinate_event S) hf]
  constructor
  · intro h n
    refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
    filter_upwards [h ⟨n,i⟩, S.coordinate_ae ⟨n,i⟩ w, S.coordinate_ae ⟨n,i⟩ v]
      with k hp hw hv
    exact hw.symm.trans (hp.trans (congrArg (f (A.value n k) * ·) hv))
  intro h i
  filter_upwards [h i.1, S.coordinate_ae i w, S.coordinate_ae i v] with k hp hw hv
  simp [hp, hw, hv, label]

def charge (hbar : ℝ) : ShellObservable Four where
  value _ := freeTotal hbar
  measurable n := by unfold freeTotal; fun_prop
  perm n σ k := Equiv.sum_comp σ fun j => hbar • (‖k j‖, k j)

def number : ShellObservable ℝ where
  value n _ := n
  measurable _ := measurable_const
  perm _ _ _ := rfl

end ShellObservable
end QG.Boson
