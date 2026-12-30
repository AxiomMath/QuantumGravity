import QG.Geometry.Hamiltonian.FrozenData

/-! The generator of a decaying lapse and shift is the constraint
integral itself. A single state neighborhood works for every weighted
multiplier, by taking a nonzero step along each multiplier line. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity

set_option synthInstance.maxSize 1024

def localDensity (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) : ℝ :=
  m.u x * scalarResidual c z p x + shiftDensity c z p m.Y x

private theorem integral_slope {f g h : Function3} {r : ℝ} (hr : r ≠ 0)
    (hf : Integrable f) (hg : Integrable g) (he : ∀ x, f x = g x + r * h x) :
    Integrable h ∧ (∫ x, h x) = r⁻¹ * ((∫ x, f x) - ∫ x, g x) := by
  have hh : h = fun x => r⁻¹ * (f x - g x) := funext fun x => by
    rw [he, add_sub_cancel_left, inv_mul_cancel_left₀ hr]
  rw [hh, integral_const_mul, integral_sub hf hg]
  exact ⟨(hf.sub hg).const_mul _, rfl⟩

private theorem density_line (c : Constants) (z : Fields) (p m : Potentials) (r : ℝ) (x : Space3) :
    z.hamiltonianDensity c p ⟨r • m.u, r • m.Y⟩ x =
      z.hamiltonianDensity c p ⟨0, 0⟩ x + r * localDensity c z p m x := by
  simp only [Fields.hamiltonianDensity, localDensity, shiftDensity, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_assoc r, ← Finset.mul_sum]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ} {c : Constants}
  {z : E → Fields} {p : E → Potentials} {y : E} {m : Potentials}

structure LocalAt (c : Constants) (z : E → Fields) (p : E → Potentials)
    (m : Potentials) (y : E) : Prop where
  integrable : ∀ᶠ w in 𝓝 y, Integrable (localDensity c (z w) (p w) m)
  variation (a : ℝ → E) : a 0 = y → DifferentiableAt ℝ a 0 →
    let X := generator c (z y) (p y) m.u m.Y
    let d := direction c (z ∘ a) (p ∘ a)
    Integrable (fun x => pairing (X x) (d x)) ∧
      HasDerivAt (fun t => ∫ x, localDensity c (z (a t)) (p (a t)) m x)
        (∫ x, pairing (X x) (d x)) 0

theorem local_of_frozen (H : RegularState c (z y) (p y))
    (hn : ContDiff ℝ 2 m.u) (hv : Current m.Y)
    (h₀ : FrozenAt c z p ⟨0, 0⟩ y) {r : ℝ} (hr : r ≠ 0)
    (h : FrozenAt c z p ⟨r • m.u, r • m.Y⟩ y) : LocalAt c z p m y := by
  have he := (h.integrable.and h₀.integrable).mono fun w hw =>
    integral_slope hr hw.1 hw.2 (density_line c (z w) (p w) m r)
  refine ⟨he.mono fun _ h' => h'.1, fun a ha hd => ?_⟩
  intro X d
  obtain ⟨hi, hD⟩ := h.variation a ha hd
  obtain ⟨hi₀, hD₀⟩ := h₀.variation a ha hd
  have hu : (1:Function3) + 0 = 1 := add_zero _
  dsimp only at hi₀ hD₀
  rw [hu] at hi₀ hD₀
  have ht := integral_slope hr hi hi₀ (fun x => pairing_line H hn hv r x (d x))
  refine ⟨ht.1, ?_⟩
  rw [ht.2]
  apply ((hD.sub hD₀).const_mul r⁻¹).congr_of_eventuallyEq
  have ht' := hd.continuousAt.tendsto
  rw [ha] at ht'
  exact (ht'.eventually he).mono fun _ h' => h'.2

theorem readPotential_zero : readPotential (0 : Unknown s) = ⟨0, 0⟩ := by
  simp only [readPotential, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
  rfl

theorem decaying_of_small (H : RegularState c (z y) (p y))
    (h : ∀ᶠ u : Unknown s in 𝓝 0, FrozenAt c z p (readPotential u) y)
    (u : Unknown s) : LocalAt c z p (readPotential u) y := by
  have h₀ := h.self_of_nhds
  rw [readPotential_zero] at h₀
  have ht : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ u)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hf⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ht.eventually h)).exists
  have he : readPotential (r • u) =
      ⟨r • (readPotential u).u, r • (readPotential u).Y⟩ := by
    rw [← (readPotential_smul r u).1, ← (readPotential_smul r u).2]
  rw [he] at hf
  exact local_of_frozen H (readPotential_smooth u).1
    (fun i => ((readPotential_smooth u).2 i).of_le (by norm_num)) h₀ hr.ne' hf

theorem local_variation {Z : E → FreeData s} {P : E → Unknown s}
    (hz : Z 0 = 0) (hp : P 0 = 0)
    (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0)
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (readData (Z y)) (readPotential (P y))) :
    ∀ᶠ y in 𝓝 0, ∀ u : Unknown s,
      LocalAt c (readData ∘ Z) (readPotential ∘ P) (readPotential u) y :=
  (small_frozen hz hp ha hb hs).mono fun _ h => decaying_of_small h.1 h.2

end QG.Geometry.Hamiltonian
