import QG.Canonical.BlackHoles.MovingProduct
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
import QG.Boson.Sectors
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! The full moving-cell coefficient space on the frozen Cartesian measure. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.MovingCellCoefficients

open QG.Canonical.MovingProduct
open QG.Boson (shell_perm_preserving screen_zero screen_add screen_smul)

/-- Hard energy and the momentum dual to the centre. -/
abbrev Base := ℝ × Space3

/-- Counting on the finitely many spin configurations is the Euclidean norm. -/
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Spins n)

/-- Each occupation and internal label has the joint Lebesgue measure in `Admissible`. -/
abbrev Ambient (n : ℕ) := Lp (SpinSpace n) 2 (volume : Measure (Base × Shell n))

/-- The frozen joint support cut. -/
def support (a : Cell) (c : Constants) (first n : ℕ) : Set (Base × Shell n) :=
  {z | first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1.1 z.1.2 n z.2 c}

private def SectorEquations {n : ℕ} (f : Sector n) : Prop :=
  (∀ π : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ∀ σ, f (k ∘ π) (σ ∘ π) = f k σ) ∧
  ∀ᵐ k ∂volume, ∀ σ j, Screen (k j) fun s => f k (Function.update σ j s)

private def Equations (a : Cell) (c : Constants) (first : ℕ) {n : ℕ} (f : Raw n) : Prop :=
  ∀ᵐ z ∂(volume : Measure Base), SectorEquations (f z) ∧
    ∀ᵐ k ∂volume, (z, k) ∉ support a c first n → f z k = 0

private def rep {n : ℕ} (f : Ambient n) : Raw n := fun z k σ => f (z, k) σ

private theorem equations_congr {a : Cell} {c : Constants} {first n : ℕ} {f g : Raw n}
    (h : ∀ᵐ z ∂(volume : Measure Base), f z =ᵐ[volume] g z)
    (hf : Equations a c first f) : Equations a c first g := by
  filter_upwards [h, hf] with z hz hfz
  refine ⟨⟨fun π => ?_, ?_⟩, ?_⟩
  · filter_upwards [hfz.1.1 π, hz, (shell_perm_preserving π).quasiMeasurePreserving.ae hz]
      with k hk he hπ σ
    rw [← he, ← hπ, hk]
  · filter_upwards [hfz.1.2, hz] with k hs he
    simpa only [← he] using hs
  · filter_upwards [hfz.2, hz] with k hs he hk
    rw [← he, hs hk]

private theorem equations_zero (a : Cell) (c : Constants) (first n : ℕ) :
    Equations a c first (0 : Raw n) :=
  Eventually.of_forall fun _ => ⟨⟨fun _ => Eventually.of_forall fun _ _ => rfl,
    Eventually.of_forall fun k _ j => screen_zero (k j)⟩, Eventually.of_forall fun _ _ => rfl⟩

private theorem equations_add {a : Cell} {c : Constants} {first n : ℕ} {f g : Raw n}
    (hf : Equations a c first f) (hg : Equations a c first g) : Equations a c first (f + g) := by
  filter_upwards [hf, hg] with z hfz hgz
  refine ⟨⟨fun π => ?_, ?_⟩, ?_⟩
  · filter_upwards [hfz.1.1 π, hgz.1.1 π] with k hfk hgk σ
    simp only [Pi.add_apply, hfk σ, hgk σ]
  · filter_upwards [hfz.1.2, hgz.1.2] with k hfk hgk σ j
    exact screen_add (hfk σ j) (hgk σ j)
  · filter_upwards [hfz.2, hgz.2] with k hfk hgk hk
    simp only [Pi.add_apply, hfk hk, hgk hk, add_zero]

private theorem equations_smul {a : Cell} {c : Constants} {first n : ℕ} {f : Raw n}
    (u : ℂ) (hf : Equations a c first f) : Equations a c first (u • f) := by
  filter_upwards [hf] with z hfz
  refine ⟨⟨fun π => ?_, ?_⟩, ?_⟩
  · filter_upwards [hfz.1.1 π] with k hfk σ
    simp only [Pi.smul_apply, hfk σ]
  · filter_upwards [hfz.1.2] with k hfk σ j
    exact screen_smul u (hfk σ j)
  · filter_upwards [hfz.2] with k hfk hk
    simp only [Pi.smul_apply, hfk hk, smul_zero]

/-- Closed permutation, screen, and support conditions at one occupation. -/
def sector (a : Cell) (c : Constants) (first n : ℕ) : Submodule ℂ (Ambient n) where
  carrier := {f | Equations a c first (rep f)}
  zero_mem' := by
    apply equations_congr (f := 0) _ (equations_zero a c first n)
    exact Measure.ae_ae_of_ae_prod <|
      (Lp.coeFn_zero (SpinSpace n) 2 (volume : Measure (Base × Shell n))).mono fun _ h =>
        (congrArg WithLp.ofLp h).symm
  add_mem' := by
    intro f g hf hg
    apply equations_congr _ (equations_add hf hg)
    exact Measure.ae_ae_of_ae_prod <| (Lp.coeFn_add f g).mono fun _ h =>
      (congrArg WithLp.ofLp h).symm
  smul_mem' := by
    intro u f hf
    apply equations_congr _ (equations_smul u hf)
    exact Measure.ae_ae_of_ae_prod <| (Lp.coeFn_smul u f).mono fun _ h =>
      (congrArg WithLp.ofLp h).symm

private theorem screen_closed (k : Space3) : IsClosed {v : Fibre | Screen k v} := by
  simp only [Screen, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_apply (tt i j)) (continuous_apply (tt j i))).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (tt i i)) continuous_const
  · exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (tt i j))) continuous_const

/-- Joint L² convergence preserves the iterated-a.e. symmetry and support constraints. -/
theorem isClosed_sector (a : Cell) (c : Constants) (first n : ℕ) :
    IsClosed (sector a c first n : Set (Ambient n)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hL := Measure.ae_ae_of_ae_prod hu
  have hE (m : ℕ) : Equations a c first (rep (f (u m))) := hf (u m)
  change Equations a c first (rep g)
  filter_upwards [hL, ae_all_iff.mpr hE] with z hz hE
  refine ⟨⟨fun π => ?_, ?_⟩, ?_⟩
  · have hp := ae_all_iff.mpr (fun m => (hE m).1.1 π)
    filter_upwards [hz, (shell_perm_preserving π).quasiMeasurePreserving.ae hz, hp]
      with k hk hkπ hp σ
    have hl := (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) (σ ∘ π)).continuousAt.tendsto.comp hkπ
    have hr := (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) σ).continuousAt.tendsto.comp hk
    change Tendsto (fun m => rep (f (u m)) z (k ∘ π) (σ ∘ π)) atTop
      (𝓝 (rep g z (k ∘ π) (σ ∘ π))) at hl
    simp_rw [fun m => hp m σ] at hl
    exact tendsto_nhds_unique hl hr
  · filter_upwards [hz, ae_all_iff.mpr (fun m => (hE m).1.2)] with k hk hs σ j
    change (fun s => rep g z k (Function.update σ j s)) ∈ {v : Fibre | Screen (k j) v}
    refine (screen_closed (k j)).mem_of_tendsto (b := atTop)
      (f := fun m s => rep (f (u m)) z k (Function.update σ j s)) ?_ (Eventually.of_forall fun m => hs m σ j)
    exact tendsto_pi_nhds.mpr fun s =>
      (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) (Function.update σ j s)).continuousAt.tendsto.comp hk
  · filter_upwards [hz, ae_all_iff.mpr (fun m => (hE m).2)] with k hk hs hnot
    funext σ
    have hl := (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) σ).continuousAt.tendsto.comp hk
    have he (m : ℕ) : rep (f (u m)) z k σ = 0 := congrFun (hs m hnot) σ
    change Tendsto (fun m => rep (f (u m)) z k σ) atTop (𝓝 (rep g z k σ)) at hl
    simp_rw [he] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds

instance sectorComplete (a : Cell) (c : Constants) (first n : ℕ) : CompleteSpace (sector a c first n) :=
  (isClosed_sector a c first n).completeSpace_coe

instance sectorSeparable (a : Cell) (c : Constants) (first n : ℕ) : SeparableSpace (sector a c first n) := by
  let : IsSeparable (volume : Measure (Base × Shell n)) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (Ambient n) := Lp.SecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.separableSpace

/-- The countable coefficient labels retain every admitted internal index. -/
abbrev Label (N : ℕ) := ℕ × {i : Internal // i.allowed N}

/-- The full moving-cell Hilbert sum. The sector coordinate includes occupation zero. -/
abbrev State (a : Cell) (c : Constants) (first N : ℕ) :=
  lp (fun q : Label N => sector a c first q.1) 2

private theorem separable_state (a : Cell) (c : Constants) (first N : ℕ) :
    SeparableSpace (State a c first N) := by
  let finiteSum (s : Finset (Label N)) (f : ∀ i : s, sector a c first i.1.1) : State a c first N :=
    ∑ i : s, lp.single 2 i.1 (f i)
  let D := ⋃ s : Finset (Label N), Set.range (finiteSum s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (p := 2) (E := fun q : Label N => sector a c first q.1) i.1).continuous.comp
        (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, (fun i => v i.1), ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

/-- The carrier of the full moving-cell product before the physical attachment. -/
def hilbert (a : Cell) (c : Constants) (first N : ℕ) : Hilbert where
  E := State a c first N
  separable := separable_state a c first N

/-- Read the raw coefficients with literal zeros at forbidden internal indices. -/
def raw {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) (n : ℕ) (i : Internal) : Raw n :=
  if h : i.allowed N then rep (v (n, ⟨i, h⟩)).val else 0

private theorem rep_joint_memLp {n : ℕ} (f : Ambient n) (σ : Spins n) :
    MemLp (fun z : Base × Shell n => rep f z.1 z.2 σ) 2 volume :=
  (PiLp.proj 2 (fun _ : Spins n => ℂ) (𝕜 := ℂ) σ).comp_memLp f

private theorem rep_slice_memLp {n : ℕ} (f : Ambient n) :
    ∀ᵐ z ∂(volume : Measure Base), ∀ σ, MemLp (fun k => rep f z k σ) 2 volume := by
  apply ae_all_iff.mpr
  intro σ
  exact BindingSourceFubini.ae_memLp_fibreSection (rep_joint_memLp f σ)

private theorem rep_norm_sq {n : ℕ} (f : Ambient n) :
    (∫ z : Base × Shell n, ∑ σ, ‖rep f z.1 z.2 σ‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  norm_cast
  simp only [EuclideanSpace.norm_sq_eq, rep]

private theorem state_sum {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) :
    HasSum (fun q => ‖v q‖ ^ 2) (‖v‖ ^ 2) := by
  have hs := (lp.memℓp v).summable (by norm_num)
  have hn := lp.norm_rpow_eq_tsum (by norm_num) v
  have hh := hs.hasSum
  rw [← hn] at hh
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using hh

private def labelEmbedding (N : ℕ) : Label N ↪ ℕ × Internal where
  toFun q := (q.1, q.2.val)
  inj' q r h := by
    change (q.1, q.2.val) = (r.1, r.2.val) at h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

/-- The frozen norm is the square of the Hilbert sum norm, including all spins. -/
theorem raw_norm {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) :
    HasSum (fun q : ℕ × Internal => ∫ z : Base × Shell q.1, ∑ σ, ‖raw v q.1 q.2 z.1 z.2 σ‖ ^ 2) (‖v‖ ^ 2) := by
  apply ((hasSum_extend_zero (labelEmbedding N).injective).mpr (state_sum v)).congr_fun
  rintro ⟨n, i⟩
  by_cases hi : i.allowed N
  · rw [show (n, i) = labelEmbedding N (n, ⟨i, hi⟩) from rfl,
      (labelEmbedding N).injective.extend_apply]
    change (∫ z : Base × Shell n, ∑ σ, ‖raw v n i z.1 z.2 σ‖ ^ 2) = _
    rw [raw, dite_eq_left hi, rep_norm_sq]
    rfl
  · rw [raw, dite_eq_right hi, Function.extend_apply' (f := labelEmbedding N) _ _ _]
    · simp
    · rintro ⟨q, hq⟩
      have he : q.2.val = i := congrArg Prod.snd hq
      exact hi (he ▸ q.2.property)

/-- Every coefficient read satisfies exactly the frozen admissibility conditions. -/
theorem raw_admissible {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) :
    Admissible a c first N (raw v) := by
  refine ⟨fun n i hi => dite_eq_right hi, ?_, ?_, (raw_norm v).summable⟩
  · intro n i
    by_cases hi : i.allowed N
    · rw [raw, dite_eq_left hi]
      let f := v (n, ⟨i, hi⟩)
      filter_upwards [f.property, rep_slice_memLp f.val] with z hz hLp
      exact ⟨⟨hLp, hz.1⟩, hz.2⟩
    · rw [raw, dite_eq_right hi]
      exact Eventually.of_forall fun _ => ⟨⟨fun σ => MemLp.zero,
        fun _ => Eventually.of_forall fun _ _ => rfl,
        Eventually.of_forall fun k _ j => screen_zero (k j)⟩,
        Eventually.of_forall fun _ _ => rfl⟩
  · intro n i σ
    by_cases hi : i.allowed N
    · rw [raw, dite_eq_left hi]
      exact rep_joint_memLp _ σ
    · rw [raw, dite_eq_right hi]
      exact MemLp.zero

private def pack {n : ℕ} (g : Raw n) (z : Base × Shell n) : SpinSpace n :=
  WithLp.toLp 2 (g z.1 z.2)

private theorem pack_memLp {n : ℕ} (g : Raw n)
    (hg : ∀ σ, MemLp (fun z : Base × Shell n => g z.1 z.2 σ) 2 volume) : MemLp (pack g) 2 volume :=
  (EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval hg)

private theorem pack_rep {n : ℕ} (g : Raw n)
    (hg : ∀ σ, MemLp (fun z : Base × Shell n => g z.1 z.2 σ) 2 volume) :
    (fun z : Base × Shell n => rep ((pack_memLp g hg).toLp (pack g)) z.1 z.2) =ᵐ[volume]
      (fun z => g z.1 z.2) :=
  (pack_memLp g hg).coeFn_toLp.mono fun _ h => congrArg WithLp.ofLp h

private def packSector {a : Cell} {c : Constants} {first n : ℕ} (g : Raw n)
    (joint : ∀ σ, MemLp (fun z : Base × Shell n => g z.1 z.2 σ) 2 volume)
    (cut : Equations a c first g) : sector a c first n :=
  ⟨(pack_memLp g joint).toLp (pack g),
    equations_congr (Measure.ae_ae_eq_curry_of_prod (pack_rep g joint).symm) cut⟩

private theorem packSector_norm {a : Cell} {c : Constants} {first n : ℕ} (g : Raw n)
    (joint : ∀ σ, MemLp (fun z : Base × Shell n => g z.1 z.2 σ) 2 volume)
    (cut : Equations a c first g) :
    ‖packSector g joint cut‖ ^ 2 = ∫ z : Base × Shell n, ∑ σ, ‖g z.1 z.2 σ‖ ^ 2 := by
  change ‖(packSector g joint cut).val‖ ^ 2 = _
  rw [← rep_norm_sq]
  apply integral_congr_ae
  filter_upwards [pack_rep g joint] with z hz
  change (∑ σ, ‖rep ((pack_memLp g joint).toLp (pack g)) z.1 z.2 σ‖ ^ 2) = _
  rw [hz]

private def makeSector {a : Cell} {c : Constants} {first N : ℕ} {g : ∀ n, Internal → Raw n}
    (hg : Admissible a c first N g) (q : Label N) : sector a c first q.1 :=
  packSector (g q.1 q.2.val) (hg.2.2.1 q.1 q.2.val)
    ((hg.2.1 q.1 q.2.val).mono fun _ h => ⟨h.1.2, h.2⟩)

/-- Package every admissible raw family into the exact moving-cell Hilbert sum. -/
def ofAdmissible {a : Cell} {c : Constants} {first N : ℕ} {g : ∀ n, Internal → Raw n}
    (hg : Admissible a c first N g) : State a c first N :=
  ⟨makeSector hg, memℓp_gen (by
    have hs := hg.2.2.2.comp_injective (labelEmbedding N).injective
    change Summable (fun q : Label N => ∫ z : Base × Shell q.1,
      ∑ σ, ‖g q.1 q.2.val z.1 z.2 σ‖ ^ 2) at hs
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hs.congr fun q => (packSector_norm (g q.1 q.2.val)
      (hg.2.2.1 q.1 q.2.val) ((hg.2.1 q.1 q.2.val).mono fun _ h => ⟨h.1.2, h.2⟩)).symm)⟩

/-- The reading map fills the whole admissible coefficient space up to the
joint almost-everywhere equivalence in `ProductCoordinates.full`. -/
theorem ofAdmissible_raw {a : Cell} {c : Constants} {first N : ℕ} {g : ∀ n, Internal → Raw n}
    (hg : Admissible a c first N g) (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => raw (ofAdmissible hg) n i z.1 z.2 σ) =ᵐ[volume]
      (fun z => g n i z.1 z.2 σ) := by
  by_cases hi : i.allowed N
  · rw [raw, dite_eq_left hi]
    change (fun z : Base × Shell n => rep ((pack_memLp (g n i) (hg.2.2.1 n i)).toLp (pack (g n i))) z.1 z.2 σ)
      =ᵐ[volume] (fun z => g n i z.1 z.2 σ)
    exact (pack_rep (g n i) (hg.2.2.1 n i)).mono fun _ h => congrFun h σ
  · rw [raw, dite_eq_right hi, hg.1 n i hi]


section LinearRepresentatives

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X}

private def memLpFunctions (μ : Measure X) : Submodule ℂ (X → E) where
  carrier := {f | MemLp f 2 μ}
  zero_mem' := MemLp.zero
  add_mem' hf hg := hf.add hg
  smul_mem' a _ hf := hf.const_smul a

private def quotient (μ : Measure X) : memLpFunctions (E := E) μ →ₗ[ℂ] Lp E 2 μ where
  toFun f := f.property.toLp f.val
  map_add' f g := MemLp.toLp_add f.property g.property
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(f.property.const_smul a).coeFn_toLp, f.property.coeFn_toLp,
      Lp.coeFn_smul a (f.property.toLp f.val)] with z h₁ h₂ h₃
    exact h₁.trans (h₃.trans (congrArg (a • ·) h₂)).symm

private theorem quotient_surjective (μ : Measure X) : Function.Surjective (quotient (E := E) μ) := by
  intro f
  exact ⟨⟨f, Lp.memLp f⟩, Lp.ext (Lp.memLp f).coeFn_toLp⟩

private theorem quotient_section (μ : Measure X) :
    ∃ s : Lp E 2 μ →ₗ[ℂ] memLpFunctions μ, (quotient μ).comp s = LinearMap.id :=
  (quotient μ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (quotient_surjective μ))

/-- An algebraic choice of representatives makes the read literally linear.
Its equality to the usual `Lp` coercion is almost everywhere for each vector. -/
def linearRepresentative (μ : Measure X) : Lp E 2 μ →ₗ[ℂ] (X → E) :=
  (memLpFunctions μ).subtype.comp (Classical.choose (quotient_section μ))

theorem linearRepresentative_ae (f : Lp E 2 μ) : linearRepresentative μ f =ᵐ[μ] f := by
  let g := Classical.choose (quotient_section (E := E) μ) f
  have h : quotient μ g = f := DFunLike.congr_fun (Classical.choose_spec (quotient_section (E := E) μ)) f
  change (g.val : X → E) =ᵐ[μ] (f : X → E)
  rw [← h]
  exact g.property.coeFn_toLp.symm

end LinearRepresentatives

private theorem coefficient_integral_congr {f g : ∀ n, Internal → Raw n}
    (h : ∀ n i σ, (fun z : Base × Shell n => f n i z.1 z.2 σ) =ᵐ[volume]
      (fun z => g n i z.1 z.2 σ)) (q : ℕ × Internal) :
    (∫ z : Base × Shell q.1, ∑ σ, ‖f q.1 q.2 z.1 z.2 σ‖ ^ 2) =
      ∫ z : Base × Shell q.1, ∑ σ, ‖g q.1 q.2 z.1 z.2 σ‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (h q.1 q.2)] with z hz
  exact Finset.sum_congr rfl fun σ _ => congrArg (fun u : ℂ => ‖u‖ ^ 2) (hz σ)

private theorem admissible_congr {a : Cell} {c : Constants} {first N : ℕ} {f g : ∀ n, Internal → Raw n}
    (hf : Admissible a c first N f) (zero : ∀ n i, ¬ i.allowed N → g n i = 0)
    (h : ∀ n i σ, (fun z : Base × Shell n => f n i z.1 z.2 σ) =ᵐ[volume]
      (fun z => g n i z.1 z.2 σ)) : Admissible a c first N g := by
  refine ⟨zero, ?_, fun n i σ => (hf.2.2.1 n i σ).ae_eq (h n i σ), ?_⟩
  · intro n i
    have hp : (fun z : Base × Shell n => f n i z.1 z.2) =ᵐ[volume]
        (fun z => g n i z.1 z.2) := (ae_all_iff.mpr (h n i)).mono fun _ h => funext h
    have hs : Equations a c first (f n i) := (hf.2.1 n i).mono fun _ h => ⟨h.1.2, h.2⟩
    have ht := equations_congr (Measure.ae_ae_eq_curry_of_prod hp) hs
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hp, hf.2.1 n i, ht] with z he hz ht
    exact ⟨⟨fun σ => (hz.1.1 σ).ae_eq (he.mono fun k h => congrFun h σ), ht.1⟩, ht.2⟩
  · exact hf.2.2.2.congr (coefficient_integral_congr h)

/-- The physical split and its travelling pair coefficients are independent of the cell support cut. -/
structure InternalCoordinates {c : Constants} (x : Realized c) (N : ℕ) where
  positive : 0 < N
  internal : Hilbert
  complement : Hilbert
  split : Split x.H complement internal
  basis : HilbertBasis {i : Internal // i.allowed N} ℂ complement.E
  coefficient : ∀ n, internal.E →ₗ[ℂ] (Internal → Sector n)
  forbidden : ∀ n i, ¬ i.allowed N → ∀ u, coefficient n u i = 0
  onPair : ∀ n t u, ∀ᵐ k ∂volume, ∀ i σ, coefficient n (split.pair t u) i k σ =
    if hi : i.allowed N then x.F.wave n t k σ * ⟪basis ⟨i, hi⟩, u⟫_ℂ else 0
  norm : ∀ u, HasSum (fun q : ℕ × Internal => ∫ k : Shell q.1, ∑ σ, ‖coefficient q.1 u q.2 k σ‖ ^ 2) (‖u‖ ^ 2)

/-- The remaining disintegration is a Bochner section of the prescribed split.
The agreement is tested on exactly the joint scalar laws of the frozen fibre. -/
structure SectionCoordinates {c : Constants} {x : Realized c} {N : ℕ}
    (I : InternalCoordinates x N) (a : Cell) (first : ℕ) where
  curry : State a c first N →ₗ[ℂ] Lp I.internal.E 2 (volume : Measure Base)
  reads : ∀ v n i σ,
    (fun z : Base × Shell n => I.coefficient n (curry v z.1) i z.2 σ) =ᵐ[volume]
      (fun z => raw v n i z.1 z.2 σ)

set_option maxHeartbeats 1000000 in
private def literalFibre {c : Constants} {x : Realized c} {N : ℕ}
    {I : InternalCoordinates x N} {a : Cell} {first : ℕ} (D : SectionCoordinates I a first) :
    State a c first N →ₗ[ℂ] (ℝ → Space3 → I.internal.E) :=
  let curry : (Base → I.internal.E) →ₗ[ℂ] (ℝ → Space3 → I.internal.E) :=
    { toFun := Function.curry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  curry.comp ((linearRepresentative (volume : Measure Base)).comp D.curry)

set_option maxHeartbeats 1000000 in
private theorem literalFibre_read {c : Constants} {x : Realized c} {N : ℕ}
    {I : InternalCoordinates x N} {a : Cell} {first : ℕ} (D : SectionCoordinates I a first)
    (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => I.coefficient n (literalFibre D v z.1.1 z.1.2) i z.2 σ) =ᵐ[volume]
      (fun z => raw v n i z.1 z.2 σ) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (linearRepresentative_ae (D.curry v)), D.reads v n i σ]
    with z hz h
  change I.coefficient n (linearRepresentative volume (D.curry v) z.1) i z.2 σ = _
  exact (congrArg (fun u => I.coefficient n u i z.2 σ) hz).trans h

set_option maxHeartbeats 1000000 in
/-- Assemble the frozen product coordinates once the prescribed physical split,
pair coefficients and Bochner section are supplied. Admissibility, fullness
and the full-cell norm follow from the coefficient-space construction. -/
def productCoordinates {c : Constants} {x : Realized c} {N : ℕ}
    (I : InternalCoordinates x N) {a : Cell} {first : ℕ} (D : SectionCoordinates I a first) :
    ProductCoordinates x first a where
  H := hilbert a c first N
  internal := I.internal
  digits := N
  nonemptyDigits := I.positive
  complement := I.complement
  split := I.split
  basis := I.basis
  fibre := literalFibre D
  coefficient := I.coefficient
  onPair := I.onPair
  internalNorm := I.norm
  admissible v := admissible_congr (raw_admissible v)
    (fun n i hi => funext fun z => I.forbidden n i hi (literalFibre D v z.1 z.2))
    (fun n i σ => (literalFibre_read D v n i σ).symm)
  full g hg := ⟨ofAdmissible hg, fun n i σ =>
    (literalFibre_read D (ofAdmissible hg) n i σ).trans (ofAdmissible_raw hg n i σ)⟩
  norm v := by
    apply (raw_norm v).congr_fun
    intro q
    exact coefficient_integral_congr
      (f := fun n i z => I.coefficient n (literalFibre D v z.1 z.2) i)
      (g := raw v) (literalFibre_read D v) q

end QG.Scalar.Binding.MovingCellCoefficients
