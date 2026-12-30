import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockRealization
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Assemble the travelling and filling occupations at a fixed hard count. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.ReserveFibre
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.MovingBlockSymmetrization

private def splitIndex (n h l : ℕ) : Fin n ⊕ Fin h ⊕ Fin l ≃ Fin (n + (h + l)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

private theorem block_splitIndex {n h l : ℕ} (i : Fin n ⊕ Fin h ⊕ Fin l) :
    block (n := n) (h := h) (l := l) (splitIndex n h l i) = .travel ↔
      ∃ j, i = Sum.inl j := by
  change (match (splitIndex n h l).symm (splitIndex n h l i) with
    | .inl _ => Block.travel
    | .inr (.inl _) => Block.hard
    | .inr (.inr _) => Block.filling) = .travel ↔ _
  rw [Equiv.symm_apply_apply]
  rcases i with j | (j | j) <;> simp

private def travelSlots (n h l : ℕ) :
    Fin n ≃ {i : Fin (n + (h + l)) // block (n := n) (h := h) (l := l) i = .travel} :=
  Equiv.ofBijective
    (fun j => ⟨splitIndex n h l (.inl j), (block_splitIndex (.inl j)).2 ⟨j, rfl⟩⟩)
    ⟨fun i j hij => Sum.inl.inj ((splitIndex n h l).injective (congrArg Subtype.val hij)),
      fun ⟨i, hi⟩ => by
        obtain ⟨j, rfl⟩ := (splitIndex n h l).surjective i
        obtain ⟨k, rfl⟩ := (block_splitIndex j).1 hi
        exact ⟨k, Subtype.ext rfl⟩⟩

/-- Number of momenta in the travelling region of a physical occupation. -/
def travelCount {N : ℕ} (band : Block → Set Space3) (p : Shell N) : ℕ :=
  Fintype.card {i : Fin N // p i ∈ band .travel}

theorem travelCount_perm {N : ℕ} (band : Block → Set Space3) (p : Shell N)
    (π : Equiv.Perm (Fin N)) : travelCount band (p ∘ π) = travelCount band p :=
  Fintype.card_congr (π.subtypeEquiv fun _ => Iff.rfl)

theorem travelCount_admitted {n h l : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {p : Shell (n + (h + l))} (hp : Admitted band p) : travelCount band p = n := by
  have he (i : Fin (n + (h + l))) : p i ∈ band .travel ↔
      block (n := n) (h := h) (l := l) i = .travel := by
    constructor
    · intro hi
      by_contra hne
      exact (Set.disjoint_left.mp (hb hne)) (hp i) hi
    · intro hi
      simpa only [hi] using hp i
  simpa [travelCount] using (Fintype.card_congr
    ((Equiv.subtypeEquivRight he).trans (travelSlots n h l).symm))

theorem assemble_travelCount {n h l : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    ∀ᵐ p ∂volume, ∀ σ, assemble u p σ ≠ 0 → travelCount band p = n := by
  filter_upwards [assemble_support hu] with p hp σ hσ
  obtain ⟨π, hπ, _⟩ := hp σ hσ
  exact (travelCount_perm band p π).symm.trans (travelCount_admitted hb hπ)

/-- Travelling and filling counts with the indicated total and a fixed hard count. -/
def Counts (h N : ℕ) := {q : ℕ × ℕ // q.1 + (h + q.2) = N}

namespace Counts

variable {h N : ℕ}

instance : Fintype (Counts h N) :=
  Fintype.ofInjective (fun q : Counts h N => (⟨q.val.1, by have := q.property; omega⟩ : Fin (N+1)))
    (by intro q r he
        have hfst : q.val.1 = r.val.1 := congrArg Fin.val he
        have hq := q.property
        have hr := r.property
        exact Subtype.ext (Prod.ext hfst (by omega)))

theorem ext_travel {q r : Counts h N} (he : q.val.1 = r.val.1) : q = r := by
  have hq := q.property
  have hr := r.property
  exact Subtype.ext (Prod.ext he (by omega))

def original (h n l : ℕ) : Counts h (n + (h + l)) := ⟨(n,l), rfl⟩

def partition (h : ℕ) : (ℕ × ℕ) ≃ (Σ N, Counts h N) where
  toFun q := ⟨q.1 + (h + q.2), ⟨q,rfl⟩⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨N, q, rfl⟩; rfl

end Counts

abbrev OccupationCoefficients (h : ℕ) :=
  (n l : ℕ) → Shell n × Shell h × Shell l → Spins n → Spins l → ℂ

def occupationMass {h : ℕ} (g : OccupationCoefficients h) (q : ℕ × ℕ) : ℝ :=
  ∫ p : Shell q.1 × Shell h × Shell q.2, ∑ t : Spins q.1, ∑ f : Spins q.2, ‖g q.1 q.2 p t f‖ ^ 2
    ∂((volume : Measure (Shell q.1)).prod ((volume : Measure (Shell h)).prod volume))

theorem occupationMass_nonneg {h : ℕ} (g : OccupationCoefficients h) (q : ℕ × ℕ) :
    0 ≤ occupationMass g q :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

structure AdmissibleOccupations {h : ℕ} (band : Block → Set Space3) (g : OccupationCoefficients h) : Prop where
  blocks : ∀ n l, OrderedBlocks band (orderedCoefficient (g n l))
  summable : Summable (occupationMass g)

private def piece {h N : ℕ} (g : OccupationCoefficients h) (q : Counts h N) : Sector N :=
  q.property ▸ assemble (orderedCoefficient (g q.val.1 q.val.2))

/-- The physical wave sums finitely over the partition of one occupation. -/
def occupationSector {h : ℕ} (g : OccupationCoefficients h) (N : ℕ) : Sector N :=
  ∑ q : Counts h N, piece g q

private theorem piece_valid {h N : ℕ} {band : Block → Set Space3} {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) (q : Counts h N) : SymmetricSector (piece g q) := by
  rcases q with ⟨⟨n,l⟩, rfl⟩
  exact assemble_valid (hg.blocks n l)

private theorem piece_travelCount {h N : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j)) {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) (q : Counts h N) :
    ∀ᵐ p ∂volume, ∀ σ, piece g q p σ ≠ 0 → travelCount band p = q.val.1 := by
  rcases q with ⟨⟨n,l⟩, rfl⟩
  exact assemble_travelCount hb (hg.blocks n l)

private theorem piece_mass {h N : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j)) {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) (q : Counts h N) :
    (sectorInner (piece g q) (piece g q)).re = occupationMass g q.val := by
  rcases q with ⟨⟨n,l⟩, rfl⟩
  simpa only [piece, occupationMass, orderedCoefficient_append] using
    assemble_product_mass hb (hg.blocks n l)

theorem occupationSector_valid {h : ℕ} {band : Block → Set Space3} {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) (N : ℕ) : SymmetricSector (occupationSector g N) := by
  refine ⟨fun σ => ?_, fun π => ?_, ?_⟩
  · simpa only [occupationSector, Finset.sum_apply] using
      memLp_finsetSum Finset.univ (fun q _ => (piece_valid hg q).1 σ)
  · filter_upwards [ae_all_iff.2 (fun q : Counts h N => (piece_valid hg q).2.1 π)] with p hp σ
    simp only [occupationSector, Finset.sum_apply, hp]
  · filter_upwards [ae_all_iff.2 (fun q : Counts h N => (piece_valid hg q).2.2)] with p hp σ j
    let f (q : Counts h N) : Fibre := fun a => piece g q p (Function.update σ j a)
    have hs : Screen (p j) (∑ q, f q) :=
      Finset.sum_induction f (Screen (p j)) (fun _ _ => QG.Boson.screen_add)
        (QG.Boson.screen_zero _) (fun q _ => hp q σ j)
    convert hs using 1
    funext a
    simp only [occupationSector, f, Finset.sum_apply]

private theorem norm_sum_disjoint {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hv : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) : ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : ι) (hj : j ≠ i) : v j = 0 := by
      by_contra hne
      exact hj (hv j i hne hi)
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp)]
  · push Not at h
    simp [h]

theorem occupationSector_mass {h : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j)) {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) (N : ℕ) :
    (sectorInner (occupationSector g N) (occupationSector g N)).re =
      ∑ q : Counts h N, occupationMass g q.val := by
  simp_rw [← piece_mass hb hg, QG.Scalar.Scattering.sectorInner_diag_re]
  rw [← integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun σ _ =>
    ((piece_valid hg q).1 σ).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun q : Counts h N => piece_travelCount hb hg q)] with p hp
  simp only [occupationSector, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => norm_sum_disjoint (fun q => piece g q p σ)
    (fun q r hq hr => Counts.ext_travel ((hp q σ hq).symm.trans (hp r σ hr)))

theorem occupationSector_ordered {h n l : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j)) {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) :
    ∀ᵐ p ∂volume, Admitted band p → ∀ σ,
      occupationSector g (n + (h + l)) p σ = assemble (orderedCoefficient (g n l)) p σ := by
  filter_upwards [ae_all_iff.2 (fun q : Counts h (n + (h + l)) => piece_travelCount hb hg q)]
    with p hp ha σ
  simp only [occupationSector, Finset.sum_apply]
  rw [Finset.sum_eq_single (Counts.original h n l)]
  · rfl
  · intro q _ hq
    by_contra hne
    exact hq (Counts.ext_travel ((hp q σ hne).symm.trans (travelCount_admitted hb ha)))
  · simp

private theorem summable_partition_mass {h : ℕ} {g : OccupationCoefficients h}
    (hg : Summable (occupationMass g)) :
    Summable (fun q : Σ N, Counts h N => occupationMass g q.2.val) :=
  (Counts.partition h).symm.summable_iff.mpr hg

theorem occupationSector_summable {h : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j)) {g : OccupationCoefficients h}
    (hg : AdmissibleOccupations band g) :
    Summable fun N => (sectorInner (occupationSector g N) (occupationSector g N)).re := by
  have hp := (summable_sigma_of_nonneg (fun q : Σ N, Counts h N => occupationMass_nonneg g q.2.val)).mp
    (summable_partition_mass hg.summable)
  simpa only [tsum_fintype, occupationSector_mass hb hg] using hp.2

/-- Use fullness of the same physical Fock realization for all occupations. -/
def attachOccupations {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) : H.E :=
  (F.full (occupationSector g) (occupationSector_valid hg) (occupationSector_summable hb hg)).choose

theorem attachOccupations_wave {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) (N : ℕ) :
    F.wave N (attachOccupations F hb hg) =ᵐ[volume] occupationSector g N :=
  (F.full (occupationSector g) (occupationSector_valid hg) (occupationSector_summable hb hg)).choose_spec N

theorem attachOccupations_norm {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) :
    ‖attachOccupations F hb hg‖ ^ 2 = ∑' q : ℕ × ℕ, occupationMass g q := by
  have hs := (QG.Scalar.Scattering.fock_sector_diagonal_hasSum F (attachOccupations F hb hg)).congr_fun
    (fun N => congrArg Complex.re (QG.Boson.sectorInner_congr
      (attachOccupations_wave F hb hg N) (attachOccupations_wave F hb hg N)).symm)
  calc
    ‖attachOccupations F hb hg‖ ^ 2 = ∑' N, ∑ q : Counts h N, occupationMass g q.val :=
      hs.tsum_eq.symm.trans (tsum_congr (occupationSector_mass hb hg))
    _ = ∑' N, ∑' q : Counts h N, occupationMass g q.val :=
      tsum_congr fun N => (tsum_fintype (fun q : Counts h N => occupationMass g q.val)).symm
    _ = ∑' q : Σ N, Counts h N, occupationMass g q.2.val :=
      (Summable.tsum_sigma' (fun _ => Summable.of_finite) (summable_partition_mass hg.summable)).symm
    _ = ∑' q : ℕ × ℕ, occupationMass g q :=
      (Counts.partition h).symm.tsum_eq (occupationMass g)

/-- On the admitted ordered shell, all other count components vanish. -/
theorem attachOccupations_ordered {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h n l : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) :
    ∀ᵐ p ∂volume, Admitted band p → ∀ σ,
      F.wave (n + (h + l)) (attachOccupations F hb hg) p σ = assemble (orderedCoefficient (g n l)) p σ := by
  filter_upwards [attachOccupations_wave F hb hg (n + (h + l)), occupationSector_ordered hb hg]
    with p hp ho ha σ
  exact (congrFun hp σ).trans (ho ha σ)

/-- Exact ordered product-momentum read including the scalar hard spin string. -/
theorem attachOccupations_append {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h n l : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) :
    ∀ᵐ p : Shell n × Shell h × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      (∀ i, p.1 i ∈ band .travel) → (∀ i, p.2.1 i ∈ band .hard) →
      (∀ i, p.2.2 i ∈ band .filling) → ∀ t : Spins n, ∀ f : Spins l,
      (symmetrization n h l : ℂ) * F.wave (n + (h + l)) (attachOccupations F hb hg)
        (Fin.append p.1 (Fin.append p.2.1 p.2.2)) (Fin.append t (Fin.append (fun _ => sc) f)) =
        g n l p t f := by
  have hm : MeasurePreserving (fun p : Shell n × Shell h × Shell l =>
      Fin.append p.1 (Fin.append p.2.1 p.2.2))
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) volume :=
    (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) n (h+l)).comp
      ((MeasurePreserving.id (volume : Measure (Shell n))).prod
        (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) h l))
  filter_upwards [hm.quasiMeasurePreserving.ae (attachOccupations_ordered F hb hg),
    assemble_append hb (hg.blocks n l)] with p hp hs ht hh hf t f
  rw [hp (admitted_append _ _ _ ht hh hf)]
  exact (hs ht hh hf (t, (fun _ => sc), f)).trans (orderedCoefficient_append (g n l) p t f)

private theorem piece_add {h N : ℕ} (g k : OccupationCoefficients h) (q : Counts h N) :
    piece (g + k) q = piece g q + piece k q := by
  rcases q with ⟨⟨n,l⟩, rfl⟩
  have he : orderedCoefficient ((g + k) n l) =
      orderedCoefficient (g n l) + orderedCoefficient (k n l) := by
    funext p σ
    simp only [orderedCoefficient, Pi.add_apply]
    split <;> simp_all
  change assemble (orderedCoefficient ((g + k) n l)) = _
  rw [he]
  funext p σ
  simp only [piece, assemble, symmetrize, Pi.smul_apply, Pi.add_apply, Finset.sum_add_distrib, add_div, smul_add]

private theorem piece_smul {h N : ℕ} (a : ℂ) (g : OccupationCoefficients h) (q : Counts h N) :
    piece (a • g) q = a • piece g q := by
  rcases q with ⟨⟨n,l⟩, rfl⟩
  have he : orderedCoefficient ((a • g) n l) = a • orderedCoefficient (g n l) := by
    funext p σ
    simp only [orderedCoefficient, Pi.smul_apply]
    split <;> simp_all
  change assemble (orderedCoefficient ((a • g) n l)) = _
  rw [he]
  funext p σ
  simp only [piece, assemble, symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem occupationSector_add {h : ℕ} (g k : OccupationCoefficients h) (N : ℕ) :
    occupationSector (g + k) N = occupationSector g N + occupationSector k N := by
  simp only [occupationSector, piece_add, Finset.sum_add_distrib]

theorem occupationSector_smul {h : ℕ} (a : ℂ) (g : OccupationCoefficients h) (N : ℕ) :
    occupationSector (a • g) N = a • occupationSector g N := by
  simp only [occupationSector, piece_smul, Finset.smul_sum]

private def fockSectors {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) : QG.Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- A linear upstream coefficient map with admissible columns induces a linear
map into the original Fock space. -/
def attachOccupationsLinear {E : Type*} [AddCommGroup E] [Module ℂ E]
    {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j))
    (R : E →ₗ[ℂ] OccupationCoefficients h) (hR : ∀ u, AdmissibleOccupations band (R u)) :
    E →ₗ[ℂ] H.E where
  toFun u := attachOccupations F hb (hR u)
  map_add' u v := by
    apply QG.Scalar.Scattering.wave_extensionality F
    intro N
    refine (attachOccupations_wave F hb (hR (u + v)) N).trans ?_
    rw [map_add, occupationSector_add]
    exact ((attachOccupations_wave F hb (hR u) N).add (attachOccupations_wave F hb (hR v) N)).symm.trans
      ((fockSectors F).wave_add N _ _).symm
  map_smul' a u := by
    apply QG.Scalar.Scattering.wave_extensionality F
    intro N
    refine (attachOccupations_wave F hb (hR (a • u)) N).trans ?_
    rw [map_smul, occupationSector_smul]
    exact ((attachOccupations_wave F hb (hR u) N).const_smul a).symm.trans
      ((fockSectors F).wave_smul N a _).symm

/-- The supplied coefficient norm equality makes the physical attachment a linear isometry. -/
def attachOccupationsIso {K H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ} {band : Block → Set Space3}
    (hb : Pairwise fun i j => Disjoint (band i) (band j))
    (R : K.E →ₗ[ℂ] OccupationCoefficients h) (hR : ∀ u, AdmissibleOccupations band (R u))
    (hNorm : ∀ u, (∑' q : ℕ × ℕ, occupationMass (R u) q) = ‖u‖ ^ 2) : Iso K H where
  toLinearMap := attachOccupationsLinear F hb R hR
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((attachOccupations_norm F hb (hR u)).trans (hNorm u))

theorem attachOccupationsIso_apply {K H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    (R : K.E →ₗ[ℂ] OccupationCoefficients h) (hR : ∀ u, AdmissibleOccupations band (R u))
    (hNorm : ∀ u, (∑' q : ℕ × ℕ, occupationMass (R u) q) = ‖u‖ ^ 2) (u : K.E) :
    attachOccupationsIso F hb R hR hNorm u = attachOccupations F hb (hR u) := rfl

theorem attachOccupationsIso_append {K H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h n l : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    (R : K.E →ₗ[ℂ] OccupationCoefficients h) (hR : ∀ u, AdmissibleOccupations band (R u))
    (hNorm : ∀ u, (∑' q : ℕ × ℕ, occupationMass (R u) q) = ‖u‖ ^ 2) (u : K.E) :
    ∀ᵐ p : Shell n × Shell h × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      (∀ i, p.1 i ∈ band .travel) → (∀ i, p.2.1 i ∈ band .hard) →
      (∀ i, p.2.2 i ∈ band .filling) → ∀ t : Spins n, ∀ f : Spins l,
      (symmetrization n h l : ℂ) * F.wave (n + (h + l)) (attachOccupationsIso F hb R hR hNorm u)
        (Fin.append p.1 (Fin.append p.2.1 p.2.2)) (Fin.append t (Fin.append (fun _ => sc) f)) =
        R u n l p t f :=
  attachOccupations_append F hb (hR u)

end QG.Scalar.Binding.MovingBlockSymmetrization
