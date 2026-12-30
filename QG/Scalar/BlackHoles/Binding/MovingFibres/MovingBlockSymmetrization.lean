import QG.Canonical.BlackHoles.MovingProduct
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Radial.Injections
import QG.Scalar.Scattering.PhaseSpace.Spectator
import Mathlib.GroupTheory.Perm.Finite

/-! The exact normalization of the physical traveling, hard and filling
blocks in one symmetric Fock sector. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.ReserveFibre
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.MovingBlockSymmetrization

inductive Block where
  | travel
  | hard
  | filling
  deriving DecidableEq

variable {n h l : ℕ}

private abbrev Indices (n h l : ℕ) := Fin n ⊕ Fin h ⊕ Fin l
private abbrev Places (n h l : ℕ) := Fin (n + (h + l))

private def index (n h l : ℕ) : Indices n h l ≃ Places n h l :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

private def label : Indices n h l → Block
  | .inl _ => .travel
  | .inr (.inl _) => .hard
  | .inr (.inr _) => .filling

def block (i : Places n h l) : Block := label ((index n h l).symm i)

/-- The frequency assignment for the ordered append used by `Row.physical`. -/
def Admitted (band : Block → Set Space3) (p : Shell (n + (h + l))) : Prop :=
  ∀ i, p i ∈ band (block (n := n) (h := h) (l := l) i)

def PreservesBlocks (π : Equiv.Perm (Places n h l)) : Prop :=
  ∀ i, block (n := n) (h := h) (l := l) (π i) = block (n := n) (h := h) (l := l) i

def HardScalar (σ : Spins (n + (h + l))) : Prop :=
  ∀ i, block (n := n) (h := h) (l := l) i = .hard → σ i = sc

private abbrev BlockPerms (n h l : ℕ) :=
  Equiv.Perm (Fin n) × (Equiv.Perm (Fin h) × Equiv.Perm (Fin l))

private def sumBlockPerm (b : BlockPerms n h l) : Equiv.Perm (Indices n h l) :=
  Equiv.sumCongr b.1 (Equiv.sumCongr b.2.1 b.2.2)

/-- Apply three independent permutations to the ordered slots. -/
def blockPerm (t : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin h)) (f : Equiv.Perm (Fin l)) :
    Equiv.Perm (Places n h l) := (index n h l).permCongr (sumBlockPerm (t, b, f))

private theorem sumBlockPerm_injective : Function.Injective (sumBlockPerm (n := n) (h := h) (l := l)) := by
  intro u v he
  have hi := Equiv.Perm.sumCongrHom_injective (α := Fin n) (β := Fin h ⊕ Fin l)
    (show Equiv.Perm.sumCongrHom _ _ (u.1, Equiv.sumCongr u.2.1 u.2.2) =
      Equiv.Perm.sumCongrHom _ _ (v.1, Equiv.sumCongr v.2.1 v.2.2) from he)
  have hfst : u.1 = v.1 :=
    congrArg (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin h ⊕ Fin l) => p.1) hi
  exact Prod.ext hfst
    (Equiv.Perm.sumCongrHom_injective (show Equiv.sumCongr u.2.1 u.2.2 =
      Equiv.sumCongr v.2.1 v.2.2 from congrArg Prod.snd hi))

theorem blockPerm_preserves (t : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin h))
    (f : Equiv.Perm (Fin l)) : PreservesBlocks (blockPerm t b f) := by
  intro i
  obtain ⟨j, rfl⟩ := (index n h l).surjective i
  cases j with
  | inl j => simp [blockPerm, block, label, sumBlockPerm, Equiv.permCongr_apply]
  | inr j => cases j <;> simp [blockPerm, block, label, sumBlockPerm, Equiv.permCongr_apply]

theorem exists_blockPerm {π : Equiv.Perm (Places n h l)} (hπ : PreservesBlocks π) :
    ∃ t b f, blockPerm t b f = π := by
  let e := index n h l
  let ρ := e.symm.permCongr π
  have hr (i : Indices n h l) : label (ρ i) = label i := by
    simpa [ρ, e, block, Equiv.permCongr_apply] using hπ (e i)
  obtain ⟨⟨t, q⟩, hq⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := ρ) (by
      rintro _ ⟨i, rfl⟩
      have hi := hr (.inl i)
      rcases he : ρ (.inl i) with j | (j | j)
      · exact ⟨j, rfl⟩
      · simp [he, label] at hi
      · simp [he, label] at hi)
  obtain ⟨⟨b, f⟩, hf⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := q) (by
      rintro _ ⟨i, rfl⟩
      have hi := hr (.inr (.inl i))
      rw [← hq] at hi
      change label (.inr (q (.inl i))) = .hard at hi
      rcases he : q (.inl i) with j | j
      · exact ⟨j, rfl⟩
      · simp [he, label] at hi)
  refine ⟨t, b, f, ?_⟩
  apply e.symm.permCongr.injective
  have he : e.symm.permCongr (blockPerm t b f) =
      Equiv.Perm.sumCongrHom (Fin n) (Fin h ⊕ Fin l) (t, q) := by
    rw [← hf]
    change e.symm.permCongr (e.permCongr (sumBlockPerm (t, b, f))) = _
    exact e.permCongr.symm_apply_apply (sumBlockPerm (t, b, f))
  exact he.trans hq

private def stablePerm (n h l : ℕ) : Finset (Equiv.Perm (Places n h l)) :=
  Finset.univ.filter PreservesBlocks

theorem card_stablePerm (n h l : ℕ) :
    (stablePerm n h l).card = n.factorial * h.factorial * l.factorial := by
  let F (b : BlockPerms n h l) : {π : Equiv.Perm (Places n h l) // PreservesBlocks π} :=
    ⟨blockPerm b.1 b.2.1 b.2.2, blockPerm_preserves b.1 b.2.1 b.2.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro u v huv
      exact sumBlockPerm_injective ((index n h l).permCongr.injective (congrArg Subtype.val huv))
    · intro π
      obtain ⟨t, b, f, hf⟩ := exists_blockPerm π.property
      exact ⟨(t, b, f), Subtype.ext hf⟩
  have hc := Fintype.card_congr (Equiv.ofBijective F hF).symm
  simpa [stablePerm, Fintype.card_subtype, BlockPerms, Fintype.card_perm, mul_assoc] using hc

/-- A joint coefficient in ordered coordinates, with each block symmetric
in its own legs. The hard block has only its scalar component. -/
structure OrderedBlocks (band : Block → Set Space3) (u : Sector (n + (h + l))) : Prop where
  ordered : ScalarModel.Ordered u
  support : ∀ᵐ p ∂volume, ∀ σ, u p σ ≠ 0 → Admitted band p ∧ HardScalar (n := n) (h := h) (l := l) σ
  permute : ∀ t b f, ∀ᵐ p ∂volume, ∀ σ,
    u (p ∘ blockPerm t b f) (σ ∘ blockPerm t b f) = u p σ

/-- Form the whole occupation sector from its ordered three-block coefficient. -/
def assemble (u : Sector (n + (h + l))) : Sector (n + (h + l)) :=
  (symmetrization n h l : ℂ) • symmetrize u

theorem assemble_valid {band : Block → Set Space3} {u : Sector (n + (h + l))}
    (hu : OrderedBlocks band u) : SymmetricSector (assemble u) := by
  have hp := QG.Scalar.Scattering.ordered_symmetrize hu.ordered
  let z : ℂ := symmetrization n h l
  refine ⟨fun i => ?_, fun π => ?_, ?_⟩
  · exact (hp.1 i).const_smul z
  · filter_upwards [hp.2.1 π] with p h σ
    simp only [assemble, Pi.smul_apply, h]
  · filter_upwards [hp.2.2] with p h σ i
    exact QG.Boson.screen_smul z (h σ i)

private theorem admitted_perm_iff {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {p : Shell (n + (h + l))} (hp : Admitted band p) (π : Equiv.Perm (Places n h l)) :
    Admitted band (p ∘ π) ↔ PreservesBlocks π := by
  constructor
  · intro hq i
    by_contra hn
    exact (Set.disjoint_left.mp (hb hn)) (hp (π i)) (hq i)
  · intro hπ i
    simpa only [Function.comp_apply, hπ i] using hp (π i)

private theorem permute_of_preserves {band : Block → Set Space3} {u : Sector (n + (h + l))}
    (hu : OrderedBlocks band u) {π : Equiv.Perm (Places n h l)} (hπ : PreservesBlocks π) :
    ∀ᵐ p ∂volume, ∀ σ, u (p ∘ π) (σ ∘ π) = u p σ := by
  obtain ⟨t, b, f, rfl⟩ := exists_blockPerm hπ
  exact hu.permute t b f

private theorem all_permuted_data {band : Block → Set Space3} {u : Sector (n + (h + l))}
    (hu : OrderedBlocks band u) : ∀ᵐ p : Shell (n + (h + l)) ∂volume,
    (∀ π : Equiv.Perm (Places n h l), ∀ σ, u (p ∘ π) σ ≠ 0 → Admitted band (p ∘ π)) ∧
    ∀ π τ : Equiv.Perm (Places n h l), PreservesBlocks τ → ∀ σ,
      u ((p ∘ π) ∘ τ) ((σ ∘ π) ∘ τ) = u (p ∘ π) (σ ∘ π) := by
  have hs : ∀ᵐ p : Shell (n + (h + l)) ∂volume, ∀ σ, u p σ ≠ 0 → Admitted band p :=
    hu.support.mono fun _ hp σ hn => (hp σ hn).1
  have hp : ∀ᵐ p : Shell (n + (h + l)) ∂volume, ∀ τ : Equiv.Perm (Places n h l),
      PreservesBlocks τ → ∀ σ, u (p ∘ τ) (σ ∘ τ) = u p σ := by
    apply ae_all_iff.mpr
    intro τ
    by_cases hτ : PreservesBlocks τ
    · exact (permute_of_preserves hu hτ).mono fun _ hp _ => hp
    · exact Eventually.of_forall fun _ h => (hτ h).elim
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Places n h l) =>
      (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hs,
    ae_all_iff.mpr fun π : Equiv.Perm (Places n h l) =>
      (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hp] with p hs' hp'
  exact ⟨hs', fun π τ hτ σ => hp' π τ hτ (σ ∘ π)⟩

private theorem sum_on_admitted {K : Type*} [AddCommMonoid K]
    {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j))) {u : Sector (n + (h + l))}
    {p : Shell (n + (h + l))} {π : Equiv.Perm (Places n h l)} (hπ : Admitted band (p ∘ π))
    (hs : ∀ ρ : Equiv.Perm (Places n h l), ∀ σ, u (p ∘ ρ) σ ≠ 0 → Admitted band (p ∘ ρ))
    (hp : ∀ τ : Equiv.Perm (Places n h l), PreservesBlocks τ → ∀ σ,
      u ((p ∘ π) ∘ τ) ((σ ∘ π) ∘ τ) = u (p ∘ π) (σ ∘ π))
    (σ : Spins (n + (h + l))) (g : ℂ → K) (hg : g 0 = 0) :
    (∑ ρ : Equiv.Perm (Places n h l), g (u (p ∘ ρ) (σ ∘ ρ))) =
      (n.factorial * h.factorial * l.factorial) • g (u (p ∘ π) (σ ∘ π)) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft π) (fun ρ : Equiv.Perm (Places n h l) =>
    g (u (p ∘ ρ) (σ ∘ ρ)))]
  have he (τ : Equiv.Perm (Places n h l)) :
      g (u ((p ∘ π) ∘ τ) ((σ ∘ π) ∘ τ)) =
        if PreservesBlocks τ then g (u (p ∘ π) (σ ∘ π)) else 0 := by
    by_cases hτ : PreservesBlocks τ
    · rw [hp τ hτ, ite_eq_left hτ]
    · rw [ite_eq_right hτ, ← hg]
      congr 1
      by_contra hn
      exact hτ ((admitted_perm_iff hb hπ τ).mp (hs (π * τ) _ hn))
  change (∑ τ : Equiv.Perm (Places n h l), g (u ((p ∘ π) ∘ τ) ((σ ∘ π) ∘ τ))) = _
  simp_rw [he]
  rw [← Finset.sum_filter]
  change (∑ _ ∈ stablePerm n h l, g (u (p ∘ π) (σ ∘ π))) = _
  rw [Finset.sum_const, card_stablePerm]

private theorem symmetrization_pos (n h l : ℕ) : 0 < symmetrization n h l := by
  unfold symmetrization
  have hp (m : ℕ) : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact Real.sqrt_pos.2 (div_pos (hp _) (mul_pos (mul_pos (hp _) (hp _)) (hp _)))

private theorem symmetrization_sq (n h l : ℕ) :
    symmetrization n h l ^ 2 =
      ((n + (h + l)).factorial : ℝ) / ((n.factorial * h.factorial * l.factorial : ℕ) : ℝ) := by
  have hp (m : ℕ) : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [symmetrization, Real.sq_sqrt (div_nonneg (hp _).le (by positivity))]
  push_cast
  rfl

private theorem assemble_of_sum {u : Sector (n + (h + l))}
    {p : Shell (n + (h + l))} {σ : Spins (n + (h + l))} {v : ℂ}
    (hv : (∑ ρ : Equiv.Perm (Places n h l), u (p ∘ ρ) (σ ∘ ρ)) =
      (n.factorial * h.factorial * l.factorial) • v) :
    assemble u p σ = v / (symmetrization n h l : ℂ) := by
  have h₀ : (symmetrization n h l : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (symmetrization_pos n h l).ne'
  have hN : (↑((n + (h + l)).factorial) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs : (symmetrization n h l : ℂ)^2 * (↑(n.factorial * h.factorial * l.factorial) : ℂ) =
      (↑((n + (h + l)).factorial) : ℂ) := by
    have hr := symmetrization_sq n h l
    rw [eq_div_iff (by positivity : (↑(n.factorial * h.factorial * l.factorial) : ℝ) ≠ 0)] at hr
    exact_mod_cast hr
  simp only [assemble, Pi.smul_apply, smul_eq_mul, symmetrize, hv, nsmul_eq_mul]
  field_simp
  linear_combination v * hs

/-- On the ordered frequency assignment the normalized full wave reads
the supplied joint coefficient divided by the frozen square-root multiplier. -/
theorem assemble_ordered {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    ∀ᵐ p ∂volume, Admitted band p → ∀ σ, assemble u p σ = u p σ / (symmetrization n h l : ℂ) := by
  filter_upwards [all_permuted_data hu] with p hp hA σ
  apply assemble_of_sum
  simpa using sum_on_admitted (π := 1) hb (by simpa using hA) hp.1 (hp.2 1) σ id rfl

private theorem assemble_mass_pointwise {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    ∀ᵐ p ∂volume, ∀ σ, ‖assemble u p σ‖^2 =
      (∑ ρ : Equiv.Perm (Places n h l), ‖u (p ∘ ρ) (σ ∘ ρ)‖^2) / ((n + (h + l)).factorial : ℝ) := by
  filter_upwards [all_permuted_data hu] with p hp σ
  by_cases he : ∃ π : Equiv.Perm (Places n h l), Admitted band (p ∘ π)
  · obtain ⟨π, hπ⟩ := he
    have hm := sum_on_admitted hb hπ hp.1 (hp.2 π) σ (fun z : ℂ => ‖z‖^2) (by simp)
    rw [assemble_of_sum (sum_on_admitted hb hπ hp.1 (hp.2 π) σ id rfl), hm, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (symmetrization_pos n h l), div_pow,
      symmetrization_sq, div_div_eq_mul_div, nsmul_eq_mul, mul_comm]
    rfl
  · have hz (π : Equiv.Perm (Places n h l)) : u (p ∘ π) (σ ∘ π) = 0 :=
      by_contra fun hn => he ⟨π, hp.1 π _ hn⟩
    simp [assemble, symmetrize, hz]

/-- The sum over spin components and integral over physical Lebesgue
momenta are preserved by the normalized symmetrization. -/
theorem assemble_mass {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    (sectorInner (assemble u) (assemble u)).re = (sectorInner u u).re := by
  let N := n + (h + l)
  rw [QG.Scalar.Scattering.sectorInner_diag_re, QG.Scalar.Scattering.sectorInner_diag_re]
  have hterm (π : Equiv.Perm (Fin N)) :
      (∫ p, ∑ σ : Spins N, ‖u (p ∘ π) (σ ∘ π)‖^2) = ∫ p, ∑ σ, ‖u p σ‖^2 := by
    let e : Shell N ≃ᵐ Shell N := MeasurableEquiv.piCongrLeft (fun _ => Space3) π.symm
    let spin : Spins N ≃ Spins N := Equiv.piCongrLeft (fun _ => Component) π.symm
    have he (p : Shell N) : e p = p ∘ π := by
      funext i
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hs (σ : Spins N) : spin σ = σ ∘ π := by
      funext i
      simp [spin, Equiv.piCongrLeft_apply_eq_cast]
    have hm : MeasurePreserving e volume volume := by
      rw [funext he]
      exact QG.Boson.shell_perm_preserving π
    exact (integral_congr_ae (Eventually.of_forall fun p => by
      simp_rw [← he, ← hs]
      exact Equiv.sum_comp spin (fun σ : Spins N => ‖u (e p) σ‖^2))).trans
      (hm.integral_comp' _)
  have hi (π : Equiv.Perm (Fin N)) : Integrable (fun p => ∑ σ : Spins N,
      ‖u (p ∘ π) (σ ∘ π)‖^2) volume :=
    integrable_finsetSum _ fun σ _ =>
      ((hu.ordered.1 (σ ∘ π)).comp_measurePreserving (QG.Boson.shell_perm_preserving π)).integrable_norm_pow
        (by decide)
  calc
    _ = ∫ p, (∑ π : Equiv.Perm (Fin N), ∑ σ, ‖u (p ∘ π) (σ ∘ π)‖^2) / (N.factorial : ℝ) := by
      apply integral_congr_ae
      filter_upwards [assemble_mass_pointwise hb hu] with p hp
      simp_rw [hp, ← Finset.sum_div]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun π _ => hi π)]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private def appendBlocks {V : Type*} (n h l : ℕ) :
    ((Fin n → V) × (Fin h → V) × (Fin l → V)) ≃ (Fin (n + (h + l)) → V) :=
  (Equiv.prodCongr (Equiv.refl (Fin n → V)) (Fin.appendEquiv h l)).trans (Fin.appendEquiv n (h + l))

private theorem appendBlocks_apply {V : Type*} (p : (Fin n → V) × (Fin h → V) × (Fin l → V)) :
    appendBlocks n h l p = Fin.append p.1 (Fin.append p.2.1 p.2.2) := rfl

private theorem appendBlocks_at {V : Type*} (p : (Fin n → V) × (Fin h → V) × (Fin l → V))
    (i : Indices n h l) :
    appendBlocks n h l p (index n h l i) = Sum.elim p.1 (Sum.elim p.2.1 p.2.2) i := by
  cases i with
  | inl i => simp [index, appendBlocks_apply]
  | inr i => cases i <;> simp [index, appendBlocks_apply]

theorem admitted_append {band : Block → Set Space3} (p : Shell n) (q : Shell h) (r : Shell l)
    (hp : ∀ i, p i ∈ band .travel) (hq : ∀ i, q i ∈ band .hard)
    (hr : ∀ i, r i ∈ band .filling) : Admitted band (Fin.append p (Fin.append q r)) := by
  intro j
  obtain ⟨i, rfl⟩ := (index n h l).surjective j
  change appendBlocks n h l (p, q, r) (index n h l i) ∈ band (block (index n h l i))
  rw [appendBlocks_at]
  simp only [block, Equiv.symm_apply_apply]
  rcases i with i | (i | i)
  · exact hp i
  · exact hq i
  · exact hr i

private theorem appendBlocks_preserving (n h l : ℕ) :
    MeasurePreserving (appendBlocks n h l : Shell n × Shell h × Shell l → Shell (n + (h + l)))
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) volume :=
  (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) n (h+l)).comp
    ((MeasurePreserving.id (volume : Measure (Shell n))).prod
      (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) h l))

/-- Ordered reading in the product of the three physical momentum laws.
The same formula applies to the all-scalar hard spin used by `Row.physical`. -/
theorem assemble_append {band : Block → Set Space3} (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    ∀ᵐ p : Shell n × Shell h × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      (∀ i, p.1 i ∈ band .travel) → (∀ i, p.2.1 i ∈ band .hard) →
      (∀ i, p.2.2 i ∈ band .filling) → ∀ σ : Spins n × Spins h × Spins l,
      (symmetrization n h l : ℂ) * assemble u (Fin.append p.1 (Fin.append p.2.1 p.2.2))
          (Fin.append σ.1 (Fin.append σ.2.1 σ.2.2)) =
        u (Fin.append p.1 (Fin.append p.2.1 p.2.2)) (Fin.append σ.1 (Fin.append σ.2.1 σ.2.2)) := by
  filter_upwards [(appendBlocks_preserving n h l).quasiMeasurePreserving.ae (assemble_ordered hb hu)]
    with p hp ht hh hf σ
  simp only [appendBlocks_apply] at hp
  rw [hp (admitted_append _ _ _ ht hh hf)]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (symmetrization_pos n h l).ne')

theorem assemble_support {band : Block → Set Space3} {u : Sector (n + (h + l))}
    (hu : OrderedBlocks band u) : ∀ᵐ p ∂volume, ∀ σ, assemble u p σ ≠ 0 →
    ∃ π : Equiv.Perm (Places n h l), Admitted band (p ∘ π) ∧ HardScalar (σ ∘ π) := by
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Places n h l) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hu.support] with p hp σ hne
  by_contra hn
  have hz (π : Equiv.Perm (Places n h l)) : u (p ∘ π) (σ ∘ π) = 0 :=
    by_contra fun hn' => hn ⟨π, hp π _ hn'⟩
  exact hne (by simp [assemble, symmetrize, hz])

private def appendMeasurableEquiv (n h l : ℕ) :
    Shell n × Shell h × Shell l ≃ᵐ Shell (n + (h + l)) where
  toEquiv := appendBlocks n h l
  measurable_toFun := (appendBlocks_preserving n h l).measurable
  measurable_invFun := by
    change Measurable (fun p : Shell (n + (h + l)) =>
      ((fun i : Fin n => p (Fin.castAdd (h + l) i)),
        (fun i : Fin h => p (Fin.natAdd n (Fin.castAdd l i))),
        (fun i : Fin l => p (Fin.natAdd n (Fin.natAdd h i)))))
    exact (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ => measurable_pi_apply _))

private theorem hardScalar_append {t : Spins n} {s : Spins h} {f : Spins l}
    (hm : HardScalar (Fin.append t (Fin.append s f))) : s = fun _ => sc := by
  funext i
  have hi := hm (index n h l (.inr (.inl i))) (by simp [block, label])
  exact (appendBlocks_at (t, s, f) (.inr (.inl i))).symm.trans hi

/-- The exact sector norm is the ordered product-Lebesgue norm with the
travelling and filling spin sums. The hard block contributes its sole
allowed spin string. -/
theorem assemble_product_mass {band : Block → Set Space3}
    (hb : Pairwise (fun i j => Disjoint (band i) (band j)))
    {u : Sector (n + (h + l))} (hu : OrderedBlocks band u) :
    (sectorInner (assemble u) (assemble u)).re =
      ∫ p : Shell n × Shell h × Shell l,
        ∑ t : Spins n, ∑ f : Spins l,
          ‖u (Fin.append p.1 (Fin.append p.2.1 p.2.2)) (Fin.append t (Fin.append (fun _ => sc) f))‖^2
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) := by
  let e := appendMeasurableEquiv n h l
  have he : MeasurePreserving e
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) volume :=
    appendBlocks_preserving n h l
  rw [assemble_mass hb hu, QG.Scalar.Scattering.sectorInner_diag_re, ← he.integral_comp']
  apply integral_congr_ae
  filter_upwards [he.quasiMeasurePreserving.ae hu.support] with p hp
  rw [← Equiv.sum_comp (appendBlocks n h l) (fun σ => ‖u (e p) σ‖^2)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (fun _ : Fin h => sc)]
  · rfl
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro f _
    have hz : u (e p) (appendBlocks n h l (t, s, f)) = 0 := by
      by_contra hn
      exact hs (hardScalar_append (hp _ hn).2)
    simp [hz]
  · simp

/-- A joint travelling, hard and filling coefficient read in whole-shell
ordered coordinates, with the hard spins fixed to the scalar string. -/
def orderedCoefficient (g : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ) :
    Sector (n + (h + l)) := fun p σ =>
  let spins := (appendBlocks n h l).symm σ
  if spins.2.1 = fun _ => sc then g ((appendBlocks n h l).symm p) spins.1 spins.2.2 else 0

theorem orderedCoefficient_append (g : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ)
    (p : Shell n × Shell h × Shell l) (t : Spins n) (f : Spins l) :
    orderedCoefficient g (Fin.append p.1 (Fin.append p.2.1 p.2.2))
      (Fin.append t (Fin.append (fun _ => sc) f)) = g p t f := by
  change orderedCoefficient g (appendBlocks n h l p)
    (appendBlocks n h l (t, (fun _ : Fin h => sc), f)) = g p t f
  simp [orderedCoefficient]

end QG.Scalar.Binding.MovingBlockSymmetrization
