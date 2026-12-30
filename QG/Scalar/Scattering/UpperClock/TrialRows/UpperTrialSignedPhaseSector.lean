import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

/-! The signed partition phase and its actual equivariant Fock realization. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- A label records unordered nonempty groups with their signs. The ambient
finite set of labels also permits zero extension of a family of valid partitions. -/
abbrev SignedPhasePartition (n : ℕ) := Finset (Finset (Fin n) × Bool)

/-- The blocks partition the legs and at most one block has negative sign. -/
def IsSignedPhasePartition {n : ℕ} (p : SignedPhasePartition n) : Prop :=
  (∀ a ∈ p, a.1.Nonempty) ∧
    (∀ i, ∃! a, a ∈ p ∧ i ∈ a.1) ∧
    (p.filter fun a => a.2).card ≤ 1

/-- Pull the blocks back along the permutation of the arguments. -/
def signedPhaseRelabel {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SignedPhasePartition n ≃ SignedPhasePartition n :=
  ((σ.symm.finsetCongr).prodCongr (Equiv.refl Bool)).finsetCongr

/-- The sum of signed spatial group norms in physical momentum units. -/
def signedPhaseEnergy (c : Constants) {n : ℕ} (p : SignedPhasePartition n) (k : Shell n) : ℝ :=
  ∑ a ∈ p, (if a.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ a.1, c.hbar • k i‖

theorem signedPhaseEnergy_relabel (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : SignedPhasePartition n) (k : Shell n) :
    signedPhaseEnergy c (signedPhaseRelabel σ p) (k ∘ σ) = signedPhaseEnergy c p k := by
  unfold signedPhaseEnergy signedPhaseRelabel
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change (if a.2 then (-1 : ℝ) else 1) *
      ‖∑ i ∈ σ.symm.finsetCongr a.1, c.hbar • (k ∘ σ) i‖ = _
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

theorem signedPhaseEnergy_continuous (c : Constants) {n : ℕ} (p : SignedPhasePartition n) :
    Continuous (signedPhaseEnergy c p) := by
  unfold signedPhaseEnergy
  fun_prop

/-- The manuscript phase before the final free conjugation. -/
def signedPhaseFactor (c : Constants) {n : ℕ} (p : SignedPhasePartition n) (t : ℝ)
    (k : Shell n) : ℂ :=
  cis (-(t / c.hbar) * signedPhaseEnergy c p k)

theorem signedPhaseFactor_measurable (c : Constants) {n : ℕ}
    (p : SignedPhasePartition n) (t : ℝ) :
    Measurable (signedPhaseFactor c p t) := by
  unfold signedPhaseFactor cis
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((signedPhaseEnergy_continuous c p).measurable.const_mul _)))

theorem signedPhaseFactor_norm (c : Constants) {n : ℕ} (p : SignedPhasePartition n)
    (t : ℝ) (k : Shell n) : ‖signedPhaseFactor c p t k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem signedPhaseFactor_relabel (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : SignedPhasePartition n) (t : ℝ) (k : Shell n) :
    signedPhaseFactor c (signedPhaseRelabel σ p) t (k ∘ σ) = signedPhaseFactor c p t k := by
  unfold signedPhaseFactor
  rw [signedPhaseEnergy_relabel]

private def spectatorPhaseGroupEmbedding (s j : ℕ) :
    (Finset (Fin s) × Bool) ↪ (Finset (Fin (s+j)) × Bool) :=
  (Finset.mapEmbedding (Fin.castAddEmb j)).toEmbedding.prodMap (Function.Embedding.refl Bool)

private def attachedPhaseGroup {s : ℕ} (g : Finset (Fin s)) (negative : Bool) (j : ℕ) :
    Finset (Fin (s+j)) × Bool :=
  (g.map (Fin.castAddEmb j) ∪ Finset.univ.map (Fin.natAddEmb s), negative)

private theorem disjoint_spectator_changed {s j : ℕ} (g : Finset (Fin s)) :
    Disjoint (g.map (Fin.castAddEmb j)) (Finset.univ.map (Fin.natAddEmb s)) := by
  rw [Finset.disjoint_left]
  intro i hi hk
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hk
  have h := congrArg Fin.val (ha.trans hb.symm)
  change a.val = s + b.val at h
  omega

/-- Append all changed legs to the distinguished signed group, retaining the
other spectator groups and signs. The same data encode both sides of a row. -/
def signedPhaseAttachChanged {s : ℕ} (p : SignedPhasePartition s) (g : Finset (Fin s))
    (negative : Bool) (j : ℕ) : SignedPhasePartition (s+j) :=
  insert (attachedPhaseGroup g negative j) (p.map (spectatorPhaseGroupEmbedding s j))

/-- The part of the signed partition energy that is constant across a row.
The total is in physical momentum units, as in the measured row's chart. -/
def signedPhaseChangedEnergy (c : Constants) {s : ℕ} (p : SignedPhasePartition s)
    (g : Finset (Fin s)) (negative : Bool) (z : Shell s × Space3) : ℝ :=
  signedPhaseEnergy c p z.1 + (if negative then (-1 : ℝ) else 1) *
    ‖(∑ i ∈ g, c.hbar • z.1 i) + z.2‖

theorem signedPhaseChangedEnergy_measurable (c : Constants) {s : ℕ} (p : SignedPhasePartition s)
    (g : Finset (Fin s)) (negative : Bool) : Measurable (signedPhaseChangedEnergy c p g negative) := by
  apply ((signedPhaseEnergy_continuous c p).measurable.comp measurable_fst).add
  apply Measurable.const_mul _
  apply Measurable.norm
  exact (Finset.measurable_sum _ fun i _ => (measurable_const_smul c.hbar).comp
    ((measurable_pi_apply i).comp measurable_fst)).add measurable_snd

/-- A group containing every changed leg depends on those legs only through
their shared physical total. This identity applies at either occupation. -/
theorem signedPhaseEnergy_attachChanged (c : Constants) {s j : ℕ} (hj : 0 < j)
    (p : SignedPhasePartition s) (g : Finset (Fin s)) (negative : Bool)
    (v : Shell s) (k : Shell j) :
    signedPhaseEnergy c (signedPhaseAttachChanged p g negative j) (Fin.append v k) =
      signedPhaseChangedEnergy c p g negative (v, (freeTotal c.hbar k).2) := by
  have hn : attachedPhaseGroup g negative j ∉ p.map (spectatorPhaseGroupEmbedding s j) := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    let i : Fin j := ⟨0, hj⟩
    have hi : Fin.natAddEmb s i ∈ Finset.univ.map (Fin.natAddEmb s) :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hmem := Finset.mem_union_right (g.map (Fin.castAddEmb j)) hi
    change Fin.natAddEmb s i ∈ (attachedPhaseGroup g negative j).1 at hmem
    rw [← ha] at hmem
    exact (Finset.disjoint_left.mp (disjoint_spectator_changed a.1)) hmem hi
  unfold signedPhaseAttachChanged signedPhaseEnergy
  rw [Finset.sum_insert hn, Finset.sum_map, signedPhaseChangedEnergy]
  have hs : (∑ x ∈ p, (if (spectatorPhaseGroupEmbedding s j x).2 then (-1 : ℝ) else 1) *
      ‖∑ i ∈ (spectatorPhaseGroupEmbedding s j x).1, c.hbar • Fin.append v k i‖) =
      signedPhaseEnergy c p v := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if x.2 then (-1 : ℝ) else 1) *
      ‖∑ i ∈ x.1.map (Fin.castAddEmb j), c.hbar • Fin.append v k i‖ = _
    rw [Finset.sum_map]
    simp only [Fin.castAddEmb_apply, Fin.append_left]
  rw [hs, add_comm]
  congr 1
  unfold attachedPhaseGroup
  dsimp only
  rw [Finset.sum_union (disjoint_spectator_changed g), Finset.sum_map, Finset.sum_map,
    Boson.freeTotal_space]
  simp only [Fin.castAddEmb_apply, Fin.append_left,
    show ∀ i : Fin j, Fin.natAddEmb s i = Fin.natAdd s i from fun _ => rfl, Fin.append_right]

/-- The time phase of the appended group is the same on input and output
with common spectator momenta and common physical total. -/
theorem signedPhaseFactor_attachChanged (c : Constants) {s j : ℕ} (hj : 0 < j)
    (p : SignedPhasePartition s) (g : Finset (Fin s)) (negative : Bool)
    (t : ℝ) (v : Shell s) (k : Shell j) :
    signedPhaseFactor c (signedPhaseAttachChanged p g negative j) t (Fin.append v k) =
      cis (-(t / c.hbar) * signedPhaseChangedEnergy c p g negative (v, (freeTotal c.hbar k).2)) := by
  rw [signedPhaseFactor, signedPhaseEnergy_attachChanged c hj]

/-- Finite synthesis in the original Cartesian momenta and spin labels. -/
def signedPhaseSector (c : Constants) {n : ℕ} (t : ℝ)
    (f : SignedPhasePartition n → Sector n) : Sector n :=
  fun k i => ∑ p, signedPhaseFactor c p t k * f p k i

private theorem screen_sum {α : Type*} (s : Finset α) (k : Space3) (f : α → Fibre)
    (hf : ∀ a ∈ s, Screen k (f a)) : Screen k (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Boson.screen_zero k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact Boson.screen_add (hf a (Finset.mem_insert_self _ _))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- A finite equivariant family of screened coefficients remains screened and
Bose-symmetric after multiplication by the signed partition phases. -/
theorem signedPhaseSector_valid (c : Constants) {n : ℕ} (t : ℝ)
    (f : SignedPhasePartition n → Sector n)
    (hLp : ∀ p i, MemLp (fun k => f p k i) 2 volume)
    (hEquiv : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ∀ p i,
      f (signedPhaseRelabel σ p) (k ∘ σ) (i ∘ σ) = f p k i)
    (hScreen : ∀ᵐ k ∂volume, ∀ p i j, Screen (k j) fun a => f p k (Function.update i j a)) :
    SymmetricSector (signedPhaseSector c t f) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · apply memLp_finsetSum
    intro p _
    exact (hLp p i).congr_norm ((signedPhaseFactor_measurable c p t).aestronglyMeasurable.mul
      (hLp p i).aestronglyMeasurable) (Eventually.of_forall fun k => by
        rw [norm_mul, signedPhaseFactor_norm, one_mul])
  · filter_upwards [hEquiv σ] with k hk i
    unfold signedPhaseSector
    rw [← (signedPhaseRelabel σ).sum_comp]
    exact Finset.sum_congr rfl fun p _ => by
      rw [signedPhaseFactor_relabel, hk]
  · filter_upwards [hScreen] with k hk i j
    let g (p : SignedPhasePartition n) : Fibre :=
      signedPhaseFactor c p t k • fun a => f p k (Function.update i j a)
    have hg (p : SignedPhasePartition n) : Screen (k j) (g p) :=
      Boson.screen_smul _ (hk p i j)
    have h := screen_sum Finset.univ (k j) g (fun p _ => hg p)
    convert h using 1
    funext a
    simp only [signedPhaseSector, Finset.sum_apply, g, Pi.smul_apply, smul_eq_mul]

section Realized

variable (c : Constants) {n : ℕ} {L H : Hilbert} (S : Boson.Sectors H)
variable (A : L.E →ₗ[ℂ] (SignedPhasePartition n → Sector n))
variable (hLp : ∀ v p i, MemLp (fun k => A v p k i) 2 volume)
variable (hEquiv : ∀ v (σ : Equiv.Perm (Fin n)), ∀ᵐ k ∂volume, ∀ p i,
  A v (signedPhaseRelabel σ p) (k ∘ σ) (i ∘ σ) = A v p k i)
variable (hScreen : ∀ v, ∀ᵐ k ∂volume, ∀ p i j,
  Screen (k j) fun a => A v p k (Function.update i j a))

private def signedPhaseVector (t : ℝ) (v : L.E) : H.E :=
  (QG.Scalar.Fields.single_sector S
    (signedPhaseSector_valid c t (A v) (hLp v) (hEquiv v) (hScreen v))).choose

private theorem signedPhaseVector_wave (t : ℝ) (v : L.E) :
    S.wave n (signedPhaseVector c S A hLp hEquiv hScreen t v) =ᵐ[volume]
      signedPhaseSector c t (A v) :=
  (QG.Scalar.Fields.single_sector S
    (signedPhaseSector_valid c t (A v) (hLp v) (hEquiv v) (hScreen v))).choose_spec.1

private theorem signedPhaseVector_other_wave (t : ℝ) (v : L.E) (m : ℕ) (hm : m ≠ n) :
    S.wave m (signedPhaseVector c S A hLp hEquiv hScreen t v) =ᵐ[volume] 0 :=
  (QG.Scalar.Fields.single_sector S
    (signedPhaseSector_valid c t (A v) (hLp v) (hEquiv v) (hScreen v))).choose_spec.2 m hm

private theorem sectorVectors_ext {v w : H.E}
    (he : ∀ m, S.wave m v =ᵐ[volume] S.wave m w) : v = w := by
  apply ext_inner_left ℂ
  intro u
  rw [← (S.inner u v).tsum_eq, ← (S.inner u w).tsum_eq]
  exact tsum_congr fun m => Boson.sectorInner_congr (EventuallyEq.rfl) (he m)

/-- The actual physical vector with the prescribed signed phase in sector
`n`. Every other occupation vanishes, and the phase map is linear in the
coefficient vector. -/
def signedPhaseFockMap (t : ℝ) : L.E →ₗ[ℂ] H.E where
  toFun := signedPhaseVector c S A hLp hEquiv hScreen t
  map_add' v w := by
    let V := signedPhaseVector c S A hLp hEquiv hScreen t
    apply sectorVectors_ext S
    intro m
    by_cases hm : m = n
    · subst m
      refine (signedPhaseVector_wave c S A hLp hEquiv hScreen t (v + w)).trans ?_
      have hAdd : signedPhaseSector c t (A (v + w)) =ᵐ[volume]
          signedPhaseSector c t (A v) + signedPhaseSector c t (A w) := by
        filter_upwards with k
        funext i
        simp only [signedPhaseSector, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact hAdd.trans (((signedPhaseVector_wave c S A hLp hEquiv hScreen t v).add
        (signedPhaseVector_wave c S A hLp hEquiv hScreen t w)).symm.trans
        (S.wave_add n (V v) (V w)).symm)
    · refine (signedPhaseVector_other_wave c S A hLp hEquiv hScreen t (v + w) m hm).trans ?_
      exact ((S.wave_add m (V v) (V w)).trans (by
        simpa only [add_zero] using
          (signedPhaseVector_other_wave c S A hLp hEquiv hScreen t v m hm).add
            (signedPhaseVector_other_wave c S A hLp hEquiv hScreen t w m hm))).symm
  map_smul' a v := by
    let V := signedPhaseVector c S A hLp hEquiv hScreen t
    apply sectorVectors_ext S
    intro m
    by_cases hm : m = n
    · subst m
      refine (signedPhaseVector_wave c S A hLp hEquiv hScreen t (a • v)).trans ?_
      have hSmul : signedPhaseSector c t (A (a • v)) =ᵐ[volume]
          a • signedPhaseSector c t (A v) := by
        filter_upwards with k
        funext i
        simp only [signedPhaseSector, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_left_comm _ a]
      exact hSmul.trans (((signedPhaseVector_wave c S A hLp hEquiv hScreen t v).const_smul a).symm.trans
        (S.wave_smul n a (V v)).symm)
    · refine (signedPhaseVector_other_wave c S A hLp hEquiv hScreen t (a • v) m hm).trans ?_
      exact ((S.wave_smul m a (V v)).trans (by
        simpa only [smul_zero] using
          (signedPhaseVector_other_wave c S A hLp hEquiv hScreen t v m hm).const_smul a)).symm

theorem signedPhaseFockMap_wave (t : ℝ) (v : L.E) :
    S.wave n (signedPhaseFockMap c S A hLp hEquiv hScreen t v) =ᵐ[volume]
      signedPhaseSector c t (A v) :=
  signedPhaseVector_wave c S A hLp hEquiv hScreen t v

theorem signedPhaseFockMap_other_wave (t : ℝ) (v : L.E) (m : ℕ) (hm : m ≠ n) :
    S.wave m (signedPhaseFockMap c S A hLp hEquiv hScreen t v) =ᵐ[volume] 0 :=
  signedPhaseVector_other_wave c S A hLp hEquiv hScreen t v m hm

/-- No combinatorial factor is introduced by realizing the phase in Fock.
The pairing is the integral in the manuscript's actual Cartesian measure. -/
theorem signedPhaseFockMap_inner (t : ℝ) (v w : L.E) :
    ⟪signedPhaseFockMap c S A hLp hEquiv hScreen t v,
      signedPhaseFockMap c S A hLp hEquiv hScreen t w⟫_ℂ =
      sectorInner (signedPhaseSector c t (A v)) (signedPhaseSector c t (A w)) := by
  rw [QG.Scalar.Fields.sector_only_pairing S
    (signedPhaseFockMap_other_wave c S A hLp hEquiv hScreen t w)]
  exact Boson.sectorInner_congr (signedPhaseFockMap_wave c S A hLp hEquiv hScreen t v)
    (signedPhaseFockMap_wave c S A hLp hEquiv hScreen t w)

end Realized

end QG.Scalar.Scattering
