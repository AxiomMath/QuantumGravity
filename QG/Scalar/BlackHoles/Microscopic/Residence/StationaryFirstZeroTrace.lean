import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroEffect
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathContact
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

/-! The physical stationary contact on an ordinary level expands into
the finite participating words. The shifted Fock records separate strict
prefixes, identifying the installed first-zero trace with their Born law
and yielding its mean under the independent lower Haar mixers. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology Matrix ComplexOrder

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private nonzeroAddress_supported from QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
open private bodyColumn_total bodyColumn slotProjection_columns slotProjection_fixed
  visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private vacuumCharge slotWord_index_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics) {d : Mesh s}
  (hs : 0 < spacing s)

private abbrev S := visitPhysicalSlot x H d hs
private abbrev Body := visitHilbert d x.H
private abbrev Past := visitSlotSpace x H d (1 ≤ ·)
private abbrev Dim (m : ℕ) := Fin (dimension d m)

variable (A : Allocation d)

abbrev Word (m : ℕ) := CavityWords (A.I m) m

instance (m : ℕ) : Fintype (Word A m) :=
  let _ := cavityWords_finite (l := m) (fun i hi => ((A.bands m i).mp hi).1)
  Fintype.ofFinite _

def target {m : ℕ} (a : Word A m) : ℕ := m - index a.val

def slotWord {m : ℕ} (a : Word A m) : VisitSlotWord :=
  ⟨a.val, fun i hi => ((A.bands m i).mp (a.property.1 hi)).1⟩

theorem slotWord_injective (m : ℕ) : Function.Injective (slotWord A (m := m)) :=
  fun _ _ h => Subtype.ext (congrArg (fun w : VisitSlotWord => w.val) h)

theorem target_lt {m : ℕ} (a : Word A m) (ha : a.val ≠ 0) : target A a < m := by
  have hp := slotWord_index_pos (ν := slotWord A a) (fun he => ha (congrArg Subtype.val he))
  have hm := a.property.2
  change 0 < index a.val at hp
  unfold target
  omega

variable {F : Barrier} (g : Gates F d)

/-- The complete physical matrix for one outgoing word, keeping all
destination labels and phases. -/
def wordColumn (m : ℕ) (a : Word A m) : Matrix (Dim (d := d) (target A a)) (Dim (d := d) m) ℂ :=
  fun i j => g.C (target A a, i.val, a.val) (m, j.val, 0)

private def load (m : ℕ) (z : Dim (d := d) m → ℂ) (v : x.H.E) : (Body (d := d) x).E :=
  ∑ i, z i • visitBody d x.H m i v

/-- The initial free shift of a literal outgoing occupation column. -/
def passedWord (ν : VisitSlotWord) (u : (S (d := d) x H hs).rem.E) : x.H.E :=
  visitFree d x ((S (d := d) x H hs).V ν u)

theorem passedWord_inner (ν : VisitSlotWord) (u v : (S (d := d) x H hs).rem.E) :
    ⟪passedWord (d := d) x H hs ν u, passedWord (d := d) x H hs ν v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [passedWord, passedWord, (visitFree d x).inner_map_map, ((S (d := d) x H hs).V ν).inner_map_map]

theorem passedWord_orthogonal {ν α : VisitSlotWord} (hne : ν ≠ α)
    (u v : (S (d := d) x H hs).rem.E) :
    ⟪passedWord (d := d) x H hs ν u, passedWord (d := d) x H hs α v⟫_ℂ = 0 := by
  rw [passedWord, passedWord, (visitFree d x).inner_map_map]
  exact (S (d := d) x H hs).orthogonal _ _ hne u v

/-- On a vacuum-input column with positive past, inserting any
outgoing word and shifting restores positive past. -/
theorem passedWord_past (ν : VisitSlotWord) (u : (S (d := d) x H hs).rem.E)
    (hu : (S (d := d) x H hs).V visitVacuumWord u ∈ Past (d := d) x H) :
    passedWord (d := d) x H hs ν u ∈ Past (d := d) x H := by
  let P := visitSlotSpace x H d (0 ≤ ·)
  have hu₀ : (S (d := d) x H hs).V visitVacuumWord u ∈ P :=
    visitSlotSpace_mono x H d (fun _ hn => by omega) hu
  obtain ⟨v, hv⟩ := slotProjection_columns x H d hs (0 ≤ ·) le_rfl u
  have he : u = v := ((S (d := d) x H hs).V visitVacuumWord).injective
    (((slotProjection_fixed x H d _ _).mpr hu₀).symm.trans (hv visitVacuumWord))
  have hout : (S (d := d) x H hs).V ν u ∈ P := by
    apply (slotProjection_fixed x H d _ _).mp
    exact (hv ν).trans (congrArg ((S (d := d) x H hs).V ν) he.symm)
  exact visitSlotSpace_mono x H d (fun n hn => by change 0 ≤ n - 1 at hn; omega)
    (visitSlotSpace_shift x H d hs _ hout)

theorem gate_outside_words (m : ℕ) (hm : main d m ∨ lowRange d m)
    (hI : g.slots = A) (j : Dim (d := d) m) (b : Address)
    (hzero : b.2.2 ≠ 0) (hout : ¬ part b.2.2 (A.I m)) :
    g.C b (m, j.val, 0) = 0 := by
  rw [g.positive m hm j b hzero, hI]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show amplitude A F m i.val b = 0 by by_contra hn; exact hout (nonzeroAddress_supported A F hn),
      zero_mul]

private theorem bodyWord_inner_same (l : ℕ) (j : Dim (d := d) l)
    (ν : VisitSlotWord) (u v : (S (d := d) x H hs).rem.E) :
    ⟪visitBody d x.H l j ((S (d := d) x H hs).V ν u), visitBody d x.H l j ((S (d := d) x H hs).V ν v)⟫_ℂ =
      ⟪u,v⟫_ℂ := by
  rw [(visitBody d x.H l j).inner_map_map, ((S (d := d) x H hs).V ν).inner_map_map]

private theorem bodyWord_inner_ne_word (l m : ℕ) (i : Dim (d := d) l) (j : Dim (d := d) m)
    {ν α : VisitSlotWord} (hne : ν ≠ α) (u v : (S (d := d) x H hs).rem.E) :
    ⟪visitBody d x.H l i ((S (d := d) x H hs).V ν u), visitBody d x.H m j ((S (d := d) x H hs).V α v)⟫_ℂ = 0 := by
  by_cases h : (l, i.val) = (m,j.val)
  · have hl := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    change l = m at hl
    subst m
    have hij : i = j := Fin.ext hi
    subst j
    rw [(visitBody d x.H l i).inner_map_map]
    exact (S (d := d) x H hs).orthogonal _ _ hne u v
  · exact visitBody_separate d x.H l m i j h _ _

private theorem contact_basis (m : ℕ) (hm : main d m ∨ lowRange d m)
    (hI : g.slots = A) (j : Dim (d := d) m) (u : (S (d := d) x H hs).rem.E) :
    visitContact g (S (d := d) x H hs) (visitBody d x.H m j ((S (d := d) x H hs).V visitVacuumWord u)) =
      ∑ a : Word A m, ∑ i : Dim (d := d) (target A a),
        wordColumn A g m a i j • visitBody d x.H (target A a) i ((S (d := d) x H hs).V (slotWord A a) u) := by
  apply eqByTotal (bodyColumn_total x H d hs)
  rintro ⟨⟨⟨l, k⟩, ν⟩, v⟩
  change ⟪visitBody d x.H l k ((S (d := d) x H hs).V ν v),
    visitContact g (S (d := d) x H hs) (visitBody d x.H m j ((S (d := d) x H hs).V visitVacuumWord u))⟫_ℂ = _
  rw [visitContact_matrix]
  simp only [inner_sum, inner_smul_right]
  by_cases hp : part ν.val (A.I m) ∧ l + index ν.val = m
  · let a : Word A m := ⟨ν.val, hp.1, by omega⟩
    have ht : l = target A a := by
      change l = m - index ν.val
      omega
    have hν : slotWord A a = ν := Subtype.ext rfl
    clear_value a
    clear hp
    subst l
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single k]
      · have ha : a.val = ν.val := congrArg (fun w : VisitSlotWord => w.val) hν
        simp only [wordColumn, hν, ha]
        rw [bodyWord_inner_same]
      · intro i _ hi
        rw [visitBody_separate d x.H (target A a) (target A a) k i
          (fun he => hi (Fin.ext (congrArg Prod.snd he).symm)), mul_zero]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro i _
      have hne : ν ≠ slotWord A b := fun he => hb (slotWord_injective A m (he.symm.trans hν.symm))
      rw [bodyWord_inner_ne_word x H hs _ _ _ _ hne, mul_zero]
    · simp
  · have hz : g.C (l,k.val,ν.val) (m,j.val,0) = 0 := by
      by_cases hq : l + index ν.val = m
      · have hpart : ¬ part ν.val (A.I m) := fun he => hp ⟨he,hq⟩
        have hzero : ν.val ≠ 0 := fun he => hpart (by simp [he, IdleLaw.part])
        exact gate_outside_words A g m hm hI j _ hzero hpart
      · by_contra hn
        exact hq (g.charge m _ (vacuumCharge d m j) _ hn).1
    rw [hz, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro i _
    by_cases hν : ν = slotWord A a
    · have hva : ν.val = a.val := congrArg (fun w : VisitSlotWord => w.val) hν
      have hl : l ≠ target A a := fun he => hp ⟨hva ▸ a.property.1, by
        rw [hva, he]; exact Nat.sub_add_cancel a.property.2⟩
      rw [visitBody_separate d x.H l (target A a) k i (fun h => hl (congrArg Prod.fst h)), mul_zero]
    · rw [bodyWord_inner_ne_word x H hs _ _ _ _ hν, mul_zero]

/-- The full installed visit is the finite coherent sum of the
literal word matrices with the common Fock shift on their records. -/
theorem visit_expansion (m : ℕ) (hm : main d m ∨ lowRange d m)
    (hI : g.slots = A) (z : Dim (d := d) m → ℂ) (u : (S (d := d) x H hs).rem.E) :
    visitStep x H d hs g (load x m z ((S (d := d) x H hs).V visitVacuumWord u)) =
      ∑ a : Word A m, load x (target A a) (wordColumn A g m a *ᵥ z)
        (passedWord (d := d) x H hs (slotWord A a) u) := by
  change visitFreeLift d (visitFree d x)
    (visitContact g (S (d := d) x H hs) (load x m z ((S (d := d) x H hs).V visitVacuumWord u))) = _
  simp only [load, map_sum, map_smul, contact_basis x H hs A g m hm hI,
    passedWord, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, visitFreeLift_body]


section WordEffects

open scoped ComplexConjugate

private def wordAddress (m : ℕ) (i : Σ a : Word A m, Dim (d := d) (target A a)) :
    Address := (target A i.1, i.2.val, i.1.val)

private theorem wordAddress_injective (m : ℕ) : Function.Injective (wordAddress A m) := by
  rintro ⟨a, j⟩ ⟨b, k⟩ h
  have hab : a = b := Subtype.ext (congrArg (fun v : Address => v.2.2) h)
  subst b
  have hjk : j = k := Fin.ext (congrArg (fun v : Address => v.2.1) h)
  subst k
  rfl

private theorem gate_zero_off_wordAddress (m : ℕ) (hm : main d m ∨ lowRange d m)
    (hI : g.slots = A) (j : Dim (d := d) m) (b : Address)
    (hb : b ∉ Set.range (wordAddress A m)) : g.C b (m, j.val, 0) = 0 := by
  by_contra hn
  have hcharge := g.charge m _ (vacuumCharge d m j) b hn
  have hpart : IdleLaw.part b.2.2 (A.I m) := by
    by_cases hzero : b.2.2 = 0
    · simp [hzero, IdleLaw.part]
    · by_contra h
      exact hn (gate_outside_words A g m hm hI j b hzero h)
  have hq : b.1 + index b.2.2 = m := hcharge.1
  let a : Word A m := ⟨b.2.2, hpart, by omega⟩
  have ht : target A a = b.1 := by
    change m - index b.2.2 = b.1
    omega
  have hok : b.2.1 < dimension d (target A a) := ht.symm ▸ hcharge.2.1
  exact hb ⟨⟨a, ⟨b.2.1, hok⟩⟩, by simp [wordAddress, ht, a]⟩

/-- The complete finite ordinary vacuum row has total effect one. -/
theorem wordColumn_complete (m : ℕ) (hm : main d m ∨ lowRange d m) (hI : g.slots = A) :
    (∑ a : Word A m, (wordColumn A g m a)ᴴ * wordColumn A g m a) = 1 := by
  ext j k
  have h := g.unitary m (m, j.val, 0) (m, k.val, 0) (vacuumCharge d m j) (vacuumCharge d m k)
  have hsum := (wordAddress_injective A m).hasSum_iff (a := if (m, j.val, (0 : IdleLaw.Word)) = (m, k.val, 0) then 1 else 0) (f :=
    fun b => conj (g.C b (m, j.val, 0)) * g.C b (m, k.val, 0))
    (fun b hb => by rw [gate_zero_off_wordAddress A g m hm hI j b hb, map_zero, zero_mul])
  have hs := (hsum.mpr h).tsum_eq
  rw [tsum_fintype, Fintype.sum_sigma] at hs
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    wordColumn, wordAddress, Function.comp_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
    and_true, Fin.val_inj] using hs

/-- The exact finite instrument, with all nonempty words and vacuum. -/
def wordInstrument (m : ℕ) (hm : main d m ∨ lowRange d m) (hI : g.slots = A) :
    HaarInstrument (dimension d m) (Word A m) where
  effect a := (wordColumn A g m a)ᴴ * wordColumn A g m a
  effect_pos a := Matrix.posSemidef_conjTranspose_mul_self _
  remainder_pos := by rw [wordColumn_complete A g m hm hI, sub_self]; exact Matrix.PosSemidef.zero

end WordEffects

section PhysicalSplit

open StationaryUpperResidence
open private q_coordinate free_zeroSlot from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence
open private slotProjection from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

private theorem load_past (m : ℕ) (z : Dim (d := d) m → ℂ) {u : x.H.E}
    (hu : u ∈ Past (d := d) x H) : load x m z u ∈ visitBodySpace x H d (1 ≤ ·) := by
  refine (visitBodySpace x H d (1 ≤ ·)).sum_mem fun i _ =>
    (visitBodySpace x H d (1 ≤ ·)).smul_mem _ ?_
  intro j
  rw [visitBody_apply]
  by_cases he : j = ⟨m, i⟩
  · rw [he, lp.single_apply_self]
    exact hu
  · rw [lp.single_apply_ne _ _ _ he]
    exact Submodule.zero_mem _

private theorem Q_load (m : ℕ) (z : Dim (d := d) m → ℂ) {u : x.H.E} (hu : u ∈ Past (d := d) x H) :
    (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (Body x))
      (load x m z u) = if m = 0 ∨ boundary d m then 0 else load x m z u := by
  apply lp.ext
  funext i
  rw [q_coordinate x H (load_past x H m z hu)]
  by_cases he : i.1 = m
  · rw [he]
    split <;> rfl
  · have hz : load x m z u i = 0 := by
      simp only [load, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => he (congrArg Sigma.fst h)), smul_zero]
    rw [hz]
    split <;> split <;> simp only [lp.coeFn_zero, Pi.zero_apply, hz]

private theorem P_passedWord (ν : VisitSlotWord) (u : (S (d := d) x H hs).rem.E) :
    slotProjection x H d (· ≠ 1) (passedWord (d := d) x H hs ν u) =
      if ν = visitVacuumWord then passedWord (d := d) x H hs ν u else 0 := by
  change slotProjection x H d (· ≠ (0 : ℤ) + 1) (visitFree d x ((S (d := d) x H hs).V ν u)) = _
  rw [free_zeroSlot x H hs 0]
  by_cases he : ν = visitVacuumWord
  · subst ν
    have hp : (S (d := d) x H hs).V visitVacuumWord u ∈ visitSlotSpace x H d (· ≠ 0) := by
      change (S (d := d) x H hs).V visitVacuumWord u ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E)
      rw [← visitSlotSpace_vacuum x H d hs]
      exact Set.mem_range_self u
    rw [(slotProjection_fixed x H d _ _).mpr hp, ite_eq_left rfl]
    rfl
  · have hp : slotProjection x H d (· ≠ 0) ((S (d := d) x H hs).V ν u) = 0 := by
      let Z := visitSlotSpace x H d (· ≠ 0)
      change Z.starProjection ((S (d := d) x H hs).V ν u) = 0
      apply Z.starProjection_apply_eq_zero_iff.mpr
      apply (Z.mem_orthogonal _).mpr
      intro w hw
      change w ∈ (Z : Set x.H.E) at hw
      rw [← visitSlotSpace_vacuum x H d hs] at hw
      obtain ⟨v, rfl⟩ := hw
      exact (S (d := d) x H hs).orthogonal _ _ (Ne.symm he) v u
    rw [hp, map_zero, ite_eq_right he]

private theorem zeroSlot_load (m : ℕ) (z : Dim (d := d) m → ℂ)
    (ν : VisitSlotWord) (u : (S (d := d) x H hs).rem.E) :
    zeroSlot x H 1 (load x m z (passedWord (d := d) x H hs ν u)) =
      if ν = visitVacuumWord then load x m z (passedWord (d := d) x H hs ν u) else 0 := by
  apply lp.ext
  funext i
  change slotProjection x H d (· ≠ 1) (load x m z (passedWord (d := d) x H hs ν u) i) = _
  simp only [load, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, map_sum, map_smul]
  by_cases he : ν = visitVacuumWord
  · rw [ite_eq_left he]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hp : slotProjection x H d (· ≠ 1) (passedWord (d := d) x H hs ν u) =
        passedWord (d := d) x H hs ν u := (P_passedWord (d := d) x H hs ν u).trans (ite_eq_left he)
    rw [visitBody_apply]
    by_cases hij : i = ⟨m, j⟩
    · rw [hij, lp.single_apply_self, hp]
    · rw [lp.single_apply_ne _ _ _ hij, map_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j _
    have hp : slotProjection x H d (· ≠ 1) (passedWord (d := d) x H hs ν u) = 0 :=
      (P_passedWord (d := d) x H hs ν u).trans (ite_eq_right he)
    rw [visitBody_apply]
    by_cases hij : i = ⟨m, j⟩
    · rw [hij, lp.single_apply_self, hp, smul_zero]
    · rw [lp.single_apply_ne _ _ _ hij, map_zero, smul_zero]

private abbrev gInstalled (G : StationaryContactData d) (B : ExteriorFallbackMargins d) :=
  stationaryGatesWithExterior (F := F) G A B

/-- The nonempty branch recursion keeps exactly the charged finite
words whose body destination stays outside the terminal test. -/
theorem installed_strict_step (G : StationaryContactData d) (B : ExteriorFallbackMargins d)
    (m : ℕ) (hm : main d m ∨ lowRange d m)
    (z : Dim (d := d) m → ℂ) (u : (S (d := d) x H G.spacing_pos).rem.E)
    (hu : (S (d := d) x H G.spacing_pos).V visitVacuumWord u ∈ Past (d := d) x H) :
    noZero x H G A F B (load x m z ((S (d := d) x H G.spacing_pos).V visitVacuumWord u)) 1 =
      ∑ a : Word A m,
        if a.val ≠ 0 ∧ ¬ (target A a = 0 ∨ boundary d (target A a)) then
          load x (target A a) (wordColumn A (gInstalled (F := F) A G B) m a *ᵥ z)
            (passedWord (d := d) x H G.spacing_pos (slotWord A a) u)
        else 0 := by
  let K := (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (Body x))
  let g := gInstalled (F := F) A G B
  let w := load x m z ((S (d := d) x H G.spacing_pos).V visitVacuumWord u)
  let f (a : Word A m) := load x (target A a) (wordColumn A g m a *ᵥ z)
    (passedWord (d := d) x H G.spacing_pos (slotWord A a) u)
  change K (visitStep x H d G.spacing_pos g w) - zeroSlot x H 1 (K (visitStep x H d G.spacing_pos g w)) =
    ∑ a, if a.val ≠ 0 ∧ ¬ (target A a = 0 ∨ boundary d (target A a)) then f a else 0
  rw [visit_expansion x H G.spacing_pos A g m hm rfl, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change K (f a) - zeroSlot x H 1 (K (f a)) = _
  rw [Q_load x H _ _ (passedWord_past x H G.spacing_pos _ u hu)]
  by_cases ht : target A a = 0 ∨ boundary d (target A a)
  · simp [ht]
  · rw [ite_eq_right ht]
    have hv : slotWord A a = visitVacuumWord ↔ a.val = 0 :=
      ⟨fun h => congrArg (fun w : VisitSlotWord => w.val) h, fun h => Subtype.ext h⟩
    have hz := zeroSlot_load x H G.spacing_pos (target A a) (wordColumn A g m a *ᵥ z) (slotWord A a) u
    change zeroSlot x H 1 (f a) = if slotWord A a = visitVacuumWord then f a else 0 at hz
    rw [hz]
    change f a - (if slotWord A a = visitVacuumWord then f a else 0) = _
    by_cases he : a.val = 0 <;> simp [he, ht, hv]

/-- The unique vacuum outcome in the complete ordinary word row. -/
def vacuumWord (m : ℕ) : Word A m :=
  ⟨0, by simp [IdleLaw.part], by simp [index]⟩

/-- The upper first-zero observation on one prefix is exactly the
vacuum word of its ordinary row. -/
theorem installed_firstZero_step (G : StationaryContactData d) (B : ExteriorFallbackMargins d)
    (m : ℕ) (hm : main d m ∨ lowRange d m) (ht : ¬ (m = 0 ∨ boundary d m))
    (z : Dim (d := d) m → ℂ) (u : (S (d := d) x H G.spacing_pos).rem.E)
    (hu : (S (d := d) x H G.spacing_pos).V visitVacuumWord u ∈ Past (d := d) x H) :
    firstZero x H G A F B (load x m z ((S (d := d) x H G.spacing_pos).V visitVacuumWord u)) 0 =
      load x (target A (vacuumWord A m))
        (wordColumn A (gInstalled (F := F) A G B) m (vacuumWord A m) *ᵥ z)
        (passedWord (d := d) x H G.spacing_pos visitVacuumWord u) := by
  let K := (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (Body x))
  let g := gInstalled (F := F) A G B
  let w := load x m z ((S (d := d) x H G.spacing_pos).V visitVacuumWord u)
  let f (a : Word A m) := load x (target A a) (wordColumn A g m a *ᵥ z)
    (passedWord (d := d) x H G.spacing_pos (slotWord A a) u)
  change zeroSlot x H 1 (K (visitStep x H d G.spacing_pos g w)) = _
  rw [visit_expansion x H G.spacing_pos A g m hm rfl, map_sum, map_sum,
    Finset.sum_eq_single (vacuumWord A m)]
  · change zeroSlot x H 1 (K (f (vacuumWord A m))) = _
    rw [Q_load x H _ _ (passedWord_past x H G.spacing_pos _ u hu)]
    have he : target A (vacuumWord A m) = m := by simp [target, vacuumWord, index]
    rw [ite_eq_right (by simpa only [he] using ht), zeroSlot_load]
    have hv : slotWord A (vacuumWord A m) = visitVacuumWord := Subtype.ext rfl
    rw [ite_eq_left hv, hv]
  · intro a _ ha
    change zeroSlot x H 1 (K (f a)) = 0
    rw [Q_load x H _ _ (passedWord_past x H G.spacing_pos _ u hu)]
    split
    · exact map_zero _
    · have hv : slotWord A a ≠ visitVacuumWord := fun h =>
        ha (Subtype.ext (congrArg (fun w : VisitSlotWord => w.val) h))
      rw [zeroSlot_load, ite_eq_right hv]
  · simp

/-- The outgoing record admits a fresh vacuum-input representative
for the next contact, in the exact physical positive past. -/
def nextRemainder (ν : VisitSlotWord) (u : (S (d := d) x H hs).rem.E)
    (hu : (S (d := d) x H hs).V visitVacuumWord u ∈ Past (d := d) x H) :
    {v : (S (d := d) x H hs).rem.E //
      (S (d := d) x H hs).V visitVacuumWord v = passedWord (d := d) x H hs ν u} := by
  have hp := passedWord_past x H hs ν u hu
  have hv : passedWord (d := d) x H hs ν u ∈ visitSlotSpace x H d (· ≠ 0) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) hp
  change passedWord (d := d) x H hs ν u ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hv
  rw [← visitSlotSpace_vacuum x H d hs] at hv
  exact ⟨Classical.choose hv, Classical.choose_spec hv⟩

theorem nextRemainder_inner (ν α : VisitSlotWord) (u v : (S (d := d) x H hs).rem.E)
    (hu : (S (d := d) x H hs).V visitVacuumWord u ∈ Past (d := d) x H)
    (hv : (S (d := d) x H hs).V visitVacuumWord v ∈ Past (d := d) x H) :
    ⟪(nextRemainder (d := d) x H hs ν u hu).val, (nextRemainder (d := d) x H hs α v hv).val⟫_ℂ =
      if ν = α then ⟪u, v⟫_ℂ else 0 := by
  rw [← ((S (d := d) x H hs).V visitVacuumWord).inner_map_map,
    (nextRemainder (d := d) x H hs ν u hu).property, (nextRemainder (d := d) x H hs α v hv).property]
  by_cases he : ν = α
  · subst α
    rw [ite_eq_left rfl, passedWord_inner]
  · rw [ite_eq_right he, passedWord_orthogonal x H hs he]

end PhysicalSplit

section MixerEffects

variable (G : StationaryContactData d) (B : ExteriorFallbackMargins d)

private abbrev installed := stationaryGatesWithExterior (F := F) G A B

/-- Every nonempty installed word matrix is the literal unmixed
amplitude followed on its input by the common source mixer. -/
theorem installed_wordColumn_right (G₀ : StationaryContactData d)
    (m : ℕ) (hm : main d m ∨ lowRange d m) (hunit : G₀.mix m = 1)
    (a : Word A m) (ha : a.val ≠ 0) :
    wordColumn A (installed (F := F) A G B) m a =
      wordColumn A (installed (F := F) A G₀ B) m a * G.mix m := by
  ext i j
  let b : Address := (target A a, i.val, a.val)
  have href (r : Dim (d := d) m) :
      (installed (F := F) A G₀ B).C b (m, r.val, 0) = amplitude A F m r.val b := by
    rw [(installed (F := F) A G₀ B).positive m hm r b ha]
    change (∑ k, amplitude A F m k.val b * G₀.mix m k r) = _
    rw [hunit, Finset.sum_eq_single r]
    · simp
    · intro k _ hne
      simp [hne]
    · simp
  change (installed (F := F) A G B).C b (m,j.val,0) =
    ∑ r, (installed (F := F) A G₀ B).C b (m,r.val,0) * G.mix m r j
  rw [(installed (F := F) A G B).positive m hm j b ha]
  simp only [href]
  rfl

/-- The vacuum probability effect conjugates by the source mixer
because the complete family of nonempty effects is conjugated. -/
theorem installed_vacuumEffect_conjugate (G₀ : StationaryContactData d)
    (m : ℕ) (hm : main d m ∨ lowRange d m) (hunit : G₀.mix m = 1) :
    let C := wordColumn A (installed (F := F) A G B) m (vacuumWord A m)
    let C₀ := wordColumn A (installed (F := F) A G₀ B) m (vacuumWord A m)
    Cᴴ * C = (G.mix m)ᴴ * (C₀ᴴ * C₀) * G.mix m := by
  let w := vacuumWord A m
  let M := wordColumn A (installed (F := F) A G B) m
  let M₀ := wordColumn A (installed (F := F) A G₀ B) m
  let U := G.mix m
  have hsum (G' : StationaryContactData d) :
      ∑ a ∈ Finset.univ.erase w,
        (wordColumn A (installed (F := F) A G' B) m a)ᴴ *
          wordColumn A (installed (F := F) A G' B) m a +
        (wordColumn A (installed (F := F) A G' B) m w)ᴴ *
          wordColumn A (installed (F := F) A G' B) m w = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ w)]
    exact wordColumn_complete A (installed (F := F) A G' B) m hm rfl
  have hterm (a : Word A m) (ha : a ∈ Finset.univ.erase w) :
      (M a)ᴴ * M a = Uᴴ * ((M₀ a)ᴴ * M₀ a) * U := by
    have hv : a.val ≠ 0 := fun he => (Finset.mem_erase.mp ha).1 (Subtype.ext he)
    dsimp only [M, M₀, U]
    rw [installed_wordColumn_right A G B G₀ m hm hunit a hv, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have htotal : (∑ a ∈ Finset.univ.erase w, (M a)ᴴ * M a) =
      Uᴴ * (∑ a ∈ Finset.univ.erase w, (M₀ a)ᴴ * M₀ a) * U := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl hterm
  have h := hsum G
  change (∑ a ∈ Finset.univ.erase w, (M a)ᴴ * M a) + (M w)ᴴ * M w = 1 at h
  have h₀ := hsum G₀
  change (∑ a ∈ Finset.univ.erase w, (M₀ a)ᴴ * M₀ a) + (M₀ w)ᴴ * M₀ w = 1 at h₀
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (G.unitary m)
  have hc := congrArg (fun D => Uᴴ * D * U) h₀
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU] at hc
  rw [htotal, ← hc, add_right_inj] at h
  exact h

/-- The singleton instrument observes the exact literal vacuum effect
and allows all nonempty outcomes to be omitted from that observation. -/
def zeroInstrument (m : ℕ) (hm : main d m ∨ lowRange d m) :
    HaarInstrument (dimension d m) PUnit.{1} where
  effect _ := (wordInstrument A (installed (F := F) A G B) m hm rfl).effect (vacuumWord A m)
  effect_pos _ := (wordInstrument A (installed (F := F) A G B) m hm rfl).effect_pos _
  remainder_pos := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (wordInstrument A (installed (F := F) A G B) m hm rfl).effect_le_one _

/-- The normalized trace of the zero instrument is the single-level
stationary zero transition. -/
theorem zeroInstrument_probability (m : ℕ) (hm : main d m ∨ lowRange d m) :
    (zeroInstrument (F := F) A G B m hm).probability PUnit.unit =
      IdleLaw.transition (installed (F := F) A G B) m 0 := by
  let C := wordColumn A (installed (F := F) A G B) m (vacuumWord A m)
  change (Matrix.trace (Cᴴ * C)).re / (dimension d m : ℝ) = _
  unfold IdleLaw.transition
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

end MixerEffects

section PrefixTree

open private ordinary_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

/-- Levels that can appear in the upper path tree, with their original
integer order and dimension. -/
abbrev UpperLevel (initial : ℕ) :=
  {m : ℕ // m ≤ initial ∧ (main d m ∨ lowRange d m) ∧ ¬ (m = 0 ∨ boundary d m)}

instance upperLevelFintype (initial : ℕ) : Fintype (UpperLevel (d := d) initial) :=
  Fintype.ofInjective (fun m => (⟨m.val, Nat.lt_succ_of_le m.property.1⟩ : Fin (initial + 1)))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

theorem ordinary_upper (G : StationaryContactData d) {m : ℕ} (hm : main d m ∨ lowRange d m) :
    ¬ (m = 0 ∨ boundary d m) := by
  rintro (hzero | hb)
  · exact (ordinary_pos G hm).ne' hzero
  · rcases hm with hm | hm
    · exact G.terminal_separate m hb hm
    · exact (not_lt_of_ge hb.2) hm.1

/-- The retained words are determined by the physical cut and ordinary
level ranges, independently of the random mixer. -/
abbrev Retained (m : ℕ) :=
  {a : Word A m // a.val ≠ 0 ∧ (main d (target A a) ∨ lowRange d (target A a)) ∧
    ¬ (target A a = 0 ∨ boundary d (target A a))}

private def nextLevel {initial : ℕ} (m : UpperLevel (d := d) initial) (a : Retained A m.val) :
    UpperLevel (d := d) initial :=
  ⟨target A a.val, (target_lt A a.val a.property.1).le.trans m.property.1, a.property.2⟩

/-- A level edge remembers the full occupation word, even when several
different words have the same body destination. -/
abbrev UpperEdge {initial : ℕ} (m n : UpperLevel (d := d) initial) :=
  {a : Word A m.val // target A a = n.val}

private def prefixes {initial : ℕ} (root : UpperLevel (d := d) initial) :
    (n : ℕ) → Σ P : Type, P → UpperLevel (d := d) initial
  | 0 => ⟨PUnit, fun _ => root⟩
  | n + 1 =>
    let previous := prefixes root n
    ⟨Σ p : previous.1, Retained A (previous.2 p).val,
      fun p => nextLevel A (previous.2 p.1) p.2⟩

private instance prefixFinite {initial : ℕ} (root : UpperLevel (d := d) initial) (n : ℕ) :
    Fintype (prefixes A root n).1 := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs
      (Fintype (Σ p : (prefixes A root n).1, Retained A ((prefixes A root n).2 p).val))

/-- A finite tree with one active root and one child for each retained
word at each previous prefix. -/
def upperTree {initial : ℕ} (root : UpperLevel (d := d) initial) :
    StrictHaarTree (UpperLevel (d := d) initial) (UpperEdge A) root where
  Node n := (prefixes A root n).1
  finiteNode _ := inferInstance
  level n := (prefixes A root n).2
  root_level _ := rfl
  root_unique := inferInstanceAs (Subsingleton PUnit)
  parent _ b := b.1
  descends n b := show target A b.2.val < ((prefixes A root n).2 b.1).val from
    target_lt A b.2.val b.2.property.1
  edge _ b := ⟨b.2.val, rfl⟩

/-- The matrix of an edge is its complete word matrix, with the
destination index transported to the level of the child. -/
def upperEdgeMatrix {initial : ℕ} (m n : UpperLevel (d := d) initial) (e : UpperEdge A m n) :
    Matrix (Dim (d := d) n.val) (Dim (d := d) m.val) ℂ :=
  fun j k => wordColumn A g m.val e.val (Fin.cast (congrArg (dimension d) e.property.symm) j) k

private def childWord {initial : ℕ} (root : UpperLevel (d := d) initial) (n : ℕ)
    (p : (upperTree A root).Node n) :
    (upperTree A root).Child n p ↪ Word A ((upperTree A root).level n p).val where
  toFun b := by
    rcases b with ⟨⟨q, v⟩, hq⟩
    change q = p at hq
    subst q
    exact v.val
  inj' := by
    rintro ⟨⟨q, v⟩, hq⟩ ⟨⟨r, w⟩, hr⟩ h
    change q = p at hq
    change r = p at hr
    subst q
    subst r
    change v.val = w.val at h
    have he : v = w := Subtype.ext h
    subst w
    rfl

/-- All retained prefix rows have a positive remainder, as subsets of
the complete ordinary contact rows. -/
theorem upperTree_substochastic {initial : ℕ} (root : UpperLevel (d := d) initial)
    (hI : g.slots = A) :
    (upperTree A root).Substochastic (dimension := fun m => dimension d m.val) (upperEdgeMatrix A g) := by
  apply (upperTree A root).substochastic_of_rowEmbedding (upperEdgeMatrix A g)
    (fun m => wordInstrument A g m.val m.property.2.1 hI) (childWord A root)
  intro n p b
  rcases b with ⟨⟨q, v⟩, hq⟩
  change q = p at hq
  subst q
  rfl

end PrefixTree

section PhysicalPrefixes

open StationaryUpperResidence
open private norm_sum_sq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

variable {initial : ℕ} (root : UpperLevel (d := d) initial)
variable (G : StationaryContactData d) (B : ExteriorFallbackMargins d)

private abbrev Record :=
  {u : (S (d := d) x H hs).rem.E //
    (S (d := d) x H hs).V visitVacuumWord u ∈ Past (d := d) x H}

private abbrev recordWave (u : Record (d := d) x H hs) := (S (d := d) x H hs).V visitVacuumWord u.val

private def prefixRecord (u : Record (d := d) x H hs) :
    (n : ℕ) → (upperTree A root).Node n → Record (d := d) x H hs
  | 0, _ => u
  | n + 1, p =>
    let r := prefixRecord u n p.1
    let v := nextRemainder (d := d) x H hs (slotWord A p.2.val) r.val r.property
    ⟨v.val, v.property.symm ▸ passedWord_past x H hs (slotWord A p.2.val) r.val r.property⟩

private def prefixCoefficient (z : Dim (d := d) root.val → ℂ) :
    (n : ℕ) → (p : (upperTree A root).Node n) →
      Dim (d := d) ((upperTree A root).level n p).val → ℂ
  | 0, _ => z
  | n + 1, p =>
    wordColumn A (installed (F := F) A G B) _ p.2.val *ᵥ prefixCoefficient z n p.1

private theorem prefixRecord_orthogonal (u : Record (d := d) x H hs) (n : ℕ)
    (p q : (upperTree A root).Node n) (h : p ≠ q) :
    ⟪(prefixRecord x H hs A root u n p).val, (prefixRecord x H hs A root u n q).val⟫_ℂ = 0 := by
  induction n with
  | zero => exact (h ((upperTree A root).root_unique.elim p q)).elim
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rcases q with ⟨q, b⟩
    let r := prefixRecord x H hs A root u n p
    let w := prefixRecord x H hs A root u n q
    change ⟪(nextRemainder (d := d) x H hs (slotWord A a.val) r.val r.property).val,
      (nextRemainder (d := d) x H hs (slotWord A b.val) w.val w.property).val⟫_ℂ = 0
    rw [nextRemainder_inner]
    split
    next he =>
      have hpq : p ≠ q := by
        intro hpq
        subst q
        have hab : a = b := Subtype.ext (slotWord_injective A _ he)
        subst b
        exact h rfl
      exact ih p q hpq
    next => rfl

private theorem prefixRecord_norm (u : Record (d := d) x H hs) (n : ℕ)
    (p : (upperTree A root).Node n) :
    ‖(prefixRecord x H hs A root u n p).val‖ = ‖u.val‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let r := prefixRecord x H hs A root u n p.1
    let v := nextRemainder (d := d) x H hs (slotWord A p.2.val) r.val r.property
    change ‖v.val‖ = ‖u.val‖
    rw [← ((S (d := d) x H hs).V visitVacuumWord).norm_map, v.property, passedWord,
      (visitFree d x).norm_map, ((S (d := d) x H hs).V _).norm_map]
    exact ih p.1

private theorem load_orthogonal (m n : ℕ) (z : Dim (d := d) m → ℂ) (w : Dim (d := d) n → ℂ)
    {u v : x.H.E} (h : ⟪u,v⟫_ℂ = 0) :
    ⟪load x m z u, load x n w v⟫_ℂ = 0 := by
  simp only [load, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases he : (m,i.val) = (n,j.val)
  · obtain ⟨rfl, hi⟩ := Prod.mk.inj he
    obtain rfl := Fin.ext hi
    rw [(visitBody d x.H m i).inner_map_map, h, mul_zero, mul_zero]
  · rw [visitBody_separate d x.H m n i j he, mul_zero, mul_zero]

private theorem load_norm_sq (m : ℕ) (z : Dim (d := d) m → ℂ) (u : x.H.E) :
    ‖load x m z u‖ ^ 2 = (∑ i, ‖z i‖ ^ 2) * ‖u‖ ^ 2 := by
  unfold load
  rw [norm_sum_sq x]
  · simp only [norm_smul, LinearIsometry.norm_map, mul_pow, Finset.sum_mul]
  · intro j _ k _ hjk
    rw [inner_smul_left, inner_smul_right,
      visitBody_separate d x.H m m j k (fun h => hjk (Fin.ext (congrArg Prod.snd h))),
      mul_zero, mul_zero]

private theorem retained_of_positive (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (m : UpperLevel (d := d) initial) (a : Word A m.val)
    (ht : ¬ (target A a = 0 ∨ boundary d (target A a)))
    (hp : 0 < IdleLaw.transition (installed (F := F) A G B) m.val a.val) :
    main d (target A a) ∨ lowRange d (target A a) := by
  have h := stationaryUsed_step G.spacing_pos G.total_pos.le hsep
    (show m.val ∈ stationaryUsed d from Or.inr (m.property.2.1.imp_right Or.inl)) hp
  change target A a ∈ stationaryUsed d at h
  rcases h with hzero | hm | hm | hb
  · exact (ht (Or.inl hzero)).elim
  · exact Or.inl hm
  · exact Or.inr hm
  · exact (ht (Or.inr hb)).elim

private theorem wordColumn_zero_of_not_ordinary
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (m : UpperLevel (d := d) initial) (a : Word A m.val)
    (ht : ¬ (target A a = 0 ∨ boundary d (target A a)))
    (ho : ¬ (main d (target A a) ∨ lowRange d (target A a))) :
    wordColumn A (installed (F := F) A G B) m.val a = 0 := by
  ext i j
  by_contra h
  change (installed (F := F) A G B).C (target A a,i.val,a.val) (m.val,j.val,0) ≠ 0 at h
  have hp := stationaryTransition_pos_iff.mpr ⟨j, i, h⟩
  exact ho (retained_of_positive A G B hsep m a ht hp)

/-- The physical step can use the fixed ordinary prefix tree.
Any word deleted by its ordinary-level condition has a zero matrix
whenever its body target is outside the terminal cut. -/
theorem installed_retained_step
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (m : UpperLevel (d := d) initial) (z : Dim (d := d) m.val → ℂ)
    (u : Record (d := d) x H G.spacing_pos) :
    noZero x H G A F B (load x m.val z (recordWave x H G.spacing_pos u)) 1 =
      ∑ a : Retained A m.val,
        load x (target A a.val) (wordColumn A (installed (F := F) A G B) m.val a.val *ᵥ z)
          (passedWord (d := d) x H G.spacing_pos (slotWord A a.val) u.val) := by
  rw [installed_strict_step x H A (F := F) G B m.val m.property.2.1 z u.val u.property]
  rw [← Finset.subtype_univ (fun a : Word A m.val => a.val ≠ 0 ∧
    (main d (target A a) ∨ lowRange d (target A a)) ∧
    ¬ (target A a = 0 ∨ boundary d (target A a)))]
  rw [Finset.sum_subtype_eq_sum_filter (f := fun a : Word A m.val =>
    load x (target A a) (wordColumn A (installed (F := F) A G B) m.val a *ᵥ z)
      (passedWord (d := d) x H G.spacing_pos (slotWord A a) u.val)), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.val = 0
  · simp [ha]
  by_cases ht : target A a = 0 ∨ boundary d (target A a)
  · simp [ht]
  by_cases ho : main d (target A a) ∨ lowRange d (target A a)
  · simp [ha, ht, ho]
  · simp [ha, ht, ho, wordColumn_zero_of_not_ordinary A G B hsep m a ht ho, load]

open private noZero_step strictStep zeroStep from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroEffect

private def prefixColumn (u : Record (d := d) x H G.spacing_pos)
    (z : Dim (d := d) root.val → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    (Body (d := d) x).E :=
  load x ((upperTree A root).level n p).val (prefixCoefficient A root (F := F) G B z n p)
    (recordWave x H G.spacing_pos (prefixRecord x H G.spacing_pos A root u n p))

/-- At each date the surviving upper column is the coherent sum over
the retained strict prefixes, with their exact body vectors and records. -/
theorem noZero_prefix_sum
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : Record (d := d) x H G.spacing_pos) (z : Dim (d := d) root.val → ℂ) (n : ℕ) :
    noZero x H G A F B (load x root.val z (recordWave x H G.spacing_pos u)) n =
      ∑ p : (upperTree A root).Node n, prefixColumn x H A root (F := F) G B u z n p := by
  induction n with
  | zero =>
    let p : (upperTree A root).Node 0 := PUnit.unit
    rw [Finset.sum_eq_single p]
    · rfl
    · intro q _ hq
      exact (hq ((upperTree A root).root_unique.elim q p)).elim
    · simp
  | succ n ih =>
    rw [noZero_step, ih, map_sum]
    let e : (upperTree A root).Node (n + 1) ≃
        (Σ p : (upperTree A root).Node n, Retained A ((upperTree A root).level n p).val) := Equiv.refl _
    have he : (∑ q : (upperTree A root).Node (n + 1),
        prefixColumn x H A root (F := F) G B u z (n + 1) q) =
        ∑ q, prefixColumn x H A root (F := F) G B u z (n + 1) (e.symm q) :=
      Fintype.sum_equiv e _ _ (fun q => by rw [e.symm_apply_apply])
    rw [he, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    let m := (upperTree A root).level n p
    let v := prefixRecord x H G.spacing_pos A root u n p
    let y := prefixCoefficient A root (F := F) G B z n p
    change noZero x H G A F B (load x m.val y (recordWave x H G.spacing_pos v)) 1 = _
    rw [installed_retained_step x H A G B hsep m y v]
    apply Finset.sum_congr rfl
    intro a _
    let w := nextRemainder (d := d) x H G.spacing_pos (slotWord A a.val) v.val v.property
    change _ = load x (target A a.val)
      (wordColumn A (installed (F := F) A G B) m.val a.val *ᵥ y)
      ((S (d := d) x H G.spacing_pos).V visitVacuumWord w.val)
    rw [w.property]

private def prefixZeroColumn (u : Record (d := d) x H G.spacing_pos)
    (z : Dim (d := d) root.val → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    (Body (d := d) x).E :=
  let m := ((upperTree A root).level n p).val
  let v := prefixRecord x H G.spacing_pos A root u n p
  let y := prefixCoefficient A root (F := F) G B z n p
  load x (target A (vacuumWord A m))
    (wordColumn A (installed (F := F) A G B) m (vacuumWord A m) *ᵥ y)
    (passedWord (d := d) x H G.spacing_pos visitVacuumWord v.val)

private theorem firstZero_prefix_sum
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : Record (d := d) x H G.spacing_pos) (z : Dim (d := d) root.val → ℂ) (n : ℕ) :
    firstZero x H G A F B (load x root.val z (recordWave x H G.spacing_pos u)) n =
      ∑ p : (upperTree A root).Node n, prefixZeroColumn x H A root (F := F) G B u z n p := by
  change zeroStep x H G A F B
    (noZero x H G A F B (load x root.val z (recordWave x H G.spacing_pos u)) n) = _
  rw [noZero_prefix_sum x H A root G B hsep, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  let m := (upperTree A root).level n p
  let v := prefixRecord x H G.spacing_pos A root u n p
  let y := prefixCoefficient A root (F := F) G B z n p
  change firstZero x H G A F B (load x m.val y (recordWave x H G.spacing_pos v)) 0 = _
  exact installed_firstZero_step x H A G B m.val m.property.2.1 m.property.2.2 y v.val v.property

/-- The squared norm of the physical first-zero column at a fixed
date is the sum of the exact prefix Born masses. -/
theorem firstZero_prefix_born
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : Record (d := d) x H G.spacing_pos) (z : Dim (d := d) root.val → ℂ) (n : ℕ) :
    ‖firstZero x H G A F B (load x root.val z (recordWave x H G.spacing_pos u)) n‖ ^ 2 =
      ∑ p : (upperTree A root).Node n,
        let m := ((upperTree A root).level n p).val
        let M := wordColumn A (installed (F := F) A G B) m (vacuumWord A m)
        (∑ j, ‖(M *ᵥ prefixCoefficient A root (F := F) G B z n p) j‖ ^ 2) * ‖u.val‖ ^ 2 := by
  rw [firstZero_prefix_sum x H A root (F := F) G B hsep, norm_sum_sq x]
  · apply Finset.sum_congr rfl
    intro p _
    dsimp only [prefixZeroColumn]
    rw [load_norm_sq, passedWord, (visitFree d x).norm_map,
      ((S (d := d) x H G.spacing_pos).V _).norm_map, prefixRecord_norm]
  · intro p _ q _ hpq
    apply load_orthogonal x
    rw [passedWord_inner]
    exact prefixRecord_orthogonal x H G.spacing_pos A root u n p q hpq

end PhysicalPrefixes

section HaarTrace

open StationaryUpperResidence StationaryFirstZeroEffect
open private vacuum_past from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstArrival
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {initial : ℕ} (root : UpperLevel (d := d) initial)
variable (G : StationaryContactData d) (B : ExteriorFallbackMargins d)

abbrev LevelDimension (m : UpperLevel (d := d) initial) := dimension d m.val

/-- Set the ordinary source mixer tuple on the finite prefix levels.
The original data determine every other field and mixer. -/
def installTuple (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    StationaryContactData d where
  __ := G
  mix m := if hm : m ≤ initial ∧ (main d m ∨ lowRange d m) ∧ ¬ (m = 0 ∨ boundary d m) then
    (z ⟨m, hm⟩).val else G.mix m
  unitary m := by
    split
    next hm => exact (z ⟨m, hm⟩).property
    next => exact G.unitary m

private theorem installTuple_mix (z : MixerTuple (LevelDimension (d := d) (initial := initial)))
    (m : UpperLevel (d := d) initial) : (installTuple G z).mix m.val = (z m).val := by
  simp only [installTuple, dite_eq_left m.property]

abbrev identityData : StationaryContactData d :=
  installTuple G (initial := initial) (fun _ => 1)

private theorem identityData_mix (m : UpperLevel (d := d) initial) :
    (identityData (initial := initial) G).mix m.val = 1 :=
  installTuple_mix G (fun _ => 1) m

private abbrev sourceEdgeMatrix {initial : ℕ} (m n : UpperLevel (d := d) initial)
    (a : UpperEdge A m n) :=
  upperEdgeMatrix A (installed (F := F) A (identityData (initial := initial) G) B) m n a

private theorem prefixCoefficient_amplitude
    (z : MixerTuple (LevelDimension (d := d) (initial := initial)))
    (v : Dim (d := d) root.val → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    prefixCoefficient A root (F := F) (installTuple G z) B v n p =
      ((upperTree A root).path n p).amplitude (sourceEdgeMatrix A (F := F) G B) z *ᵥ v := by
  induction n with
  | zero => change v = 1 *ᵥ v; rw [Matrix.one_mulVec]
  | succ n ih =>
    rcases p with ⟨p, a⟩
    let m := (upperTree A root).level n p
    let M := wordColumn A (installed (F := F) A (identityData (initial := initial) G) B) m.val a.val
    let W := ((upperTree A root).path n p).amplitude (sourceEdgeMatrix A (F := F) G B) z
    change wordColumn A (installed (F := F) A (installTuple G z) B) m.val a.val *ᵥ
      prefixCoefficient A root (F := F) (installTuple G z) B v n p =
        (M * (z m).val * W) *ᵥ v
    rw [installed_wordColumn_right A (installTuple G z) B (identityData (initial := initial) G)
      m.val m.property.2.1 (identityData_mix G m) a.val a.property.1,
      installTuple_mix G z m, ih p, Matrix.mulVec_mulVec]

private def bodyBasis {n : ℕ} (j : Fin n) (i : Fin n) : ℂ := if i = j then 1 else 0

private theorem mulVec_bodyBasis {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) ℂ) (j : Fin n) (i : ι) :
    (M *ᵥ bodyBasis j) i = M i j := by
  simp [Matrix.mulVec, dotProduct, bodyBasis, mul_ite]

private abbrev ρuniform (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (n : ℝ)⁻¹ • 1

private theorem ρuniform_pos (n : ℕ) : (ρuniform n).PosSemidef :=
  Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private theorem ρuniform_trace (n : ℕ) (hn : 0 < n) : Matrix.trace (ρuniform n) = 1 := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  change (((n : ℝ)⁻¹ : ℝ) : ℂ) * (n : ℂ) = 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', Complex.ofReal_one]

private theorem trace_gram {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ i, ∑ j, ‖M j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem uniformWord_born {ι : Type} [Fintype ι] {r n : ℕ}
    (C : Matrix ι (Fin r) ℂ) (K : Matrix (Fin r) (Fin n) ℂ) :
    (Matrix.trace ((Cᴴ * C) * (K * ρuniform n * Kᴴ))).re =
      (∑ j : Fin n, ∑ i : ι, ‖(C *ᵥ (K *ᵥ bodyBasis j)) i‖ ^ 2) / (n : ℝ) := by
  have ht : Matrix.trace ((Cᴴ * C) * (K * Kᴴ)) = Matrix.trace ((C * K)ᴴ * (C * K)) := by
    calc
      _ = Matrix.trace (((Cᴴ * C) * K) * Kᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Kᴴ * ((Cᴴ * C) * K)) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [ρuniform, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_smul, ht, Matrix.mulVec_mulVec, mulVec_bodyBasis]
  change Complex.reCLM ((n : ℝ)⁻¹ • ((C * K)ᴴ * (C * K)).trace) = _
  rw [map_smul, Complex.reCLM_apply, trace_gram, div_eq_inv_mul]
  rfl

private theorem rootVacuum_range :
    x.o ∈ Set.range ((S (d := d) x H G.spacing_pos).V visitVacuumWord) := by
  rw [visitSlotSpace_vacuum x H d G.spacing_pos]
  exact visitSlotSpace_mono x H d (fun n hn he => by subst n; norm_num at hn)
    (vacuum_past x H (d := d))

private def rootRecord : Record (d := d) x H G.spacing_pos :=
  ⟨Classical.choose (rootVacuum_range x H G),
    (Classical.choose_spec (rootVacuum_range x H G)).symm ▸ vacuum_past x H (d := d)⟩

private theorem rootRecord_wave :
    recordWave x H G.spacing_pos (rootRecord x H G) = x.o :=
  Classical.choose_spec (rootVacuum_range x H G)

private theorem rootRecord_norm_sq : ‖(rootRecord x H G).val‖ ^ 2 = 1 := by
  rw [← ((S (d := d) x H G.spacing_pos).V visitVacuumWord).norm_map]
  change ‖recordWave x H G.spacing_pos (rootRecord x H G)‖ ^ 2 = 1
  rw [rootRecord_wave, QG.Cutoffs.vacuumNorm x.D, one_pow]

private theorem load_bodyBasis (m : ℕ) (j : Dim (d := d) m) (u : x.H.E) :
    load x m (bodyBasis j) u = visitBody d x.H m j u := by
  simp [load, bodyBasis, ite_smul]

private abbrev prefixZeroInstrument (m : UpperLevel (d := d) initial) :=
  zeroInstrument (F := F) A (identityData (initial := initial) G) B m.val m.property.2.1

/-- The normalized installed first-zero trace is the full strict
prefix Born law, with the exact Haar instrument at each source. -/
theorem effect_trace_eq_prefix
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (N : ℕ) (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    (effect x H (installTuple G z) A F B root.val N).trace.re / (dimension d root.val : ℝ) =
      (upperTree A root).firstZeroMass (sourceEdgeMatrix A (F := F) G B)
        (ρuniform (dimension d root.val)) (prefixZeroInstrument A (F := F) G B)
        (fun _ _ => True) N z := by
  let G' := installTuple G z
  let T := upperTree A root
  let ρ := ρuniform (dimension d root.val)
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G B
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G B
  let F₁ (n : ℕ) (p : T.Node n) := ((T.path n p).amplitude W z)
  let C (n : ℕ) (p : T.Node n) :=
    wordColumn A (installed (F := F) A G' B) (T.level n p).val (vacuumWord A (T.level n p).val)
  let born (j : Dim (d := d) root.val) (n : ℕ) (p : T.Node n) :=
    ∑ i, ‖(C n p *ᵥ (F₁ n p *ᵥ bodyBasis j)) i‖ ^ 2
  let Q := (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (Body x))
  have hb (j : Dim (d := d) root.val) (n : ℕ) :
      ‖firstZero x H G' A F B (Q (visitBody d x.H root.val j x.o)) n‖ ^ 2 =
        ∑ p : T.Node n, born j n p := by
    let u := rootRecord x H G'
    have hq : Q (visitBody d x.H root.val j x.o) =
        load x root.val (bodyBasis j) (recordWave x H G'.spacing_pos u) := by
      rw [show recordWave x H G'.spacing_pos u = x.o from rootRecord_wave x H G']
      rw [← load_bodyBasis x root.val j x.o, Q_load x H _ _ (vacuum_past x H (d := d)),
        ite_eq_right root.property.2.2]
    rw [hq, firstZero_prefix_born x H A root G' B hsep]
    simp only [u, rootRecord_norm_sq, mul_one]
    exact Finset.sum_congr rfl (fun p _ => by
      rw [prefixCoefficient_amplitude A root G B z])
  have hz (n : ℕ) (p : T.Node n) :
      (Z (T.level n p)).wordMass (T.incoming W ρ n p z) (z (T.level n p)) PUnit.unit =
        (∑ j : Dim (d := d) root.val, born j n p) / (dimension d root.val : ℝ) := by
    let m := T.level n p
    have hm := installed_vacuumEffect_conjugate A (F := F) G' B (identityData (initial := initial) G)
      m.val m.property.2.1 (identityData_mix G m)
    change (C n p)ᴴ * C n p = (G'.mix m.val)ᴴ * (Z m).effect PUnit.unit * G'.mix m.val at hm
    rw [installTuple_mix G z m] at hm
    change (Matrix.trace ((z m).valᴴ * (Z m).effect PUnit.unit * (z m).val *
      (F₁ n p * ρ * (F₁ n p)ᴴ))).re = _
    rw [← hm]
    exact uniformWord_born (C n p) (F₁ n p)
  rw [effect_normalized_trace]
  change (∑ j : Dim (d := d) root.val, ∑ n ∈ Finset.range N,
      ‖firstZero x H G' A F B (Q (visitBody d x.H root.val j x.o)) n‖ ^ 2) /
        (dimension d root.val : ℝ) = T.firstZeroMass W ρ Z (fun _ _ => True) N z
  simp_rw [hb, StrictHaarTree.firstZeroMass, ite_true, hz]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]

/-- The full independent Haar mean of the physical first-zero trace
has the cutoff times the uniform ordinary vacuum probability bound. -/
theorem effect_trace_Haar_mean_le
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) {p₀ : ℝ}
    (hzero : ∀ m, (main d m ∨ lowRange d m) →
      IdleLaw.transition (installed (F := F) A (identityData (initial := initial) G) B) m 0 ≤ p₀)
    (N : ℕ) :
    (∫ z : MixerTuple (LevelDimension (d := d) (initial := initial)),
      (effect x H (installTuple G z) A F B root.val N).trace.re / (dimension d root.val : ℝ)
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ (N : ℝ) * p₀ := by
  calc
    _ = ∫ z, (upperTree A root).firstZeroMass (sourceEdgeMatrix A (F := F) G B)
          (ρuniform (dimension d root.val)) (prefixZeroInstrument A (F := F) G B)
          (fun _ _ => True) N z ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial)) :=
      integral_congr_ae (Filter.Eventually.of_forall (effect_trace_eq_prefix x H A root (F := F) G B hsep N))
    _ ≤ _ := (upperTree A root).firstZero_mean_le
      (sourceEdgeMatrix A (F := F) G B) (ρuniform (dimension d root.val))
      (upperTree_substochastic A _ root rfl) (ρuniform_pos _) (ρuniform_trace _ (dimension_pos d _))
      (prefixZeroInstrument A (F := F) G B) (fun _ _ => True)
      (fun m => (zeroInstrument_probability A (F := F) _ B m.val m.property.2.1).le.trans
        (hzero m.val m.property.2.1)) N

/-- The lower mixer coordinates are exactly the strict upper-tree
levels other than the initial level. -/
abbrev LowerLevel := {m : UpperLevel (d := d) initial // m ≠ root}

abbrev LowerDimension (m : LowerLevel root) := dimension d m.val.val

/-- Install the supplied independent lower mixers and use the identity
at the initial level. -/
def extendLower (w : MixerTuple (LowerDimension root)) (m : UpperLevel (d := d) initial) :
    LevelMixer (LevelDimension m) :=
  if hm : m ≠ root then w ⟨m, hm⟩ else 1

private theorem replaceRoot (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    installTuple G (extendLower root fun m => z m.val) =
      unmixedAt (installTuple G z) root.val := by
  have hm : (installTuple G (extendLower root fun m => z m.val)).mix =
      (unmixedAt (installTuple G z) root.val).mix := by
    funext m
    by_cases he : m = root.val
    · subst m
      rw [installTuple_mix, show (unmixedAt (installTuple G z) root.val).mix root.val = 1 by
        simp [unmixedAt]]
      simp [extendLower]
    · have hu : (unmixedAt (installTuple G z) root.val).mix m = (installTuple G z).mix m := by
        simp [unmixedAt, he]
      rw [hu]
      dsimp only [installTuple]
      by_cases hp : m ≤ initial ∧ (main d m ∨ lowRange d m) ∧ ¬ (m = 0 ∨ boundary d m)
      · have hn : (⟨m, hp⟩ : UpperLevel (d := d) initial) ≠ root :=
          fun h => he (congrArg Subtype.val h)
        simp only [dite_eq_left hp, extendLower, dite_eq_left hn]
      · simp only [dite_eq_right hp]
  have sameMix (J K : StationaryContactData d) (h : J.mix = K.mix) : J = K := by
    cases J
    cases K
    cases h
    rfl
  exact sameMix _ _ hm

private theorem trace_unmixedAt (N : ℕ)
    (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    (effect x H (installTuple G z) A F B root.val N).trace =
      (effect x H (unmixedAt (installTuple G z) root.val) A F B root.val N).trace := by
  let G' := installTuple G z
  let U := G'.mix root.val
  let E := effect x H (unmixedAt G' root.val) A F B root.val N
  rw [ordinary_effect_conjugate x H G' A F B root.val N root.property.2.1]
  change (Uᴴ * E * U).trace = E.trace
  rw [Matrix.trace_mul_cycle, show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp (G'.unitary root.val),
    Matrix.one_mul]

/-- The installed first-zero trace averaged only over the independent
lower Haar mixers is at most the number of contacts times the uniform
ordinary vacuum probability bound. -/
theorem effect_trace_lower_Haar_mean_le
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) {p₀ : ℝ}
    (hzero : ∀ m, (main d m ∨ lowRange d m) →
      IdleLaw.transition (installed (F := F) A (identityData (initial := initial) G) B) m 0 ≤ p₀)
    (N : ℕ) :
    (∫ w : MixerTuple (LowerDimension root),
      (effect x H (installTuple G (extendLower root w)) A F B root.val N).trace.re /
        (dimension d root.val : ℝ) ∂mixerTupleHaar (LowerDimension root)) ≤ (N : ℝ) * p₀ := by
  let μ := mixerTupleHaar (LevelDimension (d := d) (initial := initial))
  let ν := mixerTupleHaar (LowerDimension root)
  let η := mixerTupleHaar (fun m : {m : UpperLevel (d := d) initial // ¬ m ≠ root} => dimension d m.val.val)
  let f (w : MixerTuple (LowerDimension root)) :=
    (effect x H (installTuple G (extendLower root w)) A F B root.val N).trace.re /
      (dimension d root.val : ℝ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : UpperLevel (d := d) initial => LevelMixer (LevelDimension m)) (· ≠ root)
  have hm : MeasurePreserving e μ (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun m : UpperLevel (d := d) initial => levelMixerHaar (LevelDimension m)) (· ≠ root)
  change (∫ w, f w ∂ν) ≤ _
  have hi : (∫ w, f w ∂ν) = ∫ z, f (e z).1 ∂μ := by
    calc
      _ = ∫ w, f w.1 ∂ν.prod η := by rw [integral_fun_fst, probReal_univ, one_smul]
      _ = _ := (hm.integral_comp' (fun w => f w.1)).symm
  rw [hi]
  have hf (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
      f (e z).1 = (effect x H (installTuple G z) A F B root.val N).trace.re / (dimension d root.val : ℝ) := by
    change (effect x H (installTuple G (extendLower root fun m => z m.val)) A F B root.val N).trace.re / _ = _
    rw [replaceRoot root G z, ← trace_unmixedAt x H A root (F := F) G B N z]
  simp_rw [hf]
  exact effect_trace_Haar_mean_le x H A root G B hsep hzero N

/-- The physical normalized trace is continuous in the independent
lower mixer coordinates and hence integrable under their product Haar law. -/
theorem effect_trace_lower_Haar_integrable
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (N : ℕ) :
    Integrable (fun w : MixerTuple (LowerDimension root) =>
      (effect x H (installTuple G (extendLower root w)) A F B root.val N).trace.re /
        (dimension d root.val : ℝ)) (mixerTupleHaar (LowerDimension root)) := by
  let T := upperTree A root
  let ρ := ρuniform (dimension d root.val)
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G B
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G B
  have hcont : Continuous (T.firstZeroMass W ρ Z (fun _ _ => True) N) := by
    unfold StrictHaarTree.firstZeroMass
    simp only [ite_true]
    refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun p _ => ?_
    exact (Z (T.level n p)).continuous_wordMass_apply
      (T.continuous_incoming W ρ n p) (continuous_apply (T.level n p)) PUnit.unit
  have hlower : Continuous (extendLower root) := by
    apply continuous_pi
    intro m
    by_cases hm : m ≠ root
    · simpa only [extendLower, dite_eq_left hm] using
        (continuous_apply (⟨m, hm⟩ : LowerLevel root) :
          Continuous (fun w : MixerTuple (LowerDimension root) => w ⟨m, hm⟩))
    · simpa only [extendLower, dite_eq_right hm] using
        (continuous_const : Continuous (fun _ : MixerTuple (LowerDimension root) =>
          (1 : LevelMixer (LevelDimension m))))
  rw [funext (fun w => effect_trace_eq_prefix x H A root (F := F) G B hsep N (extendLower root w))]
  exact (hcont.comp hlower).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The physical trace is nonnegative pointwise for every fixed lower
mixer tuple. -/
theorem effect_trace_lower_nonneg (N : ℕ) (w : MixerTuple (LowerDimension root)) :
    0 ≤ (effect x H (installTuple G (extendLower root w)) A F B root.val N).trace.re /
      (dimension d root.val : ℝ) :=
  div_nonneg ((Complex.nonneg_iff.mp (effect_pos x H (installTuple G (extendLower root w))
    A F B root.val N).trace_nonneg).1) (Nat.cast_nonneg _)

end HaarTrace

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
