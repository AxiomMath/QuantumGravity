import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCarrier

/-! Off-setting orthogonality of the physical polygon focuses. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Live Opening PolygonRead)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation

open PhysicalPolygonOccupationScreen (ReadsTT physical_read_tt)
open PhysicalPolygonDyadColours (colour ttBand)
open private scalar_match_spin range_eq_clockTT embeddings_range_eq from
  QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram

universe u

variable {s t : QG.ScalarModel.BH.IdleLaw.Setting} {μ ν : Measure Mat3} {shape shape' : Shape41 → Order}
variable {c : Constants} {x : Realized c}

private theorem clockTT_subset {R S : ℝ} (hRS : R ^ (4 / 5 : ℝ) ≤ S ^ (4 / 5 : ℝ))
    {N : ℕ} (p : Shell N) (σ : Spins N) :
    {k | k ∈ clockParticles c S p σ ∧ σ k ≠ sc} ⊆
      {k | k ∈ clockParticles c R p σ ∧ σ k ≠ sc} := by
  rintro k ⟨hk, hspin⟩
  have h : S ^ (4 / 5 : ℝ) < frequency c (p k) := by
    simpa [clockParticles, clockGroup, hspin] using hk
  exact ⟨by simpa [clockParticles, clockGroup, hspin] using hRS.trans_lt h, hspin⟩

private theorem orderedIndices_eq {N : ℕ} {i j : Fin 16 ↪ Fin N} {lengthAt : Fin N → ℝ}
    (hij : range i = range j) (hi : StrictMono (lengthAt ∘ i))
    (hj : StrictMono (lengthAt ∘ j)) : i = j := by
  have h : lengthAt ∘ i = lengthAt ∘ j := by
    apply hi.eq_of_range_eq hj
    rw [Set.range_comp, Set.range_comp, hij]
  apply Function.Embedding.ext
  intro k
  obtain ⟨l, hl⟩ : j k ∈ range i := hij.symm ▸ mem_range_self k
  have he : (lengthAt ∘ i) l = (lengthAt ∘ i) k :=
    (congrArg lengthAt hl).trans (congrFun h k).symm
  simpa only [hi.injective he] using hl

variable (A : Chart s μ shape) (A' : Chart t ν shape')

/-- Even when the scalar selections differ, two occupations of the same
coefficient have exactly the same sorted TT momenta. -/
theorem common_orderedTT {N : ℕ} {p : Shell N} {σ : Spins N}
    (h : Occupied A c p σ) (h' : Occupied A' c p σ) :
    ∃ (odd odd' : Bool) (a a' : Row),
      a ∈ A.domain odd ∧ a' ∈ A'.domain odd' ∧ (A.momenta a).1 = (A'.momenta a').1 := by
  obtain ⟨i, l, a, ha, hi, hscalar, hclock⟩ := h
  obtain ⟨i', l', a', ha', hi', hscalar', hclock'⟩ := h'
  have hI := range_eq_clockTT (fun j => (hi j).1) (fun _ h => scalar_match_spin hscalar h) hclock
  have hI' := range_eq_clockTT (fun j => (hi' j).1) (fun _ h => scalar_match_spin hscalar' h) hclock'
  have hrange : range i = range i' := by
    rcases le_total (r s.1 ^ (4 / 5 : ℝ)) (r t.1 ^ (4 / 5 : ℝ)) with hle | hle
    · symm
      apply embeddings_range_eq
      rw [hI, hI']
      exact clockTT_subset hle p σ
    · apply embeddings_range_eq
      rw [hI, hI']
      exact clockTT_subset hle p σ
  let lengthAt (k : Fin N) := ‖c.length • p k‖
  have hmono : StrictMono (lengthAt ∘ i) := by
    have he : lengthAt ∘ i = (fun j => ‖(A.momenta a).1 j‖) :=
      funext fun j => congrArg norm (hi j).2
    rw [he]
    exact (A.regular _ a ha).2.2.2.2.2.2.2.2.2.2.1
  have hmono' : StrictMono (lengthAt ∘ i') := by
    have he : lengthAt ∘ i' = (fun j => ‖(A'.momenta a').1 j‖) :=
      funext fun j => congrArg norm (hi' j).2
    rw [he]
    exact (A'.regular _ a' ha').2.2.2.2.2.2.2.2.2.2.1
  have he := orderedIndices_eq hrange hmono hmono'
  exact ⟨l.isSome, l'.isSome, a, a', ha, ha', funext fun j =>
    (hi j).2.symm.trans (he.symm ▸ (hi' j).2)⟩

private theorem same_shape (hA : ReadsTT A) (hA' : ReadsTT A')
    {odd odd' : Bool} {a a' : Row} (ha : a ∈ A.domain odd) (ha' : a' ∈ A'.domain odd')
    (h : (A.momenta a).1 = (A'.momenta a').1) : a.shape = a'.shape := by
  have he := hA odd (A.momenta a) ⟨a, ha, rfl⟩
  have he' := hA' odd' (A'.momenta a') ⟨a', ha', rfl⟩
  rw [A.recovers ha] at he
  rw [A'.recovers ha'] at he'
  exact congrArg Prod.snd (he.trans ((physical_read_tt h).trans he'.symm))

private theorem tt_energy_eq {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    (∑ j, ‖(A.momenta a).1 j‖) = a.energy - ‖a.scalar‖ :=
  (A.regular odd a ha).2.2.2.2.2.2.2.2.2.1

/-- The TT energy band is measured after subtracting the optional scalar. -/
def TTEnergyIn (band : Set ℝ) : Prop :=
  ∀ odd a, a ∈ A.domain odd → a.energy - ‖a.scalar‖ ∈ band

/-- A pair of charts separates occupations by disjoint signed patches
or by disjoint bands for the sum of the physical TT leg energies. -/
def Separated : Prop :=
  Disjoint A.patch A'.patch ∨
    ∃ band band' : Set ℝ, TTEnergyIn A band ∧ TTEnergyIn A' band' ∧ Disjoint band band'

theorem not_occupied_of_separated (hA : ReadsTT A) (hA' : ReadsTT A')
    (hsep : Separated A A') {N : ℕ} {p : Shell N} {σ : Spins N}
    (h : Occupied A c p σ) : ¬ Occupied A' c p σ := by
  intro h'
  obtain ⟨odd, odd', a, a', ha, ha', hTT⟩ := common_orderedTT A A' h h'
  rcases hsep with hpatch | ⟨band, band', hband, hband', hd⟩
  · exact disjoint_left.mp hpatch (A.domainPatch odd a ha)
      (same_shape A A' hA hA' ha ha' hTT ▸ A'.domainPatch odd' a' ha')
  · have hE := (tt_energy_eq A ha).symm.trans
      ((congrArg (fun k : Order => ∑ j, ‖k j‖) hTT).trans (tt_energy_eq A' ha'))
    exact disjoint_left.mp hd (hband odd a ha) (hE ▸ hband' odd' a' ha')

/-- The physical Fock inner product vanishes across separated occupied
supports in all particle sectors. -/
theorem occupied_inner_eq_zero (hA : ReadsTT A) (hA' : ReadsTT A')
    (hsep : Separated A A') {u v : x.H.E}
    (hu : PhysicalPolygonRead.IsOccupied A u) (hv : PhysicalPolygonRead.IsOccupied A' v) :
    ⟪u, v⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [hu n, hv n] with k hku hkv σ
  by_cases h : x.F.wave n u k σ = 0
  · exact Or.inl h
  · exact Or.inr (not_not.mp fun h' =>
      not_occupied_of_separated A A' hA hA' hsep (hku σ h) (hkv σ h'))

/-- The canonical row energy window gives the unit-multiplier TT band. -/
theorem ttBand_one (A : Chart s μ shape) :
    TTEnergyIn A (ttBand 1 1 s) := by
  intro odd a ha
  have henergy := (A.regular odd a ha).2.1
  have hscalar := (A.regular odd a ha).2.2.2.2.1
  have hmax : ‖a.scalar‖ ≤ 2 * r s.1 ^ (11 / 20 : ℝ) := by
    cases odd
    · change a.scalar = 0 at hscalar
      rw [hscalar, norm_zero]
      unfold r
      positivity
    · exact hscalar.2.le
  rw [PhysicalPolygonDyadColours.ttBand, one_mul, one_mul]
  exact ⟨sub_le_sub henergy.1 hmax, (sub_le_self _ (norm_nonneg _)).trans henergy.2⟩

/-- The concrete carrier uses the same frame-and-shape reader on its
even and odd charts. -/
theorem carrier_readsTT {ι : Type*} [Countable ι]
    (allocation : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch)
    (q : ι) (hw : PhysicalPolygonRows.Windows s) (hμ : uniformFrames μ) :
    ReadsTT (PhysicalPolygonCarrier.chart allocation q hw hμ) :=
  PhysicalPolygonOccupationScreen.readsTT_of_read _ (fun _ => rfl)

section Focus

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
variable {B : QG.Canonical.BH.System w f J F}
variable {P : Opening B s} {P' : Opening B t}

/-- Use the occupied-support fields of the actual reads and the
self-adjointness of the left focus to obtain their zero product. -/
theorem focus_mul_eq_zero (K : PolygonRead P) (K' : PolygonRead P')
    (hP : ReadsTT P.polygonChart) (hP' : ReadsTT P'.polygonChart)
    (hsep : Separated P.polygonChart P'.polygonChart) : K.focus * K'.focus = 0 := by
  ext v
  change K.focus (K'.focus v) = 0
  apply ext_inner_left ℂ
  intro u
  rw [inner_zero_right]
  calc
    ⟪u, K.focus (K'.focus v)⟫_ℂ = ⟪K.focus u, K'.focus v⟫_ℂ :=
      (K.projection.1.isSymmetric u (K'.focus v)).symm
    _ = 0 := occupied_inner_eq_zero P.polygonChart P'.polygonChart hP hP' hsep
      (K.physical.occupied u) (K'.physical.occupied v)

/-- Off-setting separation in the exact form used by `Link.separate`. -/
theorem separate {opening : ∀ s : Live B, Opening B s.val} (image : ∀ s, PolygonRead (opening s))
    (hread : ∀ s, ReadsTT (opening s).polygonChart)
    (hsep : Pairwise fun s t => Separated (opening s).polygonChart (opening t).polygonChart) :
    Pairwise fun s t => (image s).focus * (image t).focus = 0 := by
  intro s t hst
  exact focus_mul_eq_zero (image s) (image t) (hread s) (hread t) (hsep hst)

/-- Distinct signed allocations separate by shape. If the same patch
is reused, it suffices to separate the unit-multiplier TT bands. -/
theorem separate_of_patch_allocation {ι : Type*} [Countable ι]
    (allocation : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch)
    (patchAt : Live B → ι) {opening : ∀ s : Live B, Opening B s.val}
    (image : ∀ s, PolygonRead (opening s))
    (hread : ∀ s, ReadsTT (opening s).polygonChart)
    (hpatch : ∀ s, (opening s).polygonChart.patch ⊆ allocation.patch (patchAt s))
    (hband : ∀ {s t : Live B}, s ≠ t → patchAt s = patchAt t →
      Disjoint (ttBand 1 1 s.val) (ttBand 1 1 t.val)) :
    Pairwise fun s t => (image s).focus * (image t).focus = 0 := by
  apply separate image hread
  intro s t hst
  by_cases he : patchAt s = patchAt t
  · exact Or.inr ⟨_, _, ttBand_one _, ttBand_one _, hband hst he⟩
  · exact Or.inl ((allocation.patch_disjoint he).mono (hpatch s) (hpatch t))

/-- A single residue period works for the band alternative at all live
keys on its floor. The patch assignment must distinguish keys within
each dyad and may reuse a patch across dyads in the same residue. -/
theorem exists_residue_separate :
    ∃ (period : ℕ) (hp : 0 < period) (N : ℕ),
      ∀ {ι : Type u} [Countable ι]
        (allocation : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch)
        (patchAt : Live B → ι) {opening : ∀ s : Live B, Opening B s.val}
        (image : ∀ s, PolygonRead (opening s)),
        (∀ s, ReadsTT (opening s).polygonChart) →
        (∀ s, (opening s).polygonChart.patch ⊆ allocation.patch (patchAt s)) →
        (∀ s : Live B, N ≤ s.val.1) →
        (∀ {s t : Live B}, s ≠ t → patchAt s = patchAt t →
          s.val.1 ≠ t.val.1 ∧ colour hp s.val.1 = colour hp t.val.1) →
        Pairwise fun s t => (image s).focus * (image t).focus = 0 := by
  obtain ⟨period, hp, N, hband⟩ :=
    PhysicalPolygonDyadColours.exists_live_residue_disjoint (B := B)
      (lo := 1) (hi := 1) zero_lt_one zero_lt_one
  refine ⟨period, hp, N, ?_⟩
  intro ι _ allocation patchAt opening image hread hpatch hN hcolour
  apply separate_of_patch_allocation allocation patchAt image hread hpatch
  intro s t hst hstpatch
  obtain ⟨hdyad, hresidue⟩ := hcolour hst hstpatch
  exact hband s t (hN s) (hN t) hdyad hresidue

end Focus

end QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation
