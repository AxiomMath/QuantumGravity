import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram

/-! Assemble the canonical polygon embedding on the original closed row
spaces, retaining the physical screening and packed-column hypotheses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson (WaveIndex waveMeasure)
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized selectedRealized_wave waveClass waveClass_ae)
open QG.Scalar.Microscopic.PhysicalPolygonSlotGram (SlotProfile slot_inner_eq_zero_of_arm_ne slot_inner_eq_zero_of_masked)
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (branch)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowHilbert rowMaskCLM)
open private rawBranch from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private allPermuted fockSections occupied_relabel from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private pull from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open QG.Scalar.Scattering (wave_extensionality)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

private abbrev coeffRead (D : Insertion P) (z : Slot) := PhysicalPolygonRowClosure.read D z

/-- The permutation orbit of the admitted branch in a fixed physical sector. -/
def ShiftedSupport (d : ℕ) (admitted : ∀ n, Shell (d+n) → Spins (d+n) → Prop)
    {N : ℕ} (p : Shell N) (σ : Spins N) : Prop :=
  ∃ (n : ℕ) (h : d+n = N) (π : Equiv.Perm (Fin N)),
    admitted n (p ∘ π ∘ Fin.cast h) (σ ∘ π ∘ Fin.cast h)

private theorem shiftedSectors_support {d : ℕ}
    {admitted : ∀ n, Shell (d+n) → Spins (d+n) → Prop} {u : ∀ n, Sector (d+n)}
    (hu : ∀ n, OrderedCarrier (admitted n) (u n)) (N : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ, shiftedSectors (fun n => symmetricCarrier (u n)) N p σ ≠ 0 →
      ShiftedSupport d admitted p σ := by
  have h (n : ℕ) : ∀ᵐ p ∂volume, ∀ σ, symmetricCarrier (u n) p σ ≠ 0 →
      ShiftedSupport d admitted p σ := by
    filter_upwards [allPermuted (hu n)] with p hp σ hn
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (d+n)), u n (p ∘ π) (σ ∘ π) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hn (by simp [symmetricCarrier, symmetrize, hzero])
    exact ⟨n, rfl, π, (hp π).1 _ hπ⟩
  unfold shiftedSectors
  split
  · rename_i hN
    have cast_support (M N : ℕ) (e : M = N) (v : Sector M)
        (hv : ∀ᵐ p ∂volume, ∀ σ, v p σ ≠ 0 → ShiftedSupport d admitted p σ) :
        ∀ᵐ p ∂volume, ∀ σ, cast (congrArg Sector e) v p σ ≠ 0 →
          ShiftedSupport d admitted p σ := by
      cases e
      exact hv
    exact cast_support _ _ (Nat.add_sub_of_le hN) _ (h (N-d))
  · simp

private theorem shiftedSectors_at {d : ℕ} (u : ∀ n, Sector (d+n)) (n : ℕ) :
    shiftedSectors u (d+n) = u n := by
  rw [shiftedSectors, dite_eq_left (Nat.le_add_right d n)]
  have h (m : ℕ) (e : d+m = d+n) : cast (congrArg Sector e) (u m) = u n := by
    obtain rfl : m = n := by omega
    rfl
  exact h _ (Nat.add_sub_of_le (Nat.le_add_right d n))

private theorem total_at {K : Hilbert} {μ : Measure Mat3} {shape : Shape41 → Order}
    (A : QG.Canonical.PolygonView.Chart s μ shape) (X : Realized c) (z : Slot)
    (V : K.E → PhysicalPolygonRead.Base → X.H.E) (u : K.E)
    (odd : Bool) (n : ℕ) (p : Shell (16 + scalarCount odd + n)) (σ : Spins (16 + scalarCount odd + n))
    (hz : shiftedSectors (branch A X z V (!odd) u) (16 + scalarCount odd + n) p σ = 0) :
    PhysicalPolygonPackedColumn.total A X z V (16 + scalarCount odd + n) u p σ = branch A X z V odd u n p σ := by
  cases odd
  · change shiftedSectors (branch A X z V true u) _ p σ = 0 at hz
    simp only [PhysicalPolygonPackedColumn.total, Pi.add_apply]
    rw [hz, add_zero, shiftedSectors_at]
  · change shiftedSectors (branch A X z V false u) _ p σ = 0 at hz
    simp only [PhysicalPolygonPackedColumn.total, Pi.add_apply]
    rw [hz, zero_add, shiftedSectors_at]

private theorem support_occupied {d : ℕ} {A : QG.Canonical.PolygonView.Chart s P.frame.μ P.image}
    {admitted : ∀ n, Shell (d+n) → Spins (d+n) → Prop}
    (hOcc : ∀ n p σ, admitted n p σ → Occupied A c p σ)
    {N : ℕ} {p : Shell N} {σ : Spins N} (h : ShiftedSupport d admitted p σ) :
    Occupied A c p σ := by
  obtain ⟨n, e, π, hπ⟩ := h
  subst N
  exact occupied_relabel A c π (hOcc _ _ _ hπ)

variable (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)

/-- The clock particles of this ordered sample are precisely the sixteen
TT legs and the scalar leg of this row, when present. -/
def SelectedAt (odd : Bool) (n : ℕ) (a : Row) (k : Shell n)
    (j : Spins n) (τ : Fin 16 → Axis × Axis) : Prop :=
  let p := insertMomenta c odd (P.polygonChart.momenta a) k
  let σ := insertSpins odd τ j
  ∃ (i : Fin 16 ↪ Fin (16 + scalarCount odd + n)) (l : Option (Fin (16 + scalarCount odd + n))),
    l.isSome = odd ∧
    (∀ j, σ (i j) ≠ sc ∧ c.length • p (i j) = (P.polygonChart.momenta a).1 j) ∧
    (match l with
     | none => a.scalar = 0
     | some j => σ j = sc ∧ c.length • p j = a.scalar) ∧
    {j | j ∈ clockParticles c (r s.1) p σ} = Set.range i ∪ {j | l = some j}

/-- The geometric support check for the same chart on both parities.
At an ordered sample, any admitted permutation of the matching
parity is already admitted in this order. The other parity has no
admitted permutation there, including after shifting residual counts. -/
structure Screen : Prop where
  occupied : ∀ odd n p σ, admitted odd n p σ → Occupied P.polygonChart c p σ
  sample : ∀ odd n, ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      let p := insertMomenta c odd (P.polygonChart.momenta a) k
      let σ := insertSpins odd τ j
      (∀ π : Equiv.Perm (Fin (16 + scalarCount odd + n)),
        admitted odd n (p ∘ π) (σ ∘ π) → admitted odd n p σ) ∧
      ¬ ShiftedSupport (16 + scalarCount (!odd)) (admitted (!odd)) p σ ∧
      (admitted odd n p σ → SelectedAt (P := P) odd n a k j τ)

variable (D : Insertion P) (profiles : ∀ z, SlotProfile D admitted z)
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (screen : Screen (P := P) admitted)

include profiles in
private theorem profile_support (z : Slot) (u : (rowHilbert D z).E) (odd : Bool) (N : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ,
      shiftedSectors (branch P.polygonChart (selectedRealized x) z (fun v => ⇑(coeffRead D z v)) odd u)
        N p σ ≠ 0 → ShiftedSupport (16 + scalarCount odd) (admitted odd) p σ :=
  shiftedSectors_support (fun n => (profiles z).ordered odd n u) N

include screen in
theorem slot_occupied (z : Slot) (u : (rowHilbert D z).E) :
    IsOccupied P.polygonChart ((profiles z).put u) := by
  intro N
  filter_upwards [(profiles z).wave N u, profile_support admitted D profiles z u false N,
    profile_support admitted D profiles z u true N] with p hw he ho σ hn
  rw [show x.F.wave N ((profiles z).put u) p σ = _ from congrFun hw σ] at hn
  simp only [PhysicalPolygonPackedColumn.total, Pi.add_apply] at hn
  by_cases h : shiftedSectors
      (branch P.polygonChart (selectedRealized x) z (fun v => ⇑(coeffRead D z v)) false u) N p σ = 0
  · rw [h, zero_add] at hn
    exact support_occupied (screen.occupied true) (ho _ hn)
  · exact support_occupied (screen.occupied false) (he _ h)

include hJ in
private theorem lab_ae_of_shell {odd : Bool} {n : ℕ}
    {Q : Shell (16 + scalarCount odd + n) → Prop} (h : ∀ᵐ p ∂volume, Q p) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
      ∀ᵐ k : Shell n ∂volume, Q (insertMomenta c odd (P.polygonChart.momenta a) k) :=
  chart_pull_ae P.polygonChart (hJ odd) (Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n _).ae h))

include screen hJ in
private theorem ordered_profile (z : Slot) (u : (rowHilbert D z).E) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      (orderedWave odd n ((profiles z).put u) (P.polygonChart.momenta a) k j τ ≠ 0 →
        SelectedAt (P := P) odd n a k j τ) ∧
      P.polygonChart.factor c odd n a •
        orderedWave odd n ((profiles z).put u) (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (coeffRead D z u (coordinatesOnly a)) k j else 0 := by
  let V : (rowHilbert D z).E → PhysicalPolygonRead.Base → (selectedRealized x).H.E :=
    fun v => ⇑(coeffRead D z v)
  let g := polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z (V u)
  let raw := rawBranch P.polygonChart (selectedRealized x) z V odd n u
  have hraw : OrderedCarrier (admitted odd n) raw := (profiles z).ordered odd n u
  have hw := lab_ae_of_shell hJ ((profiles z).wave (16 + scalarCount odd + n) u)
  have ho := lab_ae_of_shell hJ (profile_support admitted D profiles z u (!odd) (16 + scalarCount odd + n))
  have hp := lab_ae_of_shell hJ (allPermuted hraw)
  have hr := polygonSector_read P.polygonChart c odd n hraw (hJ odd)
  filter_upwards [hw, ho, hp, hr, screen.sample odd n] with a ha ho hp hr hs hd
  have hv := selectedRealized_wave x n (V u (coordinatesOnly a))
  filter_upwards [ha hd, ho hd, hp hd, hr hd, hs hd, hv] with k hw ho hp hr hs hv j τ
  let p := insertMomenta c odd (P.polygonChart.momenta a) k
  let σ := insertSpins odd τ j
  obtain ⟨hAlign, hParity, hSelected⟩ := hs j τ
  have hz : shiftedSectors (branch P.polygonChart (selectedRealized x) z V (!odd) u)
      (16 + scalarCount odd + n) p σ = 0 :=
    not_ne_iff.mp fun hn => hParity (ho _ hn)
  have he : orderedWave odd n ((profiles z).put u) (P.polygonChart.momenta a) k j τ =
      polygonSector P.polygonChart c odd n g p σ := by
    calc
      _ = PhysicalPolygonPackedColumn.total P.polygonChart (selectedRealized x) z V
          (16 + scalarCount odd + n) u p σ := congrFun hw σ
      _ = _ := total_at P.polygonChart (selectedRealized x) z V u odd n p σ hz
  have hg : g σ (a,k) = if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (V u (coordinatesOnly a)) k j else 0 := by
    calc
      _ = if P.polygonChart.armAt a.shape = arm z then
          (P.polygonChart.profile odd a τ : ℂ) * (selectedRealized x).F.wave n (V u (coordinatesOnly a)) k j
          else 0 := polygonCoefficient_insert P.polygonChart c odd n z (V u) a k τ j
      _ = _ := by rw [congrFun hv j]; rfl
  by_cases hAdmitted : admitted odd n p σ
  · exact ⟨fun _ => hSelected hAdmitted, by rw [he]; exact (hr _ hAdmitted).trans hg⟩
  · have hzero (π : Equiv.Perm (Fin (16 + scalarCount odd + n))) :
        raw (p ∘ π) (σ ∘ π) = 0 :=
      not_ne_iff.mp fun hn => hAdmitted (hAlign π ((hp π).1 _ hn))
    have hWave : polygonSector P.polygonChart c odd n g p σ = 0 := by
      change symmetricCarrier raw p σ = 0
      simp [symmetricCarrier, symmetrize, hzero]
    have hCoef : g σ (a,k) = 0 := by
      have h := hzero 1
      change raw p σ = 0 at h
      change orderedRaw P.polygonChart c odd n (g σ) p = 0 at h
      rw [orderedRaw_insert P.polygonChart c odd n hd] at h
      have hroot : Real.sqrt (laboratoryWeight P.polygonChart c odd a).toReal ≠ 0 := by
        have hfactor := (chart_factor_pos (c := c) P.polygonChart hd n).ne'
        rw [polygon_factor_eq P.polygonChart c odd n hd] at hfactor
        exact (mul_ne_zero_iff.mp hfactor).2
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hroot))
    rw [he, hWave, ← hg, hCoef, smul_zero]
    exact ⟨fun h => (h rfl).elim, rfl⟩

include hJ screen in
theorem slot_ordered (z : Slot) (u : (rowHilbert D z).E) (odd : Bool) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      (orderedWave odd n ((profiles z).put u) (P.polygonChart.momenta a) k j τ ≠ 0 →
        SelectedAt (P := P) odd n a k j τ) ∧
      P.polygonChart.factor c odd n a •
        orderedWave odd n ((profiles z).put u) (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (coeffRead D z u (coordinatesOnly a)) k j else 0 := by
  filter_upwards [ae_all_iff.mpr (ordered_profile admitted D profiles hJ screen z u odd)] with a ha hd n
  exact ha n hd

private theorem occupied_add {v u : x.H.E} (hv : IsOccupied P.polygonChart v)
    (hu : IsOccupied P.polygonChart u) : IsOccupied P.polygonChart (v+u) := by
  intro n
  filter_upwards [hv n, hu n, (fockSections x).wave_add n v u] with p hv hu hp j hn
  by_cases hz : x.F.wave n v p j = 0
  · apply hu j
    have h := congrFun hp j
    change x.F.wave n (v + u) p j = x.F.wave n v p j + x.F.wave n u p j at h
    rwa [h, hz, zero_add] at hn
  · exact hv j hz

private theorem occupied_zero : IsOccupied P.polygonChart (0 : x.H.E) := by
  intro n
  have h : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [fockSections] using (fockSections x).wave_smul n (0 : ℂ) (0 : x.H.E)
  filter_upwards [h] with p hp j hn
  exact (hn (congrFun hp j)).elim

private theorem occupied_closed : IsClosed {v : x.H.E | IsOccupied P.polygonChart v} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q v hq hv n
  apply ae_all_iff.mpr
  intro σ
  let i : WaveIndex := ⟨n, σ⟩
  have ht := ((waveClass x.F i).continuous.tendsto v).comp hv
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hf (m : ℕ) : ∀ᵐ p ∂volume, waveClass x.F i (q m) p ≠ 0 → Occupied P.polygonChart c p σ := by
    have hqm : IsOccupied P.polygonChart (q m) := hq m
    filter_upwards [hqm n, waveClass_ae x.F i (q m)] with p hp hwave hn
    exact hp σ (by simpa only [hwave] using hn)
  filter_upwards [hns, ae_all_iff.mpr hf, waveClass_ae x.F i v] with p hp hf hw hne
  by_contra hOcc
  have hz (m : ℕ) : waveClass x.F i (q (ns m)) p = 0 :=
    not_ne_iff.mp fun hn => hOcc (hf _ hn)
  have hconst : Tendsto (fun m => waveClass x.F i (q (ns m)) p) atTop (𝓝 0) := by
    simp only [hz]
    exact tendsto_const_nhds
  exact hne (hw.symm.trans (tendsto_nhds_unique hp hconst))

/-- The focus is occupied whenever each packed column is occupied. This
uses the entire Hilbert sum, including infinitely many nonzero slots. -/
theorem focus_occupied
    (h : ∀ z u, IsOccupied P.polygonChart (D.slotInsertion z u)) (v : x.H.E) :
    IsOccupied P.polygonChart (D.focus v) := by
  apply (occupied_closed (P := P)).mem_of_tendsto (D.parts_sum v)
  apply Eventually.of_forall
  intro K
  change IsOccupied P.polygonChart (∑ z ∈ K, D.part z v)
  exact Finset.sum_induction _ (fun u => IsOccupied P.polygonChart u)
    (fun _ _ => occupied_add) occupied_zero (fun z _ => by rw [D.part_apply]; exact h z _)

/-- The ordered identity required from the actual packed fields.
The occupied hypothesis is needed to reconstruct them from their
ordered samples. Both identities refer to the original Fock wave. -/
structure PackedWave : Prop where
  occupied : ∀ z u, IsOccupied P.polygonChart (D.slotInsertion z u)
  ordered : ∀ odd z (u : (D.space z).E), ∀ᵐ a ∂rows P.frame.μ odd,
    a ∈ P.polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ, P.polygonChart.factor c odd n a •
      orderedWave odd n (D.slotInsertion z u) (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (D.read z u (coordinatesOnly a)) k j else 0

open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (read_includePacked exists_rowCut)

private abbrev includeInClosure (z : Slot) := PhysicalPolygonRowClosure.includePacked D z
open QG.Scalar.Microscopic.PhysicalPolygonReadColumn (readSection)

include hJ screen in
/-- The same ordered identity on occupied states identifies the
enlarged insertion with the actual packed column. -/
theorem packed_put_of_ordered
    (hPacked : PackedWave D) (z : Slot) (u : (D.space z).E) :
    (profiles z).put (includeInClosure D z u) = D.slotInsertion z u := by
  apply PhysicalPolygonReconstruction.determines P.polygonChart _ _
    (slot_occupied admitted D profiles screen z _) (hPacked.occupied z u)
  apply orderedMomentumEq_of_rows P.polygonChart
  intro odd
  have h := slot_ordered admitted D profiles hJ screen z (includeInClosure D z u) odd
  rw [show coeffRead D z (includeInClosure D z u) = D.read z u from read_includePacked D z u] at h
  filter_upwards [h, hPacked.ordered odd z u] with a h hp hd n
  filter_upwards [h hd n, hp hd n] with k hk hx j τ
  exact (smul_right_injective (M := ℂ) (chart_factor_pos (c := c) P.polygonChart hd n).ne')
    ((hk j τ).2.trans (hx j τ).symm)

/-- A total sector formula for the actual packed put also suffices
for inclusion, via Fock extensionality. -/
theorem packed_put_of_sectors
    (h : ∀ z N (u : (D.space z).E), x.F.wave N (D.slotInsertion z u) =ᵐ[volume]
      PhysicalPolygonPackedColumn.total P.polygonChart (selectedRealized x) z (readSection D z) N u)
    (z : Slot) (u : (D.space z).E) :
    (profiles z).put (includeInClosure D z u) = D.slotInsertion z u := by
  apply wave_extensionality x.F
  exact fun N => ((profiles z).wave N (includeInClosure D z u)).trans (h z N u).symm

/-- The masked body Gram is needed only for distinct slots on the same arm. -/
def SharedArmGram : Prop :=
  ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
    ∀ (S T : Set Four) (hS : MeasurableSet S) (hT : MeasurableSet T)
      (u : (D.space z).E) (v : (D.space z').E),
      ⟪rowMaskCLM hS (D.read z u), rowMaskCLM hT (D.read z' v)⟫_ℂ = 0

/-- Compatibility of the actual packed read with the physical mate after
compressing to the packed Hilbert sum. The shape is reflected and the
physical momentum reverses at the same frame and energy. -/
def PackedMate : Prop :=
  ∀ z v, ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    D.read z (pull D (mate x v) z) (g,-k,ζ,P.polygonChart.mirror y) =
      mate x (D.read z (pull D v z) (g,k,ζ,y))

include hJ screen in
/-- The canonical embedding with its physical columns in the original
Hilbert space and its read on the original Cartesian/Haar coefficient law. -/
def embedding
    (hTag : ∀ odd n p σ, admitted odd n p σ →
      (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hGram : SharedArmGram D)
    (hPut : ∀ z u, (profiles z).put (includeInClosure D z u) = D.slotInsertion z u)
    (hMate : PackedMate D) : Embedding D where
  space := rowHilbert D
  put z := (profiles z).put
  read := coeffRead D
  apart z z' hne u v := by
    by_cases ha : arm z = arm z'
    · exact slot_inner_eq_zero_of_masked D admitted hTag hJ hPole z z' (profiles z) (profiles z')
        (hGram z z' hne ha) u v
    · exact slot_inner_eq_zero_of_arm_ne D admitted hTag hJ hPole z z' ha (profiles z) (profiles z') u v
  includePacked z := includeInClosure D z
  packedPut := hPut
  packedRead := read_includePacked D
  rowCut z u S hS := exists_rowCut D z u hS
  occupied := slot_occupied admitted D profiles screen
  selected z u odd :=
    (slot_ordered admitted D profiles hJ screen z u odd).mono fun _ h hd n =>
      (h hd n).mono fun _ hk j τ => (hk j τ).1
  coefficient odd z u :=
    (slot_ordered admitted D profiles hJ screen z u odd).mono fun _ h hd harm n =>
      (h hd n).mono fun _ hk j τ => by simpa only [ite_eq_left harm] using (hk j τ).2
  offArm odd z u :=
    (slot_ordered admitted D profiles hJ screen z u odd).mono fun _ h hd harm n =>
      (h hd n).mono fun _ hk j τ => by
        apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) P.polygonChart hd n).ne'
        simpa only [ite_eq_right harm, smul_zero] using (hk j τ).2
  packedOccupied := focus_occupied D fun z u => hPut z u ▸ slot_occupied admitted D profiles screen z _
  support z v := by
    let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
    have h := (profiles z).source (includeInClosure D z (pull D v z))
    rw [show coeffRead D z (includeInClosure D z (pull D v z)) = D.read z (pull D v z) from
      read_includePacked D z _] at h
    exact (Measure.ae_ae_of_ae_prod h).mono fun _ hg =>
      (Measure.ae_ae_of_ae_prod hg).mono fun _ hk => Measure.ae_ae_of_ae_prod hk
  mateView := hMate

/-- Build the physical read and its charge resolution from the actual
packed ordered wave on the same chart. -/
def polygonRead
    (hTag : ∀ odd n p σ, admitted odd n p σ →
      (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hGram : SharedArmGram D) (hPacked : PackedWave D) (hMate : PackedMate D) :
    QG.Canonical.BH.IdleLaw.PolygonRead P :=
  (embedding admitted D profiles hJ screen hTag hPole hGram
    (packed_put_of_ordered admitted D profiles hJ screen hPacked) hMate).polygonRead
    ⟨hJ, PhysicalPolygonReconstruction.determines P.polygonChart⟩

end QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly
