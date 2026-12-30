import QG.Canonical.BlackHoles.ClockRun
import Mathlib.Topology.Compactness.LocallyCompact

/-! Volume V · The selected spectral aperture and fixed count family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Barrier Radius)
open QG.ScalarModel.BH.IdleLaw (Bin Mesh Selection Smoother mass measures period port quadratic spacing transition)
open QG.Canonical
open QG.Canonical.BH.IdleLaw

variable {u : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem portFrequency_eq (d : Mesh u) :
    2 * Real.pi / period d = spacing u / (1+d.ε) := by
  rw [period, spacing, div_div]
  congr 1
  ring

private theorem meshWidth_pos (d : Mesh u) : 0 < 1+d.ε :=
  add_pos one_pos d.allowed.2.2.2.2.2.1.1

private theorem portFrequency_pos (d : Mesh u) (hSpacing : 0 < spacing u) :
    0 < 2 * Real.pi / period d := by
  rw [portFrequency_eq]
  exact div_pos hSpacing (meshWidth_pos d)

/-- In physical frequency each installed band has half the grid spacing on either side. -/
theorem idlePortBand_eq_Ioo (d : Mesh u) (hSpacing : 0 < spacing u) (j : ℕ) :
    PartnerPorts.portBand d j = Ioo (mass u j - spacing u/2) (mass u j + spacing u/2) := by
  let γ := 2 * Real.pi / period d
  have hγ : 0 < γ := portFrequency_pos d hSpacing
  have hWidth : (1+d.ε)/2 * γ = spacing u/2 := by
    dsimp only [γ]
    rw [portFrequency_eq]
    field_simp [(meshWidth_pos d).ne']
  have hNeg : (-(1+d.ε)/2) * γ = -(spacing u/2) := by
    rw [neg_div, neg_mul, hWidth]
  ext h
  change (-(1+d.ε)/2 < (h-mass u j)/γ ∧ (h-mass u j)/γ < (1+d.ε)/2) ↔
    mass u j - spacing u/2 < h ∧ h < mass u j + spacing u/2
  rw [lt_div_iff₀ hγ, div_lt_iff₀ hγ, hNeg, hWidth]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The affine frequency change and slot phase leave the support inside the installed band. -/
theorem idlePort_tsupport_subset (d : Mesh u) (j : ℕ) (a : ℤ) :
    tsupport (port d j a) ⊆ PartnerPorts.portBand d j := by
  let scale (h : ℝ) := (h - mass u j) / (2 * Real.pi / period d)
  have hsub : tsupport (port d j a) ⊆ scale ⁻¹' tsupport d.port := by
    apply closure_minimal _ ((isClosed_tsupport d.port).preimage (by fun_prop))
    intro h hSupport
    by_contra hOutside
    have hz : d.port ((h - mass u j) / (2 * Real.pi / period d)) = 0 :=
      image_eq_zero_of_notMem_tsupport hOutside
    exact hSupport (by simp [port, hz])
  exact hsub.trans (preimage_mono d.profile.2.2.1)

/-- Distinct grid indices have disjoint open port bands, including adjacent indices. -/
theorem idlePortBand_disjoint (d : Mesh u) (hSpacing : 0 < spacing u) {j k : ℕ}
    (hne : j ≠ k) : Disjoint (PartnerPorts.portBand d j) (PartnerPorts.portBand d k) := by
  have hBefore (j k : ℕ) (hjk : j < k) :
      Disjoint (PartnerPorts.portBand d j) (PartnerPorts.portBand d k) := by
    rw [idlePortBand_eq_Ioo d hSpacing, idlePortBand_eq_Ioo d hSpacing]
    apply Set.disjoint_left.mpr
    intro h hj hk
    have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hjk
    have hGap : mass u j + spacing u ≤ mass u k := by
      simpa only [mass, add_mul, one_mul] using mul_le_mul_of_nonneg_right hcast hSpacing.le
    linarith only [hj.2, hk.1, hGap]
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact hBefore j k hjk
  · exact (hBefore k j hkj).symm

private theorem idlePortBand_positive (d : Mesh u) (hSpacing : 0 < spacing u) {j : ℕ} (hj : 0 < j) :
    PartnerPorts.portBand d j ⊆ Ioi 0 := by
  rw [idlePortBand_eq_Ioo d hSpacing]
  intro h hh
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : spacing u ≤ mass u j := by
    simpa only [mass, one_mul] using mul_le_mul_of_nonneg_right hj' hSpacing.le
  exact mem_Ioi.mpr (by linarith only [hh.1, hm, hSpacing])

private theorem idlePort_support_nonempty (d : Mesh u) (hSpacing : 0 < spacing u) (j : ℕ) (a : ℤ) :
    (tsupport (port d j a)).Nonempty := by
  have hProfile : ∃ n : ℤ, d.port (n : ℝ) ≠ 0 := by
    by_contra! h
    have hs : HasSum (fun _ : ℤ => (0 : ℝ)) 1 := by
      simpa only [zero_add, h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        d.profile.2.2.2 0
    exact one_ne_zero (hs.unique hasSum_zero)
  obtain ⟨n, hn⟩ := hProfile
  let γ := 2 * Real.pi / period d
  have hγ : 0 < γ := portFrequency_pos d hSpacing
  let v := mass u j + γ * (n : ℝ)
  have hv : (v - mass u j) / γ = (n : ℝ) := by
    dsimp only [v]
    field_simp
    ring
  refine ⟨v, subset_tsupport _ ?_⟩
  change (d.port ((v - mass u j)/γ) : ℂ) / Real.sqrt γ *
    QG.ScalarModel.cis (-(a : ℝ) * period d * (v - mass u j)) ≠ 0
  rw [hv]
  have hNum : (d.port (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hDenom : (Real.sqrt γ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hγ).ne'
  exact mul_ne_zero (div_ne_zero hNum hDenom) (Complex.exp_ne_zero _)

private theorem idlePort_compact_neighborhood (d : Mesh u) (hSpacing : 0 < spacing u) (j : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧ tsupport (port d j 0) ⊆ _root_.interior K ∧
      K ⊆ PartnerPorts.portBand d j := by
  have hSupport := idlePort_tsupport_subset d j 0
  have hBound : tsupport (port d j 0) ⊆ Icc (mass u j-spacing u/2) (mass u j+spacing u/2) :=
    hSupport.trans (by rw [idlePortBand_eq_Ioo d hSpacing]; exact Ioo_subset_Icc_self)
  have hCompact := isCompact_Icc.of_isClosed_subset (isClosed_tsupport (port d j 0)) hBound
  have hOpen : IsOpen (PartnerPorts.portBand d j) := by rw [idlePortBand_eq_Ioo d hSpacing]; exact isOpen_Ioo
  exact exists_compact_between hCompact hOpen hSupport

private def compactPort (d : Mesh u) (hSpacing : 0 < spacing u) (j : ℕ) : Set ℝ :=
  (idlePort_compact_neighborhood d hSpacing j).choose

private theorem compactPort_spec (d : Mesh u) (hSpacing : 0 < spacing u) (j : ℕ) :
    IsCompact (compactPort d hSpacing j) ∧
      tsupport (port d j 0) ⊆ _root_.interior (compactPort d hSpacing j) ∧
      compactPort d hSpacing j ⊆ PartnerPorts.portBand d j :=
  (idlePort_compact_neighborhood d hSpacing j).choose_spec

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}
  {Z : Sorted N A i h}

private def selectedPhotoBins (T : Table B) (R : ℝ) (s : Live B) (q : Selection)
    (m : ModeIndex) : Finset Bin :=
  ((T.atKey s).gates.slots.I (T.atKey s).initial).filter
    (fun k => k.1 = m ∧ measures q m (R*mass s.val k.2))

/-- The aperture is the finite union of compact neighborhoods of the selected, enabled ports. -/
def photoAperture (T : Table B) (R : ℝ) (s : Live B) (q : Selection) (m : ModeIndex) : Set ℝ :=
  ⋃ k ∈ selectedPhotoBins T R s q m,
    compactPort (T.atKey s).d (T.atKey s).ports.spacingPositive k.2

private theorem mem_photoAperture {s : Live B} {q : Selection} {m : ModeIndex} {v : ℝ} :
    v ∈ photoAperture T R s q m ↔ ∃ j,
      (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
      measures q m (R*mass s.val j) ∧
      v ∈ compactPort (T.atKey s).d (T.atKey s).ports.spacingPositive j := by
  simp only [photoAperture, mem_iUnion, selectedPhotoBins, Finset.mem_filter]
  constructor
  · rintro ⟨⟨m', j⟩, ⟨hj, rfl, hq⟩, hv⟩
    exact ⟨j, hj, hq, hv⟩
  · rintro ⟨j, hj, hq, hv⟩
    exact ⟨(m,j), ⟨hj, rfl, hq⟩, hv⟩

theorem photoAperture_bands (s : Live B) (q : Selection) (m : ModeIndex) (j : ℕ)
    (hj : (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial)
    (hq : measures q m (R*mass s.val j)) :
    tsupport (port (T.atKey s).d j 0) ⊆ _root_.interior (photoAperture T R s q m) :=
  (compactPort_spec _ _ _).2.1.trans (interior_mono fun _ hv => mem_photoAperture.mpr ⟨j, hj, hq, hv⟩)

theorem photoAperture_mask (s : Live B) (q : Selection) (m : ModeIndex)
    (hPartner : ∀ j, (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
      j ∉ (T.atKey s).ports.lines) :
    IsCompact (photoAperture T R s q m) ∧ photoAperture T R s q m ⊆ Ioi 0 ∧
      (∀ v ∈ photoAperture T R s q m, ∃ j,
        (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
        measures q m (R*mass s.val j) ∧ v ∈ PartnerPorts.portBand (T.atKey s).d j) ∧
      ∀ j, j ∈ (T.atKey s).ports.lines ∨
        (m,j) ∉ (T.atKey s).gates.slots.I (T.atKey s).initial ∨
        ¬measures q m (R*mass s.val j) →
        Disjoint (tsupport (port (T.atKey s).d j 0)) (photoAperture T R s q m) := by
  let P := T.atKey s
  have hSpacing : 0 < spacing s.val := P.ports.spacingPositive
  have hCompact : IsCompact (photoAperture T R s q m) :=
    (selectedPhotoBins T R s q m).isCompact_biUnion fun k _ => (compactPort_spec P.d hSpacing k.2).1
  have hCover (v : ℝ) (hv : v ∈ photoAperture T R s q m) : ∃ j,
      (m,j) ∈ P.gates.slots.I P.initial ∧ measures q m (R*mass s.val j) ∧
        v ∈ PartnerPorts.portBand P.d j := by
    obtain ⟨j, hj, hq, hvj⟩ := mem_photoAperture.mp hv
    exact ⟨j, hj, hq, (compactPort_spec P.d hSpacing j).2.2 hvj⟩
  refine ⟨hCompact, ?_, hCover, ?_⟩
  · intro v hv
    obtain ⟨j, hj, _, hvj⟩ := hCover v hv
    have hjPos : 0 < j := ((P.gates.slots.bands P.initial (m,j)).mp hj).1
    exact idlePortBand_positive P.d hSpacing hjPos hvj
  · intro j hExcluded
    apply Set.disjoint_left.mpr
    intro v hIn hOutside
    obtain ⟨k, hk, hq, hvk⟩ := hCover v hOutside
    have hjk : j ≠ k := by
      intro heq
      subst j
      rcases hExcluded with hp | hi | hm
      · exact hPartner k hk hp
      · exact hi hk
      · exact hm hq
    exact Set.disjoint_left.mp (idlePortBand_disjoint P.d hSpacing hjk)
      (idlePort_tsupport_subset P.d j 0 hIn) hvk

/-- The partner exclusion on every initially enabled bin of the retained reads. -/
def photoPartnerSeparation (Z : Sorted N A i h) : Prop :=
  ∀ s ∈ Z.settings, ∀ m j, (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
    j ∉ (T.atKey s).ports.lines

/-- The installed partner bands lie above the spectral cutoff, so a bound
on every enabled centre certifies partner exclusion. -/
theorem photoPartnerSeparation_of_centres
    (hCentres : ∀ s ∈ Z.settings, ∀ m j, (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
      mass s.val j ≤ PartnerCode.cutoff s.val) : photoPartnerSeparation Z := by
  intro s hs m j hj hp
  let P := T.atKey s
  have hSpacing : 0 < spacing s.val := P.ports.spacingPositive
  have hIn : mass s.val j ∈ PartnerPorts.portBand P.d j := by
    rw [idlePortBand_eq_Ioo P.d hSpacing]
    exact ⟨by linarith only [hSpacing], by linarith only [hSpacing]⟩
  exact (not_lt_of_ge (hCentres s hs m j hj)) (P.crossing.partnerBands j hp hIn)

/-- Reached ordinary-transition separation supplies the same exclusion
when each enabled bin occurs in a positive reached transition. -/
theorem photoPartnerSeparation_of_transitionCoverage
    (hCoverage : ∀ s ∈ Z.settings, ∀ m j, (m,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
      ∃ l ν, PartnerCode.Reached (T.atKey s).gates (T.atKey s).initial l ∧
        0 < transition (T.atKey s).gates l ν ∧ (m,j) ∈ ν.support) :
    photoPartnerSeparation Z := by
  intro s hs m j hj
  obtain ⟨l, ν, hReached, hTrans, hMem⟩ := hCoverage s hs m j hj
  exact ((T.atKey s).crossing.ordinary l hReached ν hTrans (m,j) hMem).2.1

/-- Full selection makes partner exclusion necessary for a canonical Photo:
every selected support enters the aperture, and the mask excludes each
partner line. -/
theorem photoPartnerSeparation_of_photo {G : Smoother} (P : Photo G Z) :
    photoPartnerSeparation Z := by
  intro s hs m j hj hp
  obtain ⟨v, hv⟩ := idlePort_support_nonempty (T.atKey s).d (T.atKey s).ports.spacingPositive j 0
  have hIn := interior_subset (P.bands s hs none m j hj trivial hv)
  exact Set.disjoint_left.mp ((P.mask s hs none m).2.2.2 j (Or.inl hp)) hv hIn

/-- Different time smoothers use the same count projection family and
compact aperture. The installed operator realizes the full quadratic
on this aperture, with the original coherent clock shift. -/
def photoOfCounts (Z : Sorted N A i h)
    (counts : ∀ s : Live B, Counts (T := T) (s := s) (T.atKey s))
    (phase : Smoother → Live B → Selection → ℝ → Op x.H)
    (hPartner : photoPartnerSeparation Z)
    (hPhysical : ∀ G s, s ∈ Z.settings → ∀ q t, quadratic x ⌈R^5⌉₊
      (phForm (B := B) G R (t-openingDate Z s 0) (T.atKey s).d.list (photoAperture T R s q))
      (phase G s q t))
    (G : Smoother) : Photo G Z where
  counts := counts
  phase := phase G
  aperture := photoAperture T R
  bands s _ q m j := photoAperture_bands s q m j
  mask s hs q m := photoAperture_mask s q m (hPartner s hs m)
  physical s hs := hPhysical G s hs

theorem photoOfCounts_counts_eq (Z : Sorted N A i h)
    (counts : ∀ s : Live B, Counts (T := T) (s := s) (T.atKey s))
    (phase : Smoother → Live B → Selection → ℝ → Op x.H)
    (hPartner : photoPartnerSeparation Z)
    (hPhysical : ∀ G s, s ∈ Z.settings → ∀ q t, quadratic x ⌈R^5⌉₊
      (phForm (B := B) G R (t-openingDate Z s 0) (T.atKey s).d.list (photoAperture T R s q))
      (phase G s q t))
    (G G' : Smoother) (s : Live B) :
    (photoOfCounts Z counts phase hPartner hPhysical G).counts s =
      (photoOfCounts Z counts phase hPartner hPhysical G').counts s :=
  rfl

end QG.Scalar.Evaporation
