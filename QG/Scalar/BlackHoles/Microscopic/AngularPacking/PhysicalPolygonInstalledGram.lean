import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate
import QG.Canonical.BlackHoles.BodyPlacement

/-! Support and orthogonality of the original packed polygon read, and
reflection of physical frequency tests under the Fock mate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonInstalledGram

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.BodyPlacement (Supported)
open QG.Canonical.PolygonView (arm)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients Insertion rowMask)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized selectedRealized_wave
  selectedWave_aemeasurable)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowClosure rowClosure_residual_support
  rowMaskCLM rowMaskCLM_ae)
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (SharedArmGram)
open QG.Scalar.Microscopic.PhysicalPolygonMate (ReducingSlots)

/-- A departed arm retains its date. Only resident arms can be shared
by different slots, and they retain their axis. -/
theorem same_arm_distinct_residents {z z' : QG.ScalarModel.BH.IdleLaw.Slot}
    (hne : z ≠ z') (harm : arm z = arm z') :
    ∃ a m m' k k', z = .resident a m k ∧ z' = .resident a m' k' ∧
      (m ≠ m' ∨ k ≠ k') := by
  cases z with
  | resident a m k =>
    cases z' with
    | resident a' m' k' =>
      have ha : a = a' := QG.Canonical.PolygonView.Arm.live.inj harm
      subst a'
      refine ⟨a, m, m', k, k', rfl, rfl, ?_⟩
      by_contra h
      obtain ⟨hm, hk⟩ := not_or.mp h
      exact hne (by rw [not_not.mp hm, not_not.mp hk])
    | departed a' d' => cases harm
  | departed a d =>
    cases z' with
    | resident a' m' k' => cases harm
    | departed a' d' =>
      obtain ⟨ha, hd⟩ := QG.Canonical.PolygonView.Arm.spent.inj harm
      exact (hne (by rw [ha, hd])).elim

section Gram

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)

abbrev ResidualBand := ∀ n, Spins n → Set (PhysicalPolygonRead.Base × Shell n)

/-- Support of each spin coefficient of the actual packed read with respect
to the product of the original base and shell measures. -/
def PackedResidualSupport (z : QG.ScalarModel.BH.IdleLaw.Slot) (G : ResidualBand) : Prop :=
  ∀ u n j, ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G n j →
    (selectedRealized x).F.wave n (D.read z u p.1) p.2 j = 0

/-- A measurable joint band can be checked row by row against the
original physical Fock representative. -/
theorem packedResidualSupport_iff {z : QG.ScalarModel.BH.IdleLaw.Slot} {G : ResidualBand}
    (hG : ∀ n j, MeasurableSet (G n j)) :
    PackedResidualSupport D z G ↔
      ∀ u, ∀ᵐ q ∂polygonMeasure P.frame.μ,
        Supported x (D.read z u q) (fun n k j => (q, k) ∈ G n j) := by
  constructor
  · intro h u
    have hsections (n : ℕ) (j : Spins n) := Measure.ae_ae_of_ae_prod (h u n j)
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hsections n))] with q hq
    intro n
    filter_upwards [ae_all_iff.mpr (hq n), selectedRealized_wave x n (D.read z u q)]
      with k hk hw j hn
    by_contra hmem
    exact hn ((congrFun hw j).symm.trans (hk j hmem))
  · intro h u n j
    let g (p : PhysicalPolygonRead.Base × Shell n) :=
      (selectedRealized x).F.wave n (D.read z u p.1) p.2 j
    have hg : AEMeasurable g ((polygonMeasure P.frame.μ).prod volume) :=
      selectedWave_aemeasurable x.F (Lp.memLp (D.read z u)) n j
    have hm : MeasurableSet {p | p ∉ G n j → hg.mk g p = 0} := by
      convert (hG n j).union
        (measurableSet_eq_fun hg.measurable_mk (measurable_const (a := (0 : ℂ)))) using 1
      ext p
      by_cases hp : p ∈ G n j <;> simp [hp]
    have he : ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G n j → hg.mk g p = 0 := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      filter_upwards [h u, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with q hq hqg
      filter_upwards [hq n, hqg, selectedRealized_wave x n (D.read z u q)]
        with k hk hgk hkw hmem
      rw [← hgk]
      exact (congrFun hkw j).trans (not_not.mp (fun hn => hmem (hk j hn)))
    filter_upwards [he, hg.ae_eq_mk] with p hp hpg hmem
    exact hpg.trans (hp hmem)

/-- The actual coefficient Gram after independent measurable charge cuts. -/
def MaskedReadGram (z z' : QG.ScalarModel.BH.IdleLaw.Slot) : Prop :=
  ∀ (S T : Set Four) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (u : (D.space z).E) (v : (D.space z').E),
    ⟪rowMaskCLM hS (D.read z u), rowMaskCLM hT (D.read z' v)⟫_ℂ = 0

private theorem inner_eq_zero_of_wave_products {u v : x.H.E}
    (h : ∀ n, ∀ᵐ k ∂volume, ∀ j,
      x.F.wave n u k j = 0 ∨ x.F.wave n v k j = 0) :
    ⟪u, v⟫_ℂ = 0 := by
  have hzero (n : ℕ) : sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [h n] with k hk
    exact Finset.sum_eq_zero fun j _ => (hk j).elim (fun hj => by simp [hj])
      (fun hj => by simp [hj])
  have hsum : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
  exact (x.F.inner u v).unique (hsum.congr_fun fun n => hzero n)

private theorem pointwise_inner_eq_zero {v w : Coefficients P} {G H : ResidualBand}
    (hv : ∀ n j, ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G n j →
      (selectedRealized x).F.wave n (v p.1) p.2 j = 0)
    (hw : ∀ n j, ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ H n j →
      (selectedRealized x).F.wave n (w p.1) p.2 j = 0)
    (hdisj : ∀ n j, Disjoint (G n j) (H n j)) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪v q, w q⟫_ℂ = 0 := by
  have h (n : ℕ) (j : Spins n) : ∀ᵐ q ∂polygonMeasure P.frame.μ, ∀ᵐ k ∂volume,
      (selectedRealized x).F.wave n (v q) k j = 0 ∨
      (selectedRealized x).F.wave n (w q) k j = 0 := by
    apply Measure.ae_ae_of_ae_prod (p := fun p : PhysicalPolygonRead.Base × Shell n =>
      (selectedRealized x).F.wave n (v p.1) p.2 j = 0 ∨
        (selectedRealized x).F.wave n (w p.1) p.2 j = 0)
    filter_upwards [hv n j, hw n j] with p hp hq
    by_cases hG : p ∈ G n j
    · exact Or.inr (hq (fun hH => (Set.disjoint_left.mp (hdisj n j)) hG hH))
    · exact Or.inl (hp hG)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (h n))] with q hq
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [ae_all_iff.mpr (hq n), selectedRealized_wave x n (v q),
    selectedRealized_wave x n (w q)] with k hk hkv hkw j
  simpa only [hkv, hkw] using hk j

/-- The measurable residual bands also separate the closed row spaces
generated by all measurable cuts of the respective packed reads. -/
theorem rowClosure_inner_eq_zero_of_disjoint {z z' : QG.ScalarModel.BH.IdleLaw.Slot} {G H : ResidualBand}
    (hG : ∀ n j, MeasurableSet (G n j)) (hH : ∀ n j, MeasurableSet (H n j))
    (hReadG : PackedResidualSupport D z G) (hReadH : PackedResidualSupport D z' H)
    (hdisj : ∀ n j, Disjoint (G n j) (H n j))
    {v w : Coefficients P} (hv : v ∈ rowClosure D z) (hw : w ∈ rowClosure D z') :
    ⟪v, w⟫_ℂ = 0 := by
  rw [L2.inner_def]
  exact integral_eq_zero_of_ae (pointwise_inner_eq_zero
    (fun n j => rowClosure_residual_support D z n j (hG n j) (fun u => hReadG u n j) hv)
    (fun n j => rowClosure_residual_support D z' n j (hH n j) (fun u => hReadH u n j) hw)
    hdisj)

/-- Disjoint residual bands separate the actual reads after arbitrary cuts. -/
theorem maskedReadGram_of_disjoint {z z' : QG.ScalarModel.BH.IdleLaw.Slot} {G H : ResidualBand}
    (hReadG : PackedResidualSupport D z G) (hReadH : PackedResidualSupport D z' H)
    (hdisj : ∀ n j, Disjoint (G n j) (H n j)) :
    MaskedReadGram D z z' := by
  intro S T hS hT u v
  have h := pointwise_inner_eq_zero (hReadG u) (hReadH v) hdisj
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h, rowMaskCLM_ae hS (D.read z u), rowMaskCLM_ae hT (D.read z' v)] with q hq hu hv
  rw [hu, hv]
  by_cases hs : PhysicalPolygonRead.baseCharge q ∈ S <;>
    by_cases ht : PhysicalPolygonRead.baseCharge q ∈ T <;> simp [rowMask, hs, ht, hq]

/-- Bands can be shared across all labels of a level. Pairs of levels
without a separating band can use their exact masked read Gram. -/
theorem sharedArmGram_of_residentBands (G : Fin 2 → ℕ → ResidualBand)
    (hRead : ∀ a m k, PackedResidualSupport D (.resident a m k) (G a m))
    (hPairs : ∀ (a : Fin 2) (m m' k k' : ℕ), m ≠ m' ∨ k ≠ k' →
      (∀ n j, Disjoint (G a m n j) (G a m' n j)) ∨
      MaskedReadGram D (.resident a m k) (.resident a m' k')) :
    SharedArmGram D := by
  intro z z' hne harm
  obtain ⟨a, m, m', k, k', rfl, rfl, hdistinct⟩ := same_arm_distinct_residents hne harm
  rcases hPairs a m m' k k' hdistinct with hdisj | hgram
  · exact maskedReadGram_of_disjoint D (hRead a m k) (hRead a m' k') hdisj
  · exact hgram

/-- If the installed bands separate all distinct levels, the only
additional Gram is between distinct labels at the same level. -/
theorem sharedArmGram_of_levelBands (G : Fin 2 → ℕ → ResidualBand)
    (hRead : ∀ a m k, PackedResidualSupport D (.resident a m k) (G a m))
    (hLevels : ∀ (a : Fin 2) (m m' : ℕ), m ≠ m' →
      ∀ n j, Disjoint (G a m n j) (G a m' n j))
    (hLabels : ∀ (a : Fin 2) (m k k' : ℕ), k ≠ k' →
      MaskedReadGram D (.resident a m k) (.resident a m k')) :
    SharedArmGram D := by
  apply sharedArmGram_of_residentBands D G hRead
  intro a m m' k k' h
  by_cases hm : m = m'
  · subst m'
    exact Or.inr (hLabels a m k k' (h.resolve_left (fun hne => hne rfl)))
  · exact Or.inl (hLevels a m m' hm)

end Gram

section Spectral

variable {c : Constants} {x : Realized c}

/-- A shell cut specified by the physical frequencies of all its legs. -/
def frequencyBand (c : Constants) {n : ℕ} (A : Set (Fin n → ℝ)) : Set (Shell n) :=
  (fun k j => frequency c (k j)) ⁻¹' A

theorem measurableSet_frequencyBand {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) : MeasurableSet (frequencyBand c A) := by
  apply hA.preimage
  apply Measurable.of_eval
  intro j
  have hfreq : Measurable (frequency c) := by unfold frequency; fun_prop
  exact hfreq.comp (measurable_pi_apply j)

theorem disjoint_frequencyBand {n : ℕ} {A A' : Set (Fin n → ℝ)} (h : Disjoint A A') :
    Disjoint (frequencyBand c A) (frequencyBand c A') :=
  h.preimage _

theorem neg_mem_frequencyBand {n : ℕ} (A : Set (Fin n → ℝ)) (k : Shell n) :
    -k ∈ frequencyBand c A ↔ k ∈ frequencyBand c A := by
  have he : (fun j => frequency c ((-k) j)) = fun j => frequency c (k j) := by
    funext j
    simp [frequency]
  change ((fun j => frequency c ((-k) j)) ∈ A) ↔ ((fun j => frequency c (k j)) ∈ A)
  rw [he]

/-- A physical Fock support test preserved by momentum reversal remains
valid for the actual mate. -/
theorem supported_mate {v : x.H.E} {T : ∀ n, Shell n → Spins n → Prop}
    (hT : ∀ n k j, T n (-k) j → T n k j) (hv : Supported x v T) :
    Supported x (mate x v) T := by
  intro n
  have hneg : MeasurePreserving (fun k : Shell n => -k) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    hneg.quasiMeasurePreserving.ae (hv n)] with k hm hk j hn
  apply hT n k j (hk j ?_)
  intro hz
  exact hn (by simp [mate, hm, QG.Boson.mateSector, hz])

/-- The ambient physical space satisfying the radial cut is mate-invariant. -/
theorem frequencySupport_mate {v : x.H.E} (A : ∀ n, Spins n → Set (Fin n → ℝ))
    (hv : Supported x v (fun n k j => k ∈ frequencyBand c (A n j))) :
    Supported x (mate x v) (fun n k j => k ∈ frequencyBand c (A n j)) :=
  supported_mate (fun n k j => (neg_mem_frequencyBand (A n j) k).mp) hv

variable {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)

/-- A spectral characterization of the actual installed ranges transfers
spectral mate invariance to the packed slot projections. -/
theorem reducingSlots_of_frequencyRanges (A : QG.ScalarModel.BH.IdleLaw.Slot → ∀ n, Spins n → Set (Fin n → ℝ))
    (hRange : ∀ z, range (D.slotInsertion z) =
      {v | Supported x v (fun n k j => k ∈ frequencyBand c (A z n j))}) :
    ReducingSlots D := by
  intro z
  rw [hRange z]
  exact fun _ hv => frequencySupport_mate (A z) hv

end Spectral

end QG.Scalar.Microscopic.PhysicalPolygonInstalledGram
