import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! The original ordered incident synthesis and physical charge cuts. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictIncidentGram

open QG.Canonical.BH.IdleLaw (Opening Feed Bodies)
open PhysicalStrictSectionGram (timedWordProjection)
open private norm_sum_sq_of_orthogonal projection_apply_norm_le from
  QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

private theorem weighted_norm_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : ι → E) (z : ι → ℂ) (h : ∀ j k, j ≠ k → ⟪u j, u k⟫_ℂ = 0) :
    ‖∑ j, z j • u j‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 * ‖u j‖ ^ 2 := by
  rw [norm_sum_sq_of_orthogonal (fun j => z j • u j) (fun j k hjk => by
    simp only [inner_smul_left, inner_smul_right, h j k hjk, mul_zero])]
  simp only [norm_smul, mul_pow]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  (P : Opening B s) {b : Radius} {p : Body.Calibration b}

local notation "Axes" => fun m => Fin (dimension P.d m)

/-- At a fixed original level and legal partner label, the body transport
preserves the coherent incident norm with independent input on each axis. -/
theorem transport_incident_norm_sq (m : ℕ) (l : Option P.partnerFrame.Index)
    (hl : QG.Canonical.PartnerWalk.legal s m l) (v : Axes m → x.H.E) (z : Axes m → ℂ) :
    ‖∑ j, z j • P.transport.body m j l (v j)‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 * ‖v j‖ ^ 2 := by
  rw [weighted_norm_sum_sq _ z]
  · simp only [P.transport.isometry m _ l hl]
  · intro j k hne
    apply P.transport.separate m m j k l l
    intro he
    exact hne (Fin.ext (congrArg (fun a : ℕ × ℕ × Option P.partnerFrame.Index => a.2.1) he))

/-- The feed's original ordered body axes have the unit synthesis
constant at every level. -/
theorem body_axis_incident_norm_sq (G : Feed p P) (m : ℕ) (z : Axes m → ℂ) :
    ‖∑ j, z j • G.bodies.axis m j‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
  have hdiag (j : Axes m) : ‖G.bodies.axis m j‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), G.bodies.basis m m j j]
    simp
  rw [weighted_norm_sum_sq _ z]
  · simp only [hdiag, mul_one]
  · intro j k hne
    rw [G.bodies.basis m m j k, ite_eq_right]
    intro he
    exact hne (Fin.ext (congrArg Prod.snd he))

/-- The original resident feed placement has norm at most one on
every allowed partner label. Invalid labels give the zero map. -/
theorem resident_place_norm_le (G : Feed p P) (a : Fin 2) {m : ℕ}
    (hm : 0 < m) (j : Axes m) (l : Option P.partnerFrame.Index) :
    ‖G.place (.resident a m j.val) l‖ ≤ 1 := by
  by_cases hl : QG.Canonical.PartnerWalk.legal s m l
  · cases l with
    | none => simpa [Feed.place, Slot.amount, hl] using (G.level (.resident a m j.val)).2.1
    | some l =>
      exact (by simpa [Feed.place, Slot.amount, hl] using
        ((G.high a m j hm hl).2 l).1)
  · simp [Feed.place, Slot.amount, hl]

private theorem contractive_apply_norm_le {E K : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup K] [NormedSpace ℂ E] [NormedSpace ℂ K]
    (A : E →L[ℂ] K) (hA : ‖A‖ ≤ 1) (v : E) : ‖A v‖ ≤ ‖v‖ :=
  (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

private theorem fieldCharge_apply_norm_le {S : Set Four} (hS : MeasurableSet S) (v : x.H.E) :
    ‖x.F.charge.P S v‖ ≤ ‖v‖ :=
  projection_apply_norm_le _ ⟨x.F.charge.symm _ hS, by
    rw [← x.F.charge.inter _ _ hS hS, Set.inter_self]⟩ v

/-- A common contractive physical read of the exact transport synthesis
pays the incident bound through the actual charge and word projections. -/
theorem projected_transport_incident_le
    (m : ℕ) (l : Option P.partnerFrame.Index) (hl : QG.Canonical.PartnerWalk.legal s m l)
    (v : Axes m → x.H.E) (z : Axes m → ℂ) {M : ℝ}
    (hv : ∀ j, ‖v j‖ ^ 2 ≤ M)
    (read : P.transport.K.E →L[ℂ] x.H.E) (hread : ‖read‖ ≤ 1)
    {charge : Set Four} (hcharge : MeasurableSet charge)
    (H : Harmonics) (hs : 0 < spacing s) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word) :
    ‖∑ j, z j • timedWordProjection (d := P.d) x H hs test words
      (x.F.charge.P charge (read (P.transport.body m j l (v j))))‖ ^ 2 ≤
      M * ∑ j, ‖z j‖ ^ 2 := by
  let W := timedWordProjection (d := P.d) x H hs test words
  let y := ∑ j, z j • P.transport.body m j l (v j)
  have hW : Body.project W := QG.Scalar.Evaporation.slotNumberProjection_project x H P.d hs _ _
  have hnorm : ‖W (x.F.charge.P charge (read y))‖ ≤ ‖y‖ :=
    (projection_apply_norm_le W hW _).trans ((fieldCharge_apply_norm_le hcharge _).trans
      (contractive_apply_norm_le read hread y))
  calc
    _ = ‖W (x.F.charge.P charge (read y))‖ ^ 2 := by simp only [y, W, map_sum, map_smul]
    _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ∑ j, ‖z j‖ ^ 2 * ‖v j‖ ^ 2 := transport_incident_norm_sq P m l hl v z
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hv j) (sq_nonneg _)

open PhysicalPolygonRead (Insertion Embedding OrderedCoordinates jointCut rowMask)
open PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open PhysicalPolygonEmbeddingAssembly (SharedArmGram)

private theorem resident_slot_injective (a : Fin 2) (m : ℕ) :
    Function.Injective (fun j : Axes m => Slot.resident a m j.val) := by
  intro j k h
  exact Fin.ext (Slot.resident.inj h).2.2

/-- The same-arm Gram on the original masked reads diagonalizes the coherent
resident synthesis over distinct original body axes on a fixed arm. -/
theorem masked_resident_incident_norm_sq (I : Insertion P) (hGram : SharedArmGram I)
    (a : Fin 2) (m : ℕ) (u : ∀ j : Axes m, (I.space (.resident a m j.val)).E)
    {S : Set Four} (hS : MeasurableSet S) (z : Axes m → ℂ) :
    ‖∑ j, z j • rowMaskCLM hS (I.read (.resident a m j.val) (u j))‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 * ‖rowMaskCLM hS (I.read (.resident a m j.val) (u j))‖ ^ 2 := by
  apply weighted_norm_sum_sq
  intro j k hjk
  exact hGram _ _ ((resident_slot_injective P a m).ne hjk) rfl S S hS hS (u j) (u k)

/-- For the physical ordered embedding, the charge cut of each packed
resident axis is the cut row in that very slot. The surviving diagonal
norms are the original masked coefficient norms. -/
theorem charged_resident_incident_norm_sq (I : Insertion P) (E : Embedding I)
    (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    (a : Fin 2) (m : ℕ) (u : ∀ j : Axes m, (I.space (.resident a m j.val)).E)
    {S : Set Four} (hS : MeasurableSet S) (z : Axes m → ℂ) :
    ‖∑ j, z j • jointCut (s := s) hS (I.slotInsertion (.resident a m j.val) (u j))‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 * ‖rowMaskCLM hS (I.read (.resident a m j.val) (u j))‖ ^ 2 := by
  let slot (j : Axes m) := Slot.resident a m j.val
  choose v hv using fun j => E.rowCut (slot j) (E.includePacked (slot j) (u j)) S hS
  have hcut (j : Axes m) :
      jointCut (s := s) hS (I.slotInsertion (slot j) (u j)) = E.put (slot j) (v j) := by
    rw [← E.packedPut]
    exact E.put_rowCut C hS (slot j) _ _ (hv j)
  have hview (j : Axes m) : E.read (slot j) (v j) = rowMaskCLM hS (I.read (slot j) (u j)) := by
    apply Lp.ext
    have h := hv j
    rw [E.packedRead] at h
    exact h.trans (rowMaskCLM_ae hS _).symm
  have hnorm (j : Axes m) :
      ‖E.put (slot j) (v j)‖ = ‖rowMaskCLM hS (I.read (slot j) (u j))‖ := by
    rw [(E.put (slot j)).norm_map, ← (E.read (slot j)).norm_map, hview]
  have horth (j k : Axes m) (hne : j ≠ k) : ⟪E.put (slot j) (v j), E.put (slot k) (v k)⟫_ℂ = 0 :=
    E.apart _ _ ((resident_slot_injective P a m).ne hne) _ _
  change ‖∑ j, z j • jointCut (s := s) hS (I.slotInsertion (slot j) (u j))‖ ^ 2 =
    ∑ j, ‖z j‖ ^ 2 * ‖rowMaskCLM hS (I.read (slot j) (u j))‖ ^ 2
  simp_rw [hcut]
  rw [weighted_norm_sum_sq _ z horth]
  exact Finset.sum_congr rfl fun j _ => by rw [hnorm j]

private theorem rowMask_apply_norm_le {S : Set Four} (hS : MeasurableSet S)
    (u : PhysicalPolygonRead.Coefficients P) :
    ‖rowMaskCLM hS u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [rowMaskCLM_ae hS u] with q hq
  rw [hq, rowMask]
  split_ifs <;> simp

/-- The physical timed-word projection after the joint charge cut is
paid by a single bound on the masked incident diagonals. -/
theorem projected_resident_incident_le (I : Insertion P) (E : Embedding I)
    (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    (a : Fin 2) (m : ℕ) (u : ∀ j : Axes m, (I.space (.resident a m j.val)).E)
    {S : Set Four} (hS : MeasurableSet S) (z : Axes m → ℂ) {M : ℝ}
    (hdiag : ∀ j, ‖rowMaskCLM hS (I.read (.resident a m j.val) (u j))‖ ^ 2 ≤ M)
    (H : Harmonics) (hs : 0 < spacing s) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word) :
    ‖∑ j, z j • timedWordProjection (d := P.d) x H hs test words
      (jointCut (s := s) hS (I.slotInsertion (.resident a m j.val) (u j)))‖ ^ 2 ≤
      M * ∑ j, ‖z j‖ ^ 2 := by
  let W := timedWordProjection (d := P.d) x H hs test words
  let y := ∑ j, z j • jointCut (s := s) hS (I.slotInsertion (.resident a m j.val) (u j))
  have hW : Body.project W := QG.Scalar.Evaporation.slotNumberProjection_project x H P.d hs _ _
  calc
    _ = ‖W y‖ ^ 2 := by simp only [W, y, map_sum, map_smul]
    _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (projection_apply_norm_le W hW y) 2
    _ = ∑ j, ‖z j‖ ^ 2 * ‖rowMaskCLM hS (I.read (.resident a m j.val) (u j))‖ ^ 2 :=
      charged_resident_incident_norm_sq P I E C a m u hS z
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hdiag j) (sq_nonneg _)

/-- If the packed resident diagonal is the original feed placement
followed by a contraction, its input norm pays the masked diagonal. -/
theorem resident_masked_diagonal_le_of_feed
    (G : Feed p P) (I : Insertion P) (a : Fin 2) {m : ℕ} (hm : 0 < m)
    (j : Axes m) (l : Option P.partnerFrame.Index)
    (u : (I.space (.resident a m j.val)).E) (v : x.H.E)
    (finish : Op x.H) (hfinish : ‖finish‖ ≤ 1)
    (hinstalled : I.slotInsertion (.resident a m j.val) u =
      finish (G.place (.resident a m j.val) l v))
    {S : Set Four} (hS : MeasurableSet S) :
    ‖rowMaskCLM hS (I.read (.resident a m j.val) u)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (rowMask_apply_norm_le P hS _).trans ?_
  rw [(I.read _).norm_map, ← (I.slotInsertion _).norm_map, hinstalled]
  exact (contractive_apply_norm_le finish hfinish _).trans
    (contractive_apply_norm_le _ (resident_place_norm_le P G a hm j l) v)

section Stationary

open PhysicalOrderedCoefficientMap (orderedCoefficientMap)

variable {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
  (U : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "Base" => PhysicalStationaryOpening.opening D q l U
local notation "Basis" => fun m => Fin (dimension (Opening.d Base) m)

/-- Uniform finite squared cost for both resident arms and all the
original body axes at the chosen entrance level. -/
def orderedResidentCost (G : Feed p Base) (m : ℕ) : ℝ :=
  ((Finset.univ.sup (fun v : Fin 2 × Basis m =>
    ‖orderedCoefficientMap D q l U G (.resident v.1 m v.2.val)‖₊) : NNReal) : ℝ) ^ 2

/-- The literal canonical ordered coefficient map supplies the resident
diagonal allowance once the installed read identifies the source axis. -/
theorem ordered_resident_masked_diagonal_le
    (G : Feed p Base) (I : Insertion Base) (a : Fin 2) (m : ℕ) (j : Basis m)
    (u : (I.space (.resident a m j.val)).E)
    (hread : I.read (.resident a m j.val) u =
      orderedCoefficientMap D q l U G (.resident a m j.val) (G.bodies.axis m j))
    {S : Set Four} (hS : MeasurableSet S) :
    ‖rowMaskCLM hS (I.read (.resident a m j.val) u)‖ ^ 2 ≤ orderedResidentCost D q l U G m := by
  let A := orderedCoefficientMap D q l U G (.resident a m j.val)
  have hunit : ‖G.bodies.axis m j‖ = 1 := by
    have he : ‖G.bodies.axis m j‖ ^ 2 = 1 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), G.bodies.basis m m j j]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)
  have hA : ‖A‖ ≤
      ((Finset.univ.sup (fun v : Fin 2 × Basis m =>
        ‖orderedCoefficientMap D q l U G (.resident v.1 m v.2.val)‖₊) : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun v : Fin 2 × Basis m => ‖orderedCoefficientMap D q l U G (.resident v.1 m v.2.val)‖₊)
      (Finset.mem_univ (a, j)))
  rw [orderedResidentCost]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [hread]
  refine (rowMask_apply_norm_le Base hS _).trans ?_
  calc
    _ ≤ ‖A‖ * ‖G.bodies.axis m j‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [hunit, mul_one]
    _ ≤ _ := hA

/-- The identified packed resident axis read gives the same finite
ordered allowance after the physical charge and timed-word projections. -/
theorem projected_resident_incident_le_of_ordered_read
    (G : Feed p Base) (I : Insertion Base) (E : Embedding I)
    (C : OrderedCoordinates (c := c) (x := x) (Base).polygonChart)
    (a : Fin 2) (m : ℕ) (u : ∀ j : Basis m, (I.space (.resident a m j.val)).E)
    (hread : ∀ j, I.read (.resident a m j.val) (u j) =
      orderedCoefficientMap D q l U G (.resident a m j.val) (G.bodies.axis m j))
    {S : Set Four} (hS : MeasurableSet S) (z : Basis m → ℂ)
    (H : Harmonics) (hs : 0 < spacing l.val.val) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word) :
    ‖∑ j, z j • timedWordProjection (d := (Base).d) x H hs test words
      (jointCut (s := l.val.val) hS (I.slotInsertion (.resident a m j.val) (u j)))‖ ^ 2 ≤
      orderedResidentCost D q l U G m * ∑ j, ‖z j‖ ^ 2 :=
  projected_resident_incident_le Base I E C a m u hS z
    (fun j => ordered_resident_masked_diagonal_le D q l U G I a m j (u j) (hread j) hS)
    H hs test words

end Stationary

end QG.Scalar.Microscopic.PhysicalStrictIncidentGram
