import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalWalk

/-! The physical slot support and positive-level return reads supplying the
strong augmented exit. -/

noncomputable section

open Filter MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Witness
open scoped Classical Topology InnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private partnerGroundIndex partnerGround_unique partnerCoord partnerLevelProjection_apply
  partnerLevelMatrix_same partnerLevelMatrix_other from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open private partnerSlotTotal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private slotProjection slotProjection_fixed slotProjection_columns visitSlotSpace_mono
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private slotWord_index_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

variable {c : Constants} {s : IdleLaw.Setting} {F : Barrier}
variable (x : Realized c) (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s) (g : Gates F d)
variable (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0))
variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

private abbrev Y := physicalWalk x H d hs g decay
private abbrev Body := partnerBodyHilbert x d D
private abbrev Slot := (Y x H d hs g decay).slot
private abbrev Contact (M : PartnerContactMatrix d D) :=
  partnerContactUnitary (Y x H d hs g decay) M

private abbrev slotVac : PartnerWalk.Occupation := PartnerWalk.vacuumWord

private abbrev vacIndex (i : PartnerBodyIndex d D) : PartnerSlotIndex d D := (i, slotVac)

private theorem slotColumn_apply (j : PartnerSlotIndex d D)
    (v : (Slot x H d hs g decay).rem.E) (i : PartnerBodyIndex d D) :
    partnerSlotColumn (Y x H d hs g decay) j v i =
      lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j.1
        ((Slot x H d hs g decay).V j.2 v) i := rfl

private abbrev bodySlotProjection (p : ℤ → Prop) : Op (Body x d D) :=
  amplify (PartnerBodyIndex d D) (slotProjection x H d p)

private theorem bodySlotProjection_fixed (p : ℤ → Prop) (v : (Body x d D).E) :
    bodySlotProjection x H d D p v = v ↔ v ∈ partnerSlotSupport x d D H p := by
  constructor
  · intro h i
    exact (slotProjection_fixed x H d p _).mp (congrArg (fun w : (Body x d D).E => w i) h)
  · intro h
    exact lp.ext (funext fun i => (slotProjection_fixed x H d p _).mpr (h i))

private theorem bodySlotProjection_column (p : ℤ → Prop) (j : PartnerSlotIndex d D)
    (v u : (Slot x H d hs g decay).rem.E)
    (h : slotProjection x H d p ((Slot x H d hs g decay).V j.2 v) =
      (Slot x H d hs g decay).V j.2 u) :
    bodySlotProjection x H d D p (partnerSlotColumn (Y x H d hs g decay) j v) =
      partnerSlotColumn (Y x H d hs g decay) j u := by
  apply lp.ext
  funext i
  change slotProjection x H d p (partnerSlotColumn (Y x H d hs g decay) j v i) =
    partnerSlotColumn (Y x H d hs g decay) j u i
  rw [slotColumn_apply, slotColumn_apply]
  by_cases hi : i = j.1
  · subst i
    simpa only [lp.single_apply_self] using h
  · rw [lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi, map_zero]

/-- The lifted contact commutes with every physical slot restriction that
keeps slot zero. The original spectator projection is the same on every
legal address. -/
theorem partnerExitContact_support (M : PartnerContactMatrix d D) (p : ℤ → Prop) (hp : p 0)
    (v : (Body x d D).E) (hv : v ∈ partnerSlotSupport x d D H p) :
    Contact x H d hs g decay D M v ∈ partnerSlotSupport x d D H p := by
  let Q := bodySlotProjection x H d D p
  let C := Contact x H d hs g decay D M
  let W := Y x H d hs g decay
  have he : Q.comp (unitaryOp C) = (unitaryOp C).comp Q := by
    apply onTotal (partnerSlotTotal (D := D) W)
    rintro ⟨i, u⟩
    obtain ⟨u', hu⟩ := slotProjection_columns x H d hs p hp u
    change Q (C (partnerSlotColumn W i u)) = C (Q (partnerSlotColumn W i u))
    rw [bodySlotProjection_column x H d hs g decay D p i u u' (hu i.2)]
    apply ((Q.hasSum (partnerContactUnitary_column W M i u)).congr_fun
      (fun j => ?_)).unique (partnerContactUnitary_column W M i u')
    rw [map_smul, bodySlotProjection_column x H d hs g decay D p j u u' (hu j.2)]
  apply (bodySlotProjection_fixed x H d D p (C v)).mp
  change Q (C v) = C v
  rw [show Q (C v) = C (Q v) from DFunLike.congr_fun he v,
    (bodySlotProjection_fixed x H d D p v).mpr hv]

include hs in
private theorem levelPrice_strictMono : StrictMono (PartnerWalk.levelPrice d) := by
  intro l m hl
  have hmass : IdleLaw.mass s l < IdleLaw.mass s m := by
    unfold IdleLaw.mass
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) hs
  unfold PartnerWalk.levelPrice
  apply add_lt_add_of_lt_of_le hmass
  split
  · rename_i hp
    rw [ite_eq_left (hp.trans hmass)]
  · split
    · exact le_of_lt d.allowed.2.2.2.2.2.2.2.2.1
    · exact le_rfl

private theorem address_vacPrice (i : PartnerBodyIndex d D) :
    (partnerSlotAddress (vacIndex d D i)).price = PartnerWalk.levelPrice d i.1 := by
  simp [PartnerWalk.Address.price, partnerSlotAddress, vacIndex, slotVac, PartnerWalk.vacuumWord,
    IdleLaw.index, IdleLaw.mass]

include hs in
private theorem address_price_ge (i : PartnerSlotIndex d D) :
    PartnerWalk.levelPrice d i.1.1 ≤ (partnerSlotAddress i).price := by
  change _ ≤ _ + IdleLaw.mass s (index i.2.val)
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le)

include hs in
private theorem address_price_eq_vac (i : PartnerSlotIndex d D)
    (h : (partnerSlotAddress i).price = PartnerWalk.levelPrice d i.1.1) :
    i.2 = slotVac := by
  by_contra hn
  have hp : 0 < IdleLaw.mass s (index i.2.val) := by
    exact mul_pos (Nat.cast_pos.mpr (slotWord_index_pos hn)) hs
  change PartnerWalk.levelPrice d i.1.1 + IdleLaw.mass s (index i.2.val) = PartnerWalk.levelPrice d i.1.1 at h
  linarith only [h,hp]

include hs in
private theorem chargedVacuum_target (M : PartnerContactMatrix d D) (i : PartnerSlotIndex d D)
    (j : PartnerBodyIndex d D)
    (h : M.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) ≠ 0) :
    i.1.1 ≤ j.1 ∧ (i.1.1 = j.1 → i.2 = slotVac) := by
  have he := M.charge _ _ h
  rw [address_vacPrice] at he
  have hb := address_price_ge d hs D i
  rw [he] at hb
  refine ⟨(levelPrice_strictMono d hs).le_iff_le.mp hb, fun eq => ?_⟩
  exact address_price_eq_vac d hs D i (he.trans (congrArg (PartnerWalk.levelPrice d) eq.symm))

private abbrev groundVac : PartnerSlotIndex d D := vacIndex d D (partnerGroundIndex d D)

/-- Charge excludes all off-diagonal ground vacuum outputs. The only
ground column input required from the installed matrix is its unit diagonal. -/
theorem partnerExitContact_empty (M : PartnerContactMatrix d D)
    (hground : M.entry (partnerSlotAddress (groundVac d D)) (partnerSlotAddress (groundVac d D)) = 1)
    (w : x.H.E) (hw : w ∈ visitSlotSpace x H d (· ≠ 0)) :
    Contact x H d hs g decay D M (partnerEmpty x d D w) = partnerEmpty x d D w := by
  change w ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hw
  rw [← visitSlotSpace_vacuum x H d hs] at hw
  obtain ⟨w, rfl⟩ := hw
  let j := groundVac d D
  let W := Y x H d hs g decay
  let u : W.slot.rem.E := w
  change partnerContactUnitary W M (partnerSlotColumn W j u) = partnerSlotColumn W j u
  apply (partnerContactUnitary_column W M j u).unique
  refine (hasSum_ite_eq j (partnerSlotColumn W j u)).congr_fun ?_
  intro i
  by_cases he : i = j
  · subst i
    rw [ite_eq_left rfl, hground, one_smul]
  · rw [ite_eq_right he]
    have hz : M.entry (partnerSlotAddress i) (partnerSlotAddress j) = 0 := by
      by_contra hn
      have h := chargedVacuum_target d hs D M i (partnerGroundIndex d D) hn
      have hi : i.1.1 = 0 := Nat.eq_zero_of_le_zero h.1
      exact he (Prod.ext (partnerGround_unique d D i.1 hi) (h.2 hi))
    rw [hz, zero_smul]

private theorem coord_vacuumColumn (M : PartnerContactMatrix d D)
    (i j : PartnerBodyIndex d D) (hle : j.1 ≤ i.1)
    (u : (Slot x H d hs g decay).rem.E) :
    Contact x H d hs g decay D M (partnerSlotColumn (Y x H d hs g decay) (vacIndex d D j) u) i =
      M.entry (partnerSlotAddress (vacIndex d D i)) (partnerSlotAddress (vacIndex d D j)) •
        ((Slot x H d hs g decay).V slotVac u) := by
  let W := Y x H d hs g decay
  let a := M.entry (partnerSlotAddress (vacIndex d D i)) (partnerSlotAddress (vacIndex d D j))
  have h := (partnerCoord x d D i).hasSum (partnerContactUnitary_column W M (vacIndex d D j) u)
  change partnerCoord x d D i (partnerContactUnitary W M (partnerSlotColumn W (vacIndex d D j) u)) =
    a • ((Slot x H d hs g decay).V slotVac u)
  apply h.unique
  refine (hasSum_ite_eq (vacIndex d D i) (a • ((Slot x H d hs g decay).V slotVac u))).congr_fun ?_
  intro k
  by_cases hk : k = vacIndex d D i
  · subst k
    rw [ite_eq_left rfl, map_smul]
    change a • partnerSlotColumn W (vacIndex d D i) u i = a • ((Slot x H d hs g decay).V slotVac u)
    rw [slotColumn_apply, lp.single_apply_self]
  · rw [ite_eq_right hk, map_smul]
    change M.entry (partnerSlotAddress k) (partnerSlotAddress (vacIndex d D j)) •
      partnerSlotColumn W k u i = 0
    by_cases hi : i = k.1
    · have hz : M.entry (partnerSlotAddress k) (partnerSlotAddress (vacIndex d D j)) = 0 := by
        by_contra hn
        have ht := chargedVacuum_target d hs D M k j hn
        have he : k.1.1 = j.1 := le_antisymm ht.1 (hi ▸ hle)
        exact hk (Prod.ext hi.symm (ht.2 he))
      rw [hz, zero_smul]
    · rw [slotColumn_apply, lp.single_apply_ne _ _ _ hi, smul_zero]

private theorem projected_vacuum_columns (m : ℕ) (v : (Body x d D).E)
    (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) :
    ∃ u : PartnerLevelRows d D m → (Slot x H d hs g decay).rem.E,
      (∀ j, (Slot x H d hs g decay).V slotVac (u j) = v ⟨m,j⟩) ∧
      partnerLevelProjection x d D m v = ∑ j : PartnerLevelRows d D m,
        partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨m,j⟩) (u j) := by
  have hex (j : PartnerLevelRows d D m) : ∃ u : (Slot x H d hs g decay).rem.E,
      (Slot x H d hs g decay).V slotVac u = v ⟨m,j⟩ := by
    have h := visitSlotSpace_mono x H d (fun n h => by omega : ∀ n : ℤ, 1 ≤ n → n ≠ 0)
      (hv ⟨m,j⟩)
    suffices hh : v ⟨m,j⟩ ∈ Set.range ((visitPhysicalSlot x H d hs).V visitVacuumWord) from hh
    rw [visitSlotSpace_vacuum x H d hs]
    exact h
  choose u hu using hex
  refine ⟨u, hu, ?_⟩
  apply lp.ext
  funext i
  change partnerLevelProjection x d D m v i = (∑ j : PartnerLevelRows d D m,
    partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨m,j⟩) (u j)) i
  rw [partnerLevelProjection_apply, lp.coeFn_sum, Finset.sum_apply]
  change (if i.1 = m then v i else 0) = ∑ j : PartnerLevelRows d D m,
    partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨m,j⟩) (u j) i
  rcases i with ⟨l,i⟩
  by_cases hl : l = m
  · subst l
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [slotColumn_apply, lp.single_apply_self, hu]
    · intro j _ hj
      rw [slotColumn_apply]
      have h : (⟨m,i⟩ : PartnerBodyIndex d D) ≠ ⟨m,j⟩ := fun e =>
        hj (eq_of_heq (Sigma.mk.inj_iff.mp e.symm).2)
      exact lp.single_apply_ne _ _ _ h
    · simp
  · rw [ite_eq_right hl]
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [slotColumn_apply]
      have h : (⟨l,i⟩ : PartnerBodyIndex d D) ≠ ⟨m,j⟩ := fun e =>
        hl (congrArg (fun k : PartnerBodyIndex d D => k.1) e)
      exact lp.single_apply_ne _ _ _ h

/-- The actual zero-word block read from the installed charge matrix. -/
def partnerVacuumReturn (M : PartnerContactMatrix d D) (m : ℕ) :
    Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ :=
  fun i j => M.entry (partnerSlotAddress (vacIndex d D ⟨m,i⟩))
    (partnerSlotAddress (vacIndex d D ⟨m,j⟩))

/-- With slot zero vacant, the exact charge identity prevents every upward
body-level transition. -/
theorem partnerExitContact_lower (M : PartnerContactMatrix d D) (l m : ℕ) (hl : l < m)
    (v : (Body x d D).E) (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) :
    partnerLevelProjection x d D m (Contact x H d hs g decay D M (partnerLevelProjection x d D l v)) = 0 := by
  obtain ⟨u, _, hu⟩ := projected_vacuum_columns x H d hs g decay D l v hv
  let C := Contact x H d hs g decay D M
  rw [hu, map_sum C, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  apply lp.ext
  funext i
  change partnerLevelProjection x d D m
    (C (partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨l,j⟩) (u j))) i = 0
  rw [partnerLevelProjection_apply]
  split
  · rename_i hi
    have hli : l ≤ i.1 := by simpa only [hi] using hl.le
    rw [coord_vacuumColumn x H d hs g decay D M i ⟨l,j⟩ hli]
    have hz : M.entry (partnerSlotAddress (vacIndex d D i)) (partnerSlotAddress (vacIndex d D ⟨l,j⟩)) = 0 := by
      by_contra hn
      have hh := (chargedVacuum_target d hs D M (vacIndex d D i) ⟨l,j⟩ hn).1
      change i.1 ≤ l at hh
      rw [hi] at hh
      exact (not_le_of_gt hl) hh
    rw [hz, zero_smul]
  · rfl

/-- At the same body level, charge forces the target word to be zero, so
the exact installed vacuum return acts on the common field spectator. -/
theorem partnerExitContact_same (M : PartnerContactMatrix d D) (m : ℕ)
    (v : (Body x d D).E) (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) :
    partnerLevelProjection x d D m (Contact x H d hs g decay D M (partnerLevelProjection x d D m v)) =
      partnerLevelMatrix x d D m (partnerVacuumReturn d D M m) (partnerLevelProjection x d D m v) := by
  obtain ⟨u, hu, hcol⟩ := projected_vacuum_columns x H d hs g decay D m v hv
  let C := Contact x H d hs g decay D M
  apply lp.ext
  funext i
  change partnerLevelProjection x d D m (C (partnerLevelProjection x d D m v)) i =
    partnerLevelMatrix x d D m (partnerVacuumReturn d D M m) (partnerLevelProjection x d D m v) i
  rw [partnerLevelProjection_apply]
  rcases i with ⟨l,i⟩
  by_cases he : l = m
  · subst l
    rw [ite_eq_left rfl, partnerLevelMatrix_same, hcol, map_sum C, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change Contact x H d hs g decay D M (partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨m,j⟩) (u j))
      ⟨m,i⟩ = partnerVacuumReturn d D M m i j •
        (∑ k : PartnerLevelRows d D m,
          partnerSlotColumn (Y x H d hs g decay) (vacIndex d D ⟨m,k⟩) (u k)) ⟨m,j⟩
    rw [← hcol]
    calc
      _ = partnerVacuumReturn d D M m i j • ((Slot x H d hs g decay).V slotVac (u j)) :=
        coord_vacuumColumn x H d hs g decay D M ⟨m,i⟩ ⟨m,j⟩ le_rfl (u j)
      _ = _ := by rw [hu, partnerLevelProjection_apply, ite_eq_left rfl]
  · rw [ite_eq_right he, partnerLevelMatrix_other x d D _ _ _ _ he]

/-- All four strong-exit fields for the canonical symmetric charged contact.
Only the ground-vacuum diagonal is supplied as a local column input. -/
def partnerExitPropagation (M : PartnerContactMatrix d D)
    (hground : M.entry (partnerSlotAddress (groundVac d D)) (partnerSlotAddress (groundVac d D)) = 1) :
    PartnerExitPropagation x d D H (Contact x H d hs g decay D M) where
  support t ht v hv := partnerExitContact_support x H d hs g decay D M (t ≤ ·) ht v hv
  empty := partnerExitContact_empty x H d hs g decay D M hground
  lower := partnerExitContact_lower x H d hs g decay D M
  matrix := partnerVacuumReturn d D M
  same m _ := partnerExitContact_same x H d hs g decay D M m

/-- A literal zero-word coefficient rule lifts the row matrix independently
on each legal partner label. This accepts both comparison and transmitted
blocks without any restriction on the number of legal partner labels. -/
theorem partnerVacuumReturn_of_label_read (M : PartnerContactMatrix d D) (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (hread : ∀ i j : PartnerLevelRows d D m,
      M.entry (PartnerWalk.emptyAddress m i.1 i.2.val) (PartnerWalk.emptyAddress m j.1 j.2.val) =
        if i.2.val = j.2.val then A i.1 j.1 else 0) :
    partnerVacuumReturn d D M m = partnerLabelReturn d D m A := by
  ext i j
  rw [partnerLabelReturn_apply]
  change M.entry (PartnerWalk.emptyAddress m i.1 i.2.val) (PartnerWalk.emptyAddress m j.1 j.2.val) = _
  simpa only [Subtype.ext_iff] using hread i j

include decay in
/-- Where the exact installed zero-word coefficients replicate the ordinary
positive-level return, the original physical walk already supplies its
operator-norm power decay. -/
theorem partnerVacuumReturn_ordinary_decay (M : PartnerContactMatrix d D) {m : ℕ} (hm : 0 < m)
    (hread : ∀ i j : PartnerLevelRows d D m,
      M.entry (PartnerWalk.emptyAddress m i.1 i.2.val) (PartnerWalk.emptyAddress m j.1 j.2.val) =
        if i.2.val = j.2.val then visitVacuumMatrix d g m i.1 j.1 else 0) :
    Tendsto (fun n : ℕ => ‖partnerVacuumReturn d D M m ^ n‖) atTop (𝓝 0) := by
  rw [partnerVacuumReturn_of_label_read d D M m _ hread]
  exact partnerLabelReturn_power_decay d D m _ (decay m hm)

end QG.Scalar.Microscopic
