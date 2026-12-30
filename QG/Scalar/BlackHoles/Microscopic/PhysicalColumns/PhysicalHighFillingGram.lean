import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyThreshold
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! Exact off-diagonal Gram for independently restored high filling columns. -/

noncomputable section

open QG.ScalarModel hiding axis
open Filter MeasureTheory Set QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Boson QG.Scalar.Binding
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalHighFillingGram

open PhysicalFillingGeometry PhysicalLargeFilling PhysicalFillingThreshold
open PhysicalFillingOpening
open PhysicalOrderedSameArmGram (restore_supported)
open PhysicalRecoilMomentum (restore_wave_momentum)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget_charge)
open private levelCut levelCut_open levelCut_disjoint spacing_le_level_gap
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

private theorem restore_oneSector (X : Space3) {v : x.H.E} {q : ℕ}
    (h : ∀ n, n ≠ size q → x.F.wave n v =ᵐ[volume] 0) :
    ∀ n, n ≠ size q → x.F.wave n (restore x 0 X v) =ᵐ[volume] 0 := by
  intro n hn
  filter_upwards [h n hn, restore_wave_momentum X v n] with k hk hphase
  funext σ
  rw [hphase, hk]
  simp

/-- The sector and energy support tests give exact zero after two independent
spatial restorations. -/
theorem column_restore_inner_eq_zero {m m' τ τ' C C' : ℝ} {q q' : ℕ} {V V' : Set ℝ}
    {v w : x.H.E} (hv : Column x p m τ C q V v) (hw : Column x p m' τ' C' q' V' w)
    (h : q ≠ q' ∨ Disjoint V V') (X X' : Space3) :
    ⟪restore x 0 X v, restore x 0 X' w⟫_ℂ = 0 := by
  have hvS := restore_oneSector X hv.oneSector
  have hwS := restore_oneSector X' hw.oneSector
  by_cases hq : q = q'
  · subst q'
    obtain hdisj := h.resolve_left (fun hh => hh rfl)
    rw [vacancyFock_pairing x.F Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hwS]
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [(restore_supported X hv.energy) (size q),
      (restore_supported X' hw.energy) (size q)] with k hk hk'
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hzero : x.F.wave (size q) (restore x 0 X v) k σ = 0
    · simp [hzero]
    by_cases hzero' : x.F.wave (size q) (restore x 0 X' w) k σ = 0
    · simp [hzero']
    exact False.elim (Set.disjoint_left.mp hdisj (hk σ hzero) (hk' σ hzero'))
  · have hstrict : StrictMono size := by
      intro s t hst
      have hp : s^8 < t^8 := pow_lt_pow_left₀ hst (Nat.zero_le _) (by decide)
      unfold size
      omega
    rw [vacancyFock_pairing x.F (hvS (size q') (Ne.symm (hstrict.injective.ne hq)))
      Filter.EventuallyEq.rfl hwS]
    simp [sectorInner]

/-- The filling-on-mesh construction with its sector and bin witnesses retained. -/
structure MeshColumns (x : Realized c) (p : Body.Calibration b)
    {ι : Type*} (m : ι → ℝ) (N : ι → ℕ) (τ C : ℝ) where
  axes : GramColumns x.H ι N (fun i => BodyPlacement.Filling x p (m i) τ C)
  sector : ι → ℕ
  bin : (i : ι) → Fin (N i) → Set ℝ
  support : ∀ i j, Column x p (m i) τ C (sector i) (bin i j) (axes.column i j)
  separated : ∀ i i' j j', (i, j.val) ≠ (i', j'.val) →
    sector i ≠ sector i' ∨ Disjoint (bin i j) (bin i' j')

/-- The original opening's level cuts and normalized filling witnesses,
with the bin data retained. -/
theorem family_on_mesh (x : Realized c) (p : Body.Calibration b) {ι : Type*} (m : ι → ℝ) (N : ι → ℕ)
    {τ C Δ : ℝ} (hC : 0 < C) (hΔ : 0 < Δ) (hm : ∀ i, 0 < m i)
    (hgap : ∀ i j, i ≠ j → Δ ≤ |m i - m j|)
    (hR : ∀ i, ∃ q : ℕ, Room p (m i) C q) :
    Nonempty (MeshColumns x p m N τ C) := by
  choose q R using hR
  let U (i : ι) := admissible p (q i) (m i) (width (m i) τ C) ∩ levelCut p (q i) (m i) Δ
  have hUo i : IsOpen (U i) :=
    (admissible_open p (q i) (m i) _).inter (levelCut_open p (q i) (m i) Δ)
  have hUne i : (U i).Nonempty := by
    refine ⟨target p (m i), ⟨(R i).targetInside, ?_⟩, ?_⟩
    · have hw : 0 < width (m i) τ C := half_pos (mul_pos hC (Real.rpow_pos_of_pos (hm i) _))
      simpa only [sub_self, abs_zero] using hw
    · have hA : 0 < scale (q i) := pow_pos (Nat.cast_pos.mpr (R i).bands.pos) _
      change |Body.charge p true (scale (q i) * target p (m i)) - m i| < Δ/3
      have hPrice := priceTarget_charge p true (hm i) ((R i).scale_eq ▸ hA)
      change Body.charge p true (BodyPlacement.nearestScale (m i) * target p (m i)) = m i at hPrice
      rw [(R i).scale_eq, hPrice, sub_self, abs_zero]
      exact div_pos hΔ (by norm_num)
  have hF i := family_in_open x p (R i) (hm i) hC (N := N i) (hUo i) (hUne i) inter_subset_left
  choose V v hV hDisjoint hGram using hF
  have hLevel (i i' : ι) (hne : i ≠ i') (j : Fin (N i)) (j' : Fin (N i')) :
      q i ≠ q i' ∨ Disjoint (V i j) (V i' j') := by
    by_cases hs : q i = q i'
    · apply Or.inr
      have hdisj := levelCut_disjoint p (q := q i) hΔ (hgap i i' hne)
      apply hdisj.mono ((hV i j).2.2.1.trans inter_subset_right)
      simpa only [hs] using ((hV i' j').2.2.1.trans (inter_subset_right :
        U i' ⊆ levelCut p (q i') (m i') Δ))
    · exact Or.inl hs
  refine ⟨⟨⟨v, fun i j => (hV i j).2.2.2.filled, hGram, ?_⟩,
    q, V, fun i j => (hV i j).2.2.2, ?_⟩⟩
  · intro i i' hne j j'
    exact Column.inner_eq_zero x p (hV i j).2.2.2 (hV i' j').2.2.2 (hLevel i i' hne j j')
  · intro i i' j j' hne
    by_cases hi : i = i'
    · subst i'
      exact Or.inr (hDisjoint i (fun hj => hne (congrArg (fun k : Fin (N i) => (i, k.val)) hj)))
    · exact hLevel i i' hi j j'

theorem MeshColumns.restore_inner_eq_zero {ι : Type*} {m : ι → ℝ} {N : ι → ℕ} {τ C : ℝ}
    (A : MeshColumns x p m N τ C) {i i' : ι} {j : Fin (N i)} {j' : Fin (N i')}
    (hne : (i, j.val) ≠ (i', j'.val)) (X X' : Space3) :
    ⟪restore x 0 X (A.axes.column i j), restore x 0 X' (A.axes.column i' j')⟫_ℂ = 0 :=
  column_restore_inner_eq_zero (A.support i j) (A.support i' j') (A.separated i i' j j' hne) X X'

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

abbrev OpeningColumns {s : QG.ScalarModel.BH.IdleLaw.Setting}
    (P : QG.Canonical.BH.IdleLaw.Opening B s) (τ C : ℝ) :=
  MeshColumns x p (fun i : HighLevel s => IdleLaw.mass s i.1)
    (fun i => dimension P.d i.1) τ C

/-- On the high part of the original opening, the filling axes carry the
full independently restored off-diagonal Gram. -/
theorem opening_families {C : ℝ} (hC : 11 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (τ : ℝ), 0 < spacing s → M ≤ threshold s →
      Nonempty (OpeningColumns (p := p) P τ C) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_room p hC)
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro s P τ hsp hHigh
  let price (i : HighLevel s) := IdleLaw.mass s i.1
  let rank (i : HighLevel s) := dimension P.d i.1
  have hprice (i : HighLevel s) : 0 < price i :=
    (zero_lt_one.trans_le (le_max_right _ _)).trans (hHigh.trans_lt i.2)
  have hgap (i i' : HighLevel s) (hi : i ≠ i') : spacing s ≤ |price i - price i'| :=
    spacing_le_level_gap hsp.le (fun h => hi (Subtype.ext h))
  have hroom (i : HighLevel s) : ∃ q : ℕ, Room p (price i) C q :=
    hM (price i) ((le_max_left _ _).trans (hHigh.trans i.2.le))
  exact family_on_mesh x p price rank (by linarith : 0 < C) hsp hprice hgap hroom


section Body

open BandFockProduct LargeBodyReads PhysicalLargeBodyProduct
open private restore_probe restore_expVec from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private region region_measurable outside soft_region hard_region partner_region
  softHard softHard_coherent
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct

private theorem restore_inRegion {K : Set Space3} {v : x.H.E} (X : Space3)
    (hv : InRegion x K v) : InRegion x K (restore x 0 X v) :=
  restore_supported X hv

private theorem restore_join {K : Set Space3} (hK : MeasurableSet K) {v u : x.H.E}
    (hv : InRegion x Kᶜ v) (hu : InRegion x K u) (X : Space3) :
    restore x 0 X (join hK hv hu) =
      join hK (restore_inRegion X hv) (restore_inRegion X hu) := by
  apply eq_of_coherent
  intro a ha
  rw [restore_probe, restore_expVec (-X) ha, join_coherent hK hv hu (space_valid _ ha),
    ← restore_expVec (-X) ha, ← restore_probe X, ← restore_probe X,
    join_coherent hK (restore_inRegion X hv) (restore_inRegion X hu) ha]

/-- The normalized body product factors after two independent restorations
on the same hard-band union cut and the same outer partner cut. -/
theorem body_column_restore_inner
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {e m m' τ C Cf : ℝ} {d d' : ℕ}
    (I : Inputs (x := x) p s e m τ C Cf d) (I' : Inputs (x := x) p s e m' τ C Cf d')
    (h : Disjoint (soft m) (Body.hardBand m'))
    (h' : Disjoint (soft m') (Body.hardBand m))
    (j : Fin d) (j' : Fin d') (X X' : Space3) :
    ⟪restore x 0 X (column I j), restore x 0 X' (column I' j')⟫_ℂ =
      ⟪restore x 0 X (I.filling j), restore x 0 X' (I'.filling j')⟫_ℂ *
      ⟪restore x 0 X I.hard, restore x 0 X' I'.hard⟫_ℂ *
      ⟪restore x 0 X (I.partner j), restore x 0 X' (I'.partner j')⟫_ℂ := by
  let K := Body.hardBand m ∪ Body.hardBand m'
  have hK : MeasurableSet (region c K) := region_measurable (measurableSet_Ioo.union measurableSet_Ioo)
  have hL := outside (soft_region (I.filled j))
    (disjoint_union_right.mpr ⟨I.separation.soft_hard, h⟩ : Disjoint (soft m) K)
  have hL' := outside (soft_region (I'.filled j'))
    (disjoint_union_right.mpr ⟨h', I'.separation.soft_hard⟩ : Disjoint (soft m') K)
  have hR : InRegion x (region c K) I.hard :=
    InRegion.mono x (hard_region I.phased) (fun _ => Or.inl)
  have hR' : InRegion x (region c K) I'.hard :=
    InRegion.mono x (hard_region I'.phased) (fun _ => Or.inr)
  have he : softHard I j = join hK hL hR := eq_of_coherent fun f hf =>
    (softHard_coherent I j hf).trans (join_coherent hK hL hR hf).symm
  have he' : softHard I' j' = join hK hL' hR' := eq_of_coherent fun f hf =>
    (softHard_coherent I' j' hf).trans (join_coherent hK hL' hR' hf).symm
  rw [column, column, restore_join, restore_join, join_inner,
    he, he', restore_join, restore_join, join_inner]

/-- The product witnesses identify the actual partner axes with the normalized
band products. The retained filling witnesses then give the exact shifted Gram
for every choice of stored partner and both spatial shifts. -/
theorem partner_axis_restore_inner_eq_zero_of_axes
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : QG.Canonical.BH.IdleLaw.Opening B s}
    (G : QG.Canonical.BH.IdleLaw.Feed p P) {Cf : ℝ}
    (A : FillingAxes p P G.bodies.τ Cf)
    (hRestore : ∀ {i i' : HighLevel s} {j : Fin (dimension P.d i.1)}
      {j' : Fin (dimension P.d i'.1)}, (i, j.val) ≠ (i', j'.val) → ∀ X X' : Space3,
      ⟪restore x 0 X (A.column i j), restore x 0 X' (A.column i' j')⟫_ℂ = 0)
    (geo : PhysicalLargeBodyOpening.Geometry (s := s) G.bodies.τ G.bodies.C Cf)
    (hFilling : ∀ m (hm : 0 < m) (hh : threshold s < mass s m) j,
      (G.bodies.large m hm hh).filling j = A.column ⟨m, hh⟩ j)
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    (j : Fin (dimension P.d m)) (j' : Fin (dimension P.d m'))
    (hne : (m, j.val) ≠ (m', j'.val)) (l l' : P.partnerFrame.Index) (X X' : Space3) :
    ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0 := by
  let input (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m) (l : P.partnerFrame.Index) :
      Inputs (x := x) p s P.d.partner (mass s m) G.bodies.τ G.bodies.C Cf (dimension P.d m) :=
    { filling := A.column ⟨m, hh⟩
      hard := (G.bodies.large m hm hh).hard
      partner := fun _ => G.partner.partner m l
      filled := A.filling ⟨m, hh⟩
      phased := (G.bodies.large m hm hh).phased
      stored := fun _ => G.partner.stored m hm hh l
      separation := geo.separation ⟨m, hh⟩
      room := geo.room ⟨m, hh⟩ }
  have eq_column (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m)
      (j : Fin (dimension P.d m)) (l : P.partnerFrame.Index) :
      G.partner.axis m j l = column (input m hm hh l) j := by
    apply eq_of_coherent
    intro a ha
    rw [G.partner.product m hm hh j l a ha, product (input m hm hh l) j a ha,
      hFilling m hm hh j]
  rw [eq_column m hm hh j l, eq_column m' hm' hh' j' l',
    body_column_restore_inner _ _ (geo.soft_hard ⟨m, hh⟩ ⟨m', hh'⟩)
      (geo.soft_hard ⟨m', hh'⟩ ⟨m, hh⟩)]
  change ⟪restore x 0 X (A.column ⟨m, hh⟩ j),
    restore x 0 X' (A.column ⟨m', hh'⟩ j')⟫_ℂ * _ * _ = 0
  rw [hRestore
    (fun h => hne (congrArg (fun k : HighLevel s × ℕ => (k.1.val, k.2)) h)) X X',
    zero_mul, zero_mul]

/-- The product witnesses identify the actual partner axes with the normalized
band products. The retained filling witnesses then give the exact shifted Gram
for every choice of stored partner and both spatial shifts. -/
theorem partner_axis_restore_inner_eq_zero
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : QG.Canonical.BH.IdleLaw.Opening B s}
    (G : QG.Canonical.BH.IdleLaw.Feed p P) {Cf : ℝ}
    (A : OpeningColumns (p := p) P G.bodies.τ Cf)
    (geo : PhysicalLargeBodyOpening.Geometry (s := s) G.bodies.τ G.bodies.C Cf)
    (hFilling : ∀ m (hm : 0 < m) (hh : threshold s < mass s m) j,
      (G.bodies.large m hm hh).filling j = A.axes.column ⟨m, hh⟩ j)
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    (j : Fin (dimension P.d m)) (j' : Fin (dimension P.d m'))
    (hne : (m, j.val) ≠ (m', j'.val)) (l l' : P.partnerFrame.Index) (X X' : Space3) :
    ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0 :=
  partner_axis_restore_inner_eq_zero_of_axes G A.axes
    (fun h X X' => A.restore_inner_eq_zero h X X') geo hFilling hm hm' hh hh' j j' hne l l' X X'

end Body


section Install

open PhysicalLargeBodyOpening (Geometry Stored)
open PhysicalLargeBodyProduct (Inputs column incoming large column_inner same_level_gram)
open private mass_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening
open private axis high_ne_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : QG.Canonical.BH.IdleLaw.Opening B s}
  {τ C Cf : ℝ}

/-- Install the high axes with a single prescribed hard family and the
stored axes used by the partner frame. All three factor identities are
retained for the position graph and the measured same-arm Gram. -/
theorem install_axes_with_hard (A : FillingAxes p P τ Cf) (T : Stored P p τ C)
    (geo : Geometry (s := s) τ C Cf) (hCf : Cf ≤ C)
    (hard : ℝ → x.H.E) (hHard : ∀ m > 0, BodyPlacement.Hard x b m τ C (hard m)) :
    ∃ U : PhysicalBodyAxes.LargeAxes P p τ C,
      (∀ m hh, (U.large m hh).hard = hard (mass s m)) ∧
      ∀ m hh j, (U.large m hh).filling j = A.column ⟨m, hh⟩ j ∧
        (U.large m hh).partner j = T.column ⟨m, hh⟩ j := by
  let I (i : HighLevel s) :
      Inputs (x := x) p s P.d.partner (mass s i.1) τ C Cf (dimension P.d i.1) :=
    ⟨A.column i, hard (mass s i.1), T.column i, A.filling i, hHard _ (mass_pos i), T.physical i, geo.separation i, geo.room i⟩
  refine ⟨{
    axis := fun m hh => column (I ⟨m, hh⟩)
    basis := ?_
    support := fun m hh j => incoming (I ⟨m, hh⟩) j
    large := fun m hh => large (I ⟨m, hh⟩) (mass_pos ⟨m, hh⟩).le hCf
  }, fun _ _ => rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩
  intro m n hm hn j k
  by_cases h : m = n
  · subst n
    have he := same_level_gram (I ⟨m, hm⟩) (A.same ⟨m, hm⟩) j k
    simpa only [Prod.mk.injEq, true_and, Fin.val_inj] using he
  · let i : HighLevel s := ⟨m, hm⟩
    let i' : HighLevel s := ⟨n, hn⟩
    change ⟪column (I i) j,column (I i') k⟫_ℂ = _
    rw [column_inner (I i) (I i') (geo.soft_hard i i') (geo.soft_hard i' i)]
    change ⟪A.column i j,A.column i' k⟫_ℂ * _ * _ = _
    rw [A.distinct i i' (fun hi => h (congrArg Subtype.val hi))]
    simp [h]

/-- The original high body installation, exposing the identity of its
filling factor with the witnessed column on each level. -/
theorem install_axes (A : OpeningColumns (p := p) P τ Cf) (T : Stored P p τ C)
    (geo : Geometry (s := s) τ C Cf) (hC : 0 < C) (hCf : Cf ≤ C) :
    ∃ U : PhysicalBodyAxes.LargeAxes P p τ C, ∀ m hh j,
      (U.large m hh).filling j = A.axes.column ⟨m, hh⟩ j := by
  have hh (i : HighLevel s) := PhysicalHardShell.exists_hard x b (mass_pos i) (τ := τ) hC
  choose hard hHard using hh
  let I (i : HighLevel s) :
      Inputs (x := x) p s P.d.partner (mass s i.1) τ C Cf (dimension P.d i.1) :=
    ⟨A.axes.column i, hard i, T.column i, A.axes.filling i, hHard i, T.physical i, geo.separation i, geo.room i⟩
  refine ⟨{
    axis := fun m hh => column (I ⟨m, hh⟩)
    basis := ?_
    support := fun m hh j => incoming (I ⟨m, hh⟩) j
    large := fun m hh => large (I ⟨m, hh⟩) (mass_pos ⟨m, hh⟩).le hCf
  }, fun _ _ _ => rfl⟩
  intro m n hm hn j k
  by_cases h : m = n
  · subst n
    have he := same_level_gram (I ⟨m, hm⟩) (A.axes.same ⟨m, hm⟩) j k
    simpa only [Prod.mk.injEq, true_and, Fin.val_inj] using he
  · let i : HighLevel s := ⟨m, hm⟩
    let i' : HighLevel s := ⟨n, hn⟩
    change ⟪column (I i) j,column (I i') k⟫_ℂ = _
    rw [column_inner (I i) (I i') (geo.soft_hard i i') (geo.soft_hard i' i)]
    change ⟪A.axes.column i j,A.axes.column i' k⟫_ℂ * _ * _ = _
    rw [A.axes.distinct i i' (fun hi => h (congrArg Subtype.val hi))]
    simp [h]

private theorem large_mpr_filling {m : ℕ} {a a' : Fin (dimension P.d m) → x.H.E}
    (he : a = a')
    (L : BodyPlacement.Large x p s P.d.partner (mass s m) τ C a') (j : Fin (dimension P.d m)) :
    (Eq.mpr (congrArg (BodyPlacement.Large x p s P.d.partner (mass s m) τ C) he) L).filling j =
      L.filling j := by
  subst a'
  rfl

/-- Transport of the indexed high axis leaves its filling factor fixed when
the original body assembler adjoins the vacuum and the low axes. -/
theorem assemble_large_filling (L : PhysicalBodyAxes.LowAxes x s)
    (U : PhysicalBodyAxes.LargeAxes P p τ C)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Set.Ioc 0 (1 / 2048))
    (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m) (j : Fin (dimension P.d m)) :
    ((PhysicalBodyAxes.assemble L U hf hr).large m hm hh).filling j =
      (U.large m hh).filling j := by
  simp only [PhysicalBodyAxes.assemble]
  have he : axis L U m = U.axis m hh := by
    funext k
    rw [axis, ite_eq_right (high_ne_zero hh), dite_eq_left hh]
  exact large_mpr_filling he (U.large m hh) j

/-- The original large body mass floor can supply axes together with
their witnessed fillings and the common-cut geometry. -/
theorem late_opening (p : Body.Calibration b) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hC : 22 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting} (P : QG.Canonical.BH.IdleLaw.Opening B s),
      0 < spacing s → M ≤ threshold s → Stored P p τ C →
      ∃ (A : OpeningColumns (p := p) P τ (C / 2))
        (U : PhysicalBodyAxes.LargeAxes P p τ C),
        Geometry (s := s) τ C (C / 2) ∧
        ∀ m hh j, (U.large m hh).filling j = A.axes.column ⟨m, hh⟩ j := by
  obtain ⟨M₁, hp₁, h₁⟩ := PhysicalLargeBodyThreshold.geometry p hτ hτ' hC
  obtain ⟨M₂, _, h₂⟩ := opening_families (p := p) (B := B) (C := C / 2) (by linarith)
  refine ⟨max M₁ M₂, hp₁.trans_le (le_max_left _ _), ?_⟩
  intro s P hsp hM T
  obtain ⟨A⟩ := h₂ P τ hsp ((le_max_right _ _).trans hM)
  have geo := h₁ ((le_max_left _ _).trans hM)
  obtain ⟨U, hU⟩ := install_axes A T geo (by linarith) (by linarith)
  exact ⟨A, U, geo, hU⟩

end Install

end QG.Scalar.Microscopic.PhysicalHighFillingGram
