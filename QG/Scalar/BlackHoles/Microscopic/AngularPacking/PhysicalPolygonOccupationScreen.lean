import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRows

/-! Exact occupation and permutation screening for the declared polygon order. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen

open PhysicalPolygonEmbeddingAssembly (Screen SelectedAt ShiftedSupport)
open private fixCarrier from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}

/-- Index of the literal TT entry in the declared carrier order. -/
def ttIndex (odd : Bool) (n : ℕ) : Fin 16 ↪ Fin (16 + scalarCount odd + n) :=
  (Fin.castAddEmb (scalarCount odd)).trans (Fin.castAddEmb n)

/-- The optional scalar is immediately after the sixteen TT entries. -/
def scalarIndex (odd : Bool) (n : ℕ) : Option (Fin (16 + scalarCount odd + n)) :=
  if h : 0 < scalarCount odd then some (Fin.castAdd n (Fin.natAdd 16 ⟨0, h⟩)) else none

private theorem scalarIndex_isSome (odd : Bool) (n : ℕ) :
    (scalarIndex odd n).isSome = odd := by
  cases odd <;> simp [scalarIndex, scalarCount]

private theorem scalarIndex_true (n : ℕ) :
    scalarIndex true n = some (Fin.castAdd n (Fin.natAdd 16 (0 : Fin 1))) := by
  simp [scalarIndex, scalarCount]

/-- Pull back the actual first sixteen momenta and the named scalar entry
in the original physical units. -/
def prefixMomenta (c : Constants) (odd : Bool) (n : ℕ) (p : Shell (16 + scalarCount odd + n)) :
    CarrierMomenta :=
  (fun j => c.length • p (ttIndex odd n j),
    (scalarIndex odd n).elim 0 (fun i => c.length • p i))

private def prefixClock (odd : Bool) (n : ℕ) : Finset (Fin (16 + scalarCount odd + n)) :=
  Finset.univ.map (Fin.castAddEmb n)

private theorem prefixClock_set (odd : Bool) (n : ℕ) :
    {i | i ∈ prefixClock odd n} = range (ttIndex odd n) ∪ {i | scalarIndex odd n = some i} := by
  ext i
  simp only [prefixClock, Finset.mem_map, Finset.mem_univ, true_and, mem_ofPred_eq,
    mem_union, mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Or.inl ⟨k, rfl⟩
    · right
      have hk : 0 < scalarCount odd := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      have h : k = ⟨0, hk⟩ := by
        cases odd
        · exact k.elim0
        · exact @Subsingleton.elim (Fin 1) _ _ _
      subst k
      simp [scalarIndex, hk]
  · rintro (⟨j, rfl⟩ | h)
    · exact ⟨Fin.castAdd (scalarCount odd) j, rfl⟩
    · by_cases hc : 0 < scalarCount odd
      · simp [scalarIndex, hc] at h
        exact ⟨Fin.natAdd 16 ⟨0, hc⟩, h⟩
      · simp [scalarIndex, hc] at h

/-- All entries after the declared TT and optional scalar prefix are
outside the physical clock group. -/
def ResidualClear (c : Constants) (R : ℝ) (odd : Bool) (n : ℕ)
    (p : Shell (16 + scalarCount odd + n)) (σ : Spins (16 + scalarCount odd + n)) : Prop :=
  ∀ j : Fin n, Fin.natAdd (16 + scalarCount odd) j ∉ clockParticles c R p σ

/-- The declared order keeps the exact chart image, the two spin types,
and the full clock-particle prefix with no tagged residual entry. -/
structure Admitted (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ)
    (p : Shell (16 + scalarCount odd + n)) (σ : Spins (16 + scalarCount odd + n)) : Prop where
  image : prefixMomenta c odd n p ∈ A.momenta '' A.domain odd
  tt : ∀ j, σ (ttIndex odd n j) ≠ sc
  scalar : ∀ i, scalarIndex odd n = some i → σ i = sc
  clock : clockParticles c (r s.1) p σ = prefixClock odd n

private theorem mem_clock {c : Constants} {R : ℝ} {N : ℕ} {p : Shell N} {σ : Spins N}
    {i : Fin N} :
    i ∈ clockParticles c R p σ ↔ clockGroup R (σ i) (frequency c (p i)) := by
  simp [clockParticles]

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

private theorem frequency_smul (c : Constants) (p : Space3) :
    frequency c p = ‖c.length • p‖ := by
  rw [frequency, norm_smul, Real.norm_of_nonneg (length_pos c).le]

private theorem prefix_insert (A : Chart s μ shape) (c : Constants) {odd : Bool}
    {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) :
    prefixMomenta c odd n (insertMomenta c odd (A.momenta a) k) = A.momenta a := by
  have hc := (length_pos c).ne'
  apply Prod.ext
  · funext j
    simp only [prefixMomenta, ttIndex, Function.Embedding.trans_apply, Fin.coe_castAddEmb,
      insertMomenta, Fin.addCases_left, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · cases odd
    · have h := (A.regular false a ha).2.2.2.2.1
      change a.scalar = 0 at h
      simpa [prefixMomenta, scalarIndex, scalarCount, Chart.momenta, coordinates] using h.symm
    · rw [prefixMomenta, scalarIndex_true]
      change c.length • (c.length⁻¹ • (A.momenta a).2) = (A.momenta a).2
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem spin_insert_tt (odd : Bool) (n : ℕ) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) (i : Fin 16) :
    insertSpins odd τ j (ttIndex odd n i) ≠ sc := by
  simp [insertSpins, ttIndex, sc]

private theorem spin_insert_scalar (odd : Bool) (n : ℕ) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) {i : Fin (16 + scalarCount odd + n)}
    (hi : scalarIndex odd n = some i) : insertSpins odd τ j i = sc := by
  cases odd
  · simp [scalarIndex, scalarCount] at hi
  · rw [scalarIndex_true] at hi
    have he := Option.some.inj hi
    subst i
    rfl

/-- Geometry is read from the ordered TT momenta alone. The row energy
and total momentum may still depend on the scalar. -/
def ReadsTT (A : Chart s μ shape) : Prop :=
  ∀ odd p, p ∈ A.momenta '' A.domain odd →
    ((A.read odd p).frame, (A.read odd p).shape) =
      ((PhysicalPolygonRows.read p).frame, (PhysicalPolygonRows.read p).shape)

theorem readsTT_of_read (A : Chart s μ shape)
    (h : ∀ odd, A.read odd = PhysicalPolygonRows.read) : ReadsTT A := by
  intro odd p _
  rw [h odd]

theorem physical_read_tt {p q : CarrierMomenta} (h : p.1 = q.1) :
    ((PhysicalPolygonRows.read p).frame, (PhysicalPolygonRows.read p).shape) =
      ((PhysicalPolygonRows.read q).frame, (PhysicalPolygonRows.read q).shape) := by
  rcases p with ⟨k, ξ⟩
  rcases q with ⟨k', ξ'⟩
  change k = k' at h
  subst k'
  simp only [PhysicalPolygonRows.read, PhysicalPolygonCentre.withScalar_apply, Row.frame, Row.shape]

private theorem same_geometry (A : Chart s μ shape) (hA : ReadsTT A)
    {odd b : Bool} {a a' : Row} (ha : a ∈ A.domain odd) (ha' : a' ∈ A.domain b)
    (h : (A.momenta a).1 = (A.momenta a').1) :
    (a.frame, a.shape) = (a'.frame, a'.shape) := by
  have he := hA odd (A.momenta a) ⟨a, ha, rfl⟩
  have he' := hA b (A.momenta a') ⟨a', ha', rfl⟩
  rw [A.recovers ha] at he
  rw [A.recovers ha'] at he'
  exact he.trans ((physical_read_tt h).trans he'.symm)

/-- The scalar leg of each odd chart row is inside the clock detector's
actual closed scalar band. -/
def ScalarClockBand (A : Chart s μ shape) : Prop :=
  ∀ a ∈ A.domain true, ‖a.scalar‖ ∈ Icc (r s.1 ^ (54 / 100 : ℝ)) (r s.1 ^ (56 / 100 : ℝ))

theorem scalarClockBand_of_gap (A : Chart s μ shape)
    (hg : 2 * r s.1 ^ (11 / 20 : ℝ) ≤ r s.1 ^ (56 / 100 : ℝ)) : ScalarClockBand A := by
  intro a ha
  have h := (A.regular true a ha).2.2.2.2.1
  change ‖a.scalar‖ ∈ Ioo _ _ at h
  have hr : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hr (by norm_num :
    (54 / 100 : ℝ) ≤ 11 / 20)).trans h.1.le, h.2.le.trans hg⟩

theorem hTag (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ) {p σ}
    (ha : Admitted A c odd n p σ) :
    (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd := by
  rw [ha.clock]
  simp [prefixClock]

theorem occupied (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ) {p σ}
    (ha : Admitted A c odd n p σ) : Occupied A c p σ := by
  obtain ⟨a, ha', he⟩ := ha.image
  refine ⟨ttIndex odd n, scalarIndex odd n, a, ?_, ?_, ?_, ?_⟩
  · simpa only [scalarIndex_isSome] using ha'
  · intro j
    exact ⟨ha.tt j, (congrFun (congrArg Prod.fst he) j).symm⟩
  · rcases hl : scalarIndex odd n with - | i
    · have h := congrArg Prod.snd he
      simpa only [prefixMomenta, hl, Option.elim_none, Chart.momenta, coordinates] using h
    · constructor
      · exact ha.scalar i hl
      · have h := congrArg Prod.snd he
        simpa only [prefixMomenta, hl, Option.elim_some, Chart.momenta, coordinates] using h.symm
  · rw [ha.clock, prefixClock_set]

theorem residualClear (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ) {p σ}
    (ha : Admitted A c odd n p σ) : ResidualClear c (r s.1) odd n p σ := by
  intro j hj
  rw [ha.clock] at hj
  obtain ⟨i, _, h⟩ := Finset.mem_map.mp hj
  have he := congrArg Fin.val h
  simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at he
  omega

theorem scalarClockBand_of_index (A : Chart s μ shape) (hs : 100 ≤ s.1) :
    ScalarClockBand A := by
  apply scalarClockBand_of_gap
  have hr : 0 < r s.1 := by unfold r; positivity
  have hp : 2 ≤ r s.1 ^ (1 / 100 : ℝ) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hsr : (100 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hs
        linarith)
  rw [show (56 / 100 : ℝ) = 1 / 100 + 11 / 20 by norm_num, Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr.le _)

private theorem tt_sample (A : Chart s μ shape) (c : Constants) {odd : Bool}
    {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) (i : Fin 16) :
    let p := insertMomenta c odd (A.momenta a) k
    let σ := insertSpins odd τ j
    σ (ttIndex odd n i) ≠ sc ∧ c.length • p (ttIndex odd n i) = (A.momenta a).1 i ∧
      ttIndex odd n i ∈ clockParticles c (r s.1) p σ := by
  let p := insertMomenta c odd (A.momenta a) k
  let σ := insertSpins odd τ j
  have hspin : σ (ttIndex odd n i) ≠ sc := spin_insert_tt odd n j τ i
  have hm : c.length • p (ttIndex odd n i) = (A.momenta a).1 i :=
    congrFun (congrArg Prod.fst (prefix_insert A c ha k)) i
  refine ⟨hspin, hm, mem_clock.mpr (Or.inl ⟨hspin, ?_⟩)⟩
  rw [frequency_smul, hm]
  exact (A.regular odd a ha).2.2.2.2.2.2.2.2.2.2.2 i

private theorem scalar_sample (A : Chart s μ shape) (c : Constants) (hband : ScalarClockBand A)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) {i : Fin (16 + scalarCount odd + n)} (hi : scalarIndex odd n = some i) :
    let p := insertMomenta c odd (A.momenta a) k
    let σ := insertSpins odd τ j
    σ i = sc ∧ c.length • p i = a.scalar ∧ i ∈ clockParticles c (r s.1) p σ := by
  let p := insertMomenta c odd (A.momenta a) k
  let σ := insertSpins odd τ j
  have hspin : σ i = sc := spin_insert_scalar odd n j τ hi
  have hm := congrArg Prod.snd (prefix_insert A c ha k)
  have hm' : c.length • p i = a.scalar := by
    change (prefixMomenta c odd n p).2 = a.scalar at hm
    simpa only [prefixMomenta, hi, Option.elim_some] using hm
  refine ⟨hspin, hm', mem_clock.mpr (Or.inr ⟨hspin, ?_⟩)⟩
  rw [frequency_smul, hm']
  have he : odd = true := by rw [← scalarIndex_isSome odd n, hi]; rfl
  subst odd
  exact hband a ha

private theorem prefixClock_tail (odd : Bool) (n : ℕ) (j : Fin n) :
    Fin.natAdd (16 + scalarCount odd) j ∉ prefixClock odd n := by
  intro hj
  obtain ⟨i, _, h⟩ := Finset.mem_map.mp hj
  have he := congrArg Fin.val h
  simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at he
  omega

/-- The residual screen is exactly the absence of clock particles in
the untouched residual tuple. -/
theorem residualClear_insert_iff (c : Constants) (R : ℝ) (odd : Bool) {n : ℕ}
    (p : CarrierMomenta) (k : Shell n) (j : Spins n) (τ : Fin 16 → Axis × Axis) :
    ResidualClear c R odd n (insertMomenta c odd p k) (insertSpins odd τ j) ↔
      clockParticles c R k j = ∅ := by
  have e (i : Fin n) : Fin.natAdd (16 + scalarCount odd) i ∈
      clockParticles c R (insertMomenta c odd p k) (insertSpins odd τ j) ↔
      i ∈ clockParticles c R k j := by
    simp only [mem_clock, insertMomenta, insertSpins, Fin.addCases_right]
  unfold ResidualClear
  simp_rw [e, Finset.eq_empty_iff_forall_notMem]

/-- On an ordered chart sample, the non-geometric admission condition is
exactly the separate residual exclusion check. -/
theorem admitted_sample_iff (A : Chart s μ shape) (c : Constants) (hband : ScalarClockBand A)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) :
    let p := insertMomenta c odd (A.momenta a) k
    let σ := insertSpins odd τ j
    Admitted A c odd n p σ ↔ ResidualClear c (r s.1) odd n p σ := by
  let p := insertMomenta c odd (A.momenta a) k
  let σ := insertSpins odd τ j
  refine ⟨residualClear A c odd n, fun hclear => ?_⟩
  refine ⟨⟨a, ha, (prefix_insert A c ha k).symm⟩, spin_insert_tt odd n j τ,
    fun i hi => spin_insert_scalar odd n j τ hi, ?_⟩
  ext i
  refine Fin.addCases (fun q => ?_) (fun m => ?_) i
  · have hp : Fin.castAdd n q ∈ prefixClock odd n :=
      Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩
    refine iff_of_true ?_ hp
    have h := (Set.ext_iff.mp (prefixClock_set odd n) (Fin.castAdd n q)).mp hp
    rcases h with ⟨l, hl⟩ | hi
    · rw [← hl]
      exact (tt_sample A c ha k j τ l).2.2
    · exact (scalar_sample A c hband ha k j τ hi).2.2
  · exact iff_of_false (hclear m) (prefixClock_tail odd n m)

private def scalarFits (c : Constants) {N : ℕ} (p : Shell N) (σ : Spins N)
    (a : Row) (l : Option (Fin N)) : Prop :=
  match l with | none => a.scalar = 0 | some i => σ i = sc ∧ c.length • p i = a.scalar

private theorem scalar_match_spin {N : ℕ} {σ : Spins N} {l : Option (Fin N)}
    {a : Row} {c : Constants} {p : Shell N} (h : scalarFits c p σ a l)
    {i : Fin N} (hi : l = some i) : σ i = sc := by
  rw [hi] at h
  exact h.1

private theorem range_eq_clockTT {c : Constants} {R : ℝ} {N : ℕ} {p : Shell N} {σ : Spins N}
    {i : Fin 16 ↪ Fin N} {l : Option (Fin N)}
    (htt : ∀ j, σ (i j) ≠ sc) (hscalar : ∀ k, l = some k → σ k = sc)
    (hset : {k | k ∈ clockParticles c R p σ} = range i ∪ {k | l = some k}) :
    range i = {k | k ∈ clockParticles c R p σ ∧ σ k ≠ sc} := by
  ext k
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(Set.ext_iff.mp hset _).mpr (Or.inl ⟨j, rfl⟩), htt j⟩
  · intro h
    rcases (Set.ext_iff.mp hset k).mp h.1 with hi | hl
    · exact hi
    · exact (h.2 (hscalar k hl)).elim

private theorem embeddings_range_eq {N : ℕ} {i j : Fin 16 ↪ Fin N}
    (h : range i ⊆ range j) : range i = range j := by
  let F := (Finset.univ : Finset (Fin 16)).map i
  let G := (Finset.univ : Finset (Fin 16)).map j
  have hF : (F : Set (Fin N)) = range i := by ext; simp [F]
  have hG : (G : Set (Fin N)) = range j := by ext; simp [G]
  have hFG : F ⊆ G := by
    intro k hk
    have hi : k ∈ range i := by rw [← hF]; exact hk
    have hj : k ∈ range j := h hi
    rwa [← hG] at hj
  have he : F = G := Finset.eq_of_subset_of_card_le hFG (by simp [F, G])
  rw [← hF, ← hG, he]

private theorem tt_order_unique (A : Chart s μ shape) (c : Constants) {N : ℕ}
    {p : Shell N} {i j : Fin 16 ↪ Fin N} {a a' : Row} {odd b : Bool}
    (ha : a ∈ A.domain odd) (ha' : a' ∈ A.domain b) (hr : range i = range j)
    (hi : ∀ k, c.length • p (i k) = (A.momenta a).1 k)
    (hj : ∀ k, c.length • p (j k) = (A.momenta a').1 k) : i = j := by
  let f (k : Fin 16) := ‖c.length • p (i k)‖
  let g (k : Fin 16) := ‖c.length • p (j k)‖
  have hfm : StrictMono f := by
    simp only [f, hi]
    exact (A.regular odd a ha).2.2.2.2.2.2.2.2.2.2.1
  have hgm : StrictMono g := by
    simp only [g, hj]
    exact (A.regular b a' ha').2.2.2.2.2.2.2.2.2.2.1
  have hrg : range f = range g := by
    change range ((fun k => ‖c.length • p k‖) ∘ i) =
      range ((fun k => ‖c.length • p k‖) ∘ j)
    rw [Set.range_comp, Set.range_comp, hr]
  have hfg : f = g := hfm.eq_of_range_eq hgm hrg
  apply Function.Embedding.ext
  intro k
  obtain ⟨l, hl⟩ : j k ∈ range i := hr.symm ▸ mem_range_self k
  have hh : f l = f k := by
    rw [show f l = g k by unfold f g; rw [hl], hfg]
  have hkl := hfm.injective hh
  simpa only [hkl] using hl

private theorem occupied_sample_read (A : Chart s μ shape) (c : Constants) (hA : ReadsTT A)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) {i : Fin 16 ↪ Fin (16 + scalarCount odd + n)}
    {l : Option (Fin (16 + scalarCount odd + n))} {a' : Row}
    (ha' : a' ∈ A.domain l.isSome)
    (htt : ∀ m, insertSpins odd τ j (i m) ≠ sc ∧
      c.length • insertMomenta c odd (A.momenta a) k (i m) = (A.momenta a').1 m)
    (hscalar : scalarFits c (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j) a' l)
    (hset : {m | m ∈ clockParticles c (r s.1) (insertMomenta c odd (A.momenta a) k)
      (insertSpins odd τ j)} = range i ∪ {m | l = some m}) :
    i = ttIndex odd n ∧ (a.frame, a.shape) = (a'.frame, a'.shape) ∧ l.isSome = odd := by
  have hr := range_eq_clockTT (fun m => (htt m).1) (fun _ h => scalar_match_spin hscalar h) hset
  have hinc : range (ttIndex odd n) ⊆ range i := by
    rw [hr]
    rintro _ ⟨m, rfl⟩
    exact ⟨(tt_sample A c ha k j τ m).2.2, (tt_sample A c ha k j τ m).1⟩
  have he := tt_order_unique A c ha ha' (embeddings_range_eq hinc)
    (fun m => (tt_sample A c ha k j τ m).2.1) (fun m => (htt m).2)
  have hm : (A.momenta a).1 = (A.momenta a').1 := by
    funext m
    exact ((tt_sample A c ha k j τ m).2.1.symm.trans (by rw [he, (htt m).2]))
  have hg := same_geometry A hA ha ha' hm
  have hs : l.isSome = odd := by
    have hy : a.shape = a'.shape := congrArg Prod.snd hg
    rw [← (A.regular l.isSome a' ha').2.2.2.1, ← hy]
    exact (A.regular odd a ha).2.2.2.1
  exact ⟨he.symm, hg, hs⟩

private theorem selection_scalar (A : Chart s μ shape) (c : Constants) (hband : ScalarClockBand A)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) {l : Option (Fin (16 + scalarCount odd + n))}
    (hodd : l.isSome = odd)
    (hclock : {i | i ∈ clockParticles c (r s.1) (insertMomenta c odd (A.momenta a) k)
      (insertSpins odd τ j)} = range (ttIndex odd n) ∪ {i | l = some i}) :
    l = scalarIndex odd n := by
  cases odd
  · cases l
    · simp [scalarIndex, scalarCount]
    · simp at hodd
  · let m : Fin (16 + scalarCount true + n) := Fin.castAdd n (Fin.natAdd 16 (0 : Fin 1))
    have hm : scalarIndex true n = some m := scalarIndex_true n
    have h := scalar_sample A c hband ha k j τ hm
    rcases (Set.ext_iff.mp hclock m).mp h.2.2 with ⟨u, hu⟩ | he
    · exact ((spin_insert_tt true n j τ u) (hu.symm ▸ h.1)).elim
    · exact he.trans hm.symm

/-- A relabelled copy of an admitted sample records its own scalar bit,
even if residual particles can carry a scalar with candidate clock frequency. -/
private def Witness (A : Chart s μ shape) (c : Constants) (b : Bool) {N : ℕ}
    (p : Shell N) (σ : Spins N) : Prop :=
  ∃ (i : Fin 16 ↪ Fin N) (l : Option (Fin N)) (a : Row),
    l.isSome = b ∧ a ∈ A.domain l.isSome ∧
    (∀ j, σ (i j) ≠ sc ∧ c.length • p (i j) = (A.momenta a).1 j) ∧
    scalarFits c p σ a l ∧
    {j | j ∈ clockParticles c (r s.1) p σ} = range i ∪ {j | l = some j}

private theorem admitted_witness (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ) {p σ}
    (h : Admitted A c odd n p σ) : Witness A c odd p σ := by
  obtain ⟨a, ha, he⟩ := h.image
  refine ⟨ttIndex odd n, scalarIndex odd n, a, scalarIndex_isSome odd n, ?_, ?_, ?_, ?_⟩
  · simpa only [scalarIndex_isSome] using ha
  · intro j
    exact ⟨h.tt j, (congrFun (congrArg Prod.fst he) j).symm⟩
  · unfold scalarFits
    rcases hl : scalarIndex odd n with - | i
    · have ht := congrArg Prod.snd he
      simpa only [prefixMomenta, hl, Option.elim_none, Chart.momenta, coordinates] using ht
    · constructor
      · exact h.scalar i hl
      · have ht := congrArg Prod.snd he
        simpa only [prefixMomenta, hl, Option.elim_some, Chart.momenta, coordinates] using ht.symm
  · rw [h.clock, prefixClock_set]

private theorem relabel_clock_set {N : ℕ} (c : Constants) (R : ℝ) {p : Shell N} {σ : Spins N}
    (π : Equiv.Perm (Fin N)) {i : Fin 16 ↪ Fin N} {l : Option (Fin N)}
    (h : {j | j ∈ clockParticles c R (p ∘ π) (σ ∘ π)} = range i ∪ {j | l = some j}) :
    {j | j ∈ clockParticles c R p σ} = range (i.trans π.toEmbedding) ∪ {j | l.map π = some j} := by
  ext k
  have hk := Set.ext_iff.mp h (π.symm k)
  have he : (π.symm k ∈ clockParticles c R (p ∘ π) (σ ∘ π)) ↔
      k ∈ clockParticles c R p σ := by
    simp only [mem_clock, Function.comp_apply, Equiv.apply_symm_apply]
  have hr : π.symm k ∈ range i ↔ k ∈ range (i.trans π.toEmbedding) := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, (congrArg π hm).trans (π.apply_symm_apply k)⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, π.injective (hm.trans (π.apply_symm_apply k).symm)⟩
  have hl : l = some (π.symm k) ↔ l.map π = some k := by
    cases l <;> simp [Equiv.eq_symm_apply]
  simpa only [mem_ofPred_eq, mem_union, he, hr, hl] using hk

private theorem witness_relabel (A : Chart s μ shape) (c : Constants) {b : Bool} {N : ℕ}
    {p : Shell N} {σ : Spins N} (π : Equiv.Perm (Fin N))
    (h : Witness A c b (p ∘ π) (σ ∘ π)) : Witness A c b p σ := by
  obtain ⟨i, l, a, hb, ha, htt, hl, hs⟩ := h
  refine ⟨i.trans π.toEmbedding, l.map π, a, ?_, ?_, htt, ?_, relabel_clock_set c _ π hs⟩
  · cases l <;> exact hb
  · cases l <;> exact ha
  · cases l <;> exact hl

private theorem shifted_witness (A : Chart s μ shape) (c : Constants) (b : Bool)
    {N : ℕ} {p : Shell N} {σ : Spins N}
    (h : ShiftedSupport (16 + scalarCount b) (Admitted A c b) p σ) : Witness A c b p σ := by
  obtain ⟨n, hN, π, hπ⟩ := h
  subst N
  apply witness_relabel A c π
  exact admitted_witness A c b n (by simpa only [Fin.cast_refl, Function.comp_id] using hπ)

private theorem sample_witness_parity (A : Chart s μ shape) (c : Constants) (hA : ReadsTT A)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis) {b : Bool}
    (h : Witness A c b (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j)) : b = odd := by
  obtain ⟨i, l, a', hb, ha', htt, hscalar, hset⟩ := h
  exact hb.symm.trans (occupied_sample_read A c hA ha k j τ ha' htt hscalar hset).2.2

private theorem sample_witness_admitted (A : Chart s μ shape) (c : Constants) (hA : ReadsTT A)
    (hband : ScalarClockBand A) {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ}
    (k : Shell n) (j : Spins n) (τ : Fin 16 → Axis × Axis) {b : Bool}
    (h : Witness A c b (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j)) :
    Admitted A c odd n (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j) := by
  obtain ⟨i, l, a', _, ha', htt, hscalar, hset⟩ := h
  obtain ⟨hi, _, hodd⟩ := occupied_sample_read A c hA ha k j τ ha' htt hscalar hset
  subst i
  have hl := selection_scalar A c hband ha k j τ hodd hset
  rw [hl, ← prefixClock_set] at hset
  have he : clockParticles c (r s.1) (insertMomenta c odd (A.momenta a) k)
      (insertSpins odd τ j) = prefixClock odd n := by
    ext i
    exact Set.ext_iff.mp hset i
  exact ⟨⟨a, ha, (prefix_insert A c ha k).symm⟩, spin_insert_tt odd n j τ,
    fun _ => spin_insert_scalar odd n j τ, he⟩

/-- Permutation screening on each point of the original ordered sample.
The unlike-parity test permits arbitrary values in the residual slots. -/
theorem sample_screen (A : Chart s μ shape) (c : Constants) (hA : ReadsTT A)
    (hband : ScalarClockBand A) {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ}
    (k : Shell n) (j : Spins n) (τ : Fin 16 → Axis × Axis) :
    let p := insertMomenta c odd (A.momenta a) k
    let σ := insertSpins odd τ j
    (∀ π : Equiv.Perm (Fin (16 + scalarCount odd + n)),
      Admitted A c odd n (p ∘ π) (σ ∘ π) → Admitted A c odd n p σ) ∧
    ¬ ShiftedSupport (16 + scalarCount (!odd)) (Admitted A c (!odd)) p σ := by
  constructor
  · intro π hπ
    exact sample_witness_admitted A c hA hband ha k j τ
      (witness_relabel A c π (admitted_witness A c odd n hπ))
  · intro h
    have he := sample_witness_parity A c hA ha k j τ (shifted_witness A c (!odd) h)
    cases odd <;> simp at he

section Opening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : QG.Canonical.BH.IdleLaw.Opening B s}

private theorem sample_selected (hband : ScalarClockBand P.polygonChart) {odd : Bool} {a : Row}
    (ha : a ∈ P.polygonChart.domain odd) {n : ℕ} (k : Shell n) (j : Spins n)
    (τ : Fin 16 → Axis × Axis)
    (h : Admitted P.polygonChart c odd n (insertMomenta c odd (P.polygonChart.momenta a) k)
      (insertSpins odd τ j)) : SelectedAt (P := P) odd n a k j τ := by
  refine ⟨ttIndex odd n, scalarIndex odd n, scalarIndex_isSome odd n,
    fun m => ⟨(tt_sample _ c ha k j τ m).1, (tt_sample _ c ha k j τ m).2.1⟩, ?_, ?_⟩
  · rcases hl : scalarIndex odd n with - | m
    · have he : odd = false := by rw [← scalarIndex_isSome odd n, hl]; rfl
      subst odd
      exact (P.polygonChart.regular false a ha).2.2.2.2.1
    · exact ⟨(scalar_sample _ c hband ha k j τ hl).1, (scalar_sample _ c hband ha k j τ hl).2.1⟩
  · rw [h.clock, prefixClock_set]

/-- Direct supplier for the existing physical embedding assembly. -/
theorem screen (hA : ReadsTT P.polygonChart) (hband : ScalarClockBand P.polygonChart) :
    Screen (P := P) (Admitted P.polygonChart c) := by
  refine ⟨fun odd n _ _ h => occupied P.polygonChart c odd n h, ?_⟩
  intro odd n
  refine ae_of_all _ fun a ha => ae_of_all _ fun k j τ => ?_
  have h := sample_screen P.polygonChart c hA hband ha k j τ
  exact ⟨h.1, h.2, fun h' => sample_selected hband ha k j τ h'⟩

end Opening


/-- Two admitted presentations can permute only the tail. The TT
prefix is ordered by the actual strictly increasing norms. -/
theorem uniquePlacement (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ)
    {p : Shell (16 + scalarCount odd + n)} {σ : Spins (16 + scalarCount odd + n)}
    (π : Equiv.Perm (Fin (16 + scalarCount odd + n))) (h : Admitted A c odd n p σ)
    (h' : Admitted A c odd n (p ∘ π) (σ ∘ π)) : fixCarrier π := by
  let i := ttIndex odd n
  let l := scalarIndex odd n
  have hc : {k | k ∈ clockParticles c (r s.1) p σ} = range i ∪ {k | l = some k} := by
    rw [h.clock, prefixClock_set]
  have hc' : {k | k ∈ clockParticles c (r s.1) (p ∘ π) (σ ∘ π)} =
      range i ∪ {k | l = some k} := by rw [h'.clock, prefixClock_set]
  have hs := relabel_clock_set c (r s.1) π hc'
  have hspin (m) (hm : l.map π = some m) : σ m = sc := by
    cases hl : l with
    | none => simp [hl] at hm
    | some j =>
      have he : π j = m := by simpa only [hl, Option.map_some, Option.some.injEq] using hm
      exact he ▸ h'.scalar j hl
  have htt (j : Fin 16) : σ ((i.trans π.toEmbedding) j) ≠ sc := h'.tt j
  have hr := (range_eq_clockTT h.tt h.scalar hc).trans
    (range_eq_clockTT htt hspin hs).symm
  obtain ⟨a, ha, eq⟩ := h.image
  obtain ⟨a', ha', eq'⟩ := h'.image
  have he := tt_order_unique A c ha ha' hr
    (fun j => (congrFun (congrArg Prod.fst eq) j).symm)
    (fun j => (congrFun (congrArg Prod.fst eq') j).symm)
  have hm {m} (hl : l = some m) : π m = m := by
    have hm' : l.map π = some (π m) := by simp [hl]
    have htag : π m ∈ clockParticles c (r s.1) p σ :=
      (Set.ext_iff.mp hs _).mpr (Or.inr hm')
    rcases (Set.ext_iff.mp hc _).mp htag with ⟨j, hj⟩ | hl'
    · exact (h.tt j (hj.symm ▸ hspin _ hm')).elim
    · exact Option.some.inj (hl'.symm.trans hl)
  intro q
  refine Fin.addCases (fun j => ?_) (fun j => ?_) q
  · exact congrFun (congrArg DFunLike.coe he.symm) j
  · have hj : 0 < scalarCount odd := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hzero : j = ⟨0, hj⟩ := by
      cases odd
      · exact j.elim0
      · exact @Subsingleton.elim (Fin 1) _ _ _
    subst j
    exact hm (by simp [l, scalarIndex, hj])

end QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen
