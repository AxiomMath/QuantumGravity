import QG.Canonical.BlackHoles.PartnerPorts
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

/-! Integer frequencies for the angular partner, the two signs, and the
complementary setting digits. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.PartnerPorts
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

open private width width_mul_eps width_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

variable {s : IdleLaw.Setting}

/-- The coarse integer scale, digit step, and the width budget for one
complete digit band. -/
structure PartnerPortIntegers (s : IdleLaw.Setting) where
  band : ℕ
  step : ℕ
  base : 2 ≤ codeBase s
  band_pos : 0 < band
  step_pos : 0 < step
  digit_fit : step * codeBase s ≤ band

private def anchor (K b : ℕ) : ℕ := (2 * b) * K

private def fixedBand (i : Fin 8) : ℕ := if i.val = 7 then 13 else i.val + 1

private def digitBand {pairs : ℕ} (j : Fin pairs) (first : Bool) : ℕ :=
  14 + 2 * j.val + if first then 1 else 0

private def digitTotal (K : ℕ) {pairs : ℕ} (j : Fin pairs) : ℕ :=
  anchor K (digitBand j true) + (anchor K (digitBand j false) + K)

/-- The concrete integer layout. Fixed bands use the first seven band
numbers and band thirteen. Each digit pair has two later bands. -/
def partnerPortLayout (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
    (hc : code < (codeBase s) ^ pairs) : PartnerPorts.Layout s pairs where
  angularLines := fun i => anchor g.band (i.val + 1)
  singletLines := fun i => anchor g.band (i.val + 3)
  unsplit := anchor g.band 13
  split := fun i => anchor g.band (i.val + 6)
  splitPrice := by simp [anchor]; omega
  code := code
  base := g.base
  codeBound := hc
  digitStart := fun j => anchor g.band (digitBand j true)
  digitStep := fun _ => g.step
  digitSum := digitTotal g.band
  topPair := ⟨pairs - 1, by omega⟩

private abbrev PortRole (pairs : ℕ) := Fin 8 ⊕ (Fin pairs × Bool)

private def roleBand {pairs : ℕ} : PortRole pairs → ℕ
  | .inl i => fixedBand i
  | .inr (j, b) => digitBand j b

private theorem fixedBand_range (i : Fin 8) : 1 ≤ fixedBand i ∧ fixedBand i ≤ 13 := by
  have hi := i.isLt
  unfold fixedBand
  split <;> omega

private theorem digitBand_range {pairs : ℕ} (j : Fin pairs) (b : Bool) :
    14 ≤ digitBand j b ∧ digitBand j b ≤ 15 + 2 * pairs := by
  have hj := j.isLt
  cases b <;> simp [digitBand] <;> omega

private theorem roleBand_injective (pairs : ℕ) : Function.Injective (@roleBand pairs) := by
  intro a b h
  rcases a with i | ⟨i, a⟩ <;> rcases b with j | ⟨j, b⟩
  · congr 1
    apply Fin.ext
    change fixedBand i = fixedBand j at h
    have hi := i.isLt
    have hj := j.isLt
    unfold fixedBand at h
    split at h <;> split at h <;> omega
  · change fixedBand i = digitBand j b at h
    have hi := (fixedBand_range i).2
    have hj := (digitBand_range j b).1
    omega
  · change digitBand i a = fixedBand j at h
    have hi := (digitBand_range i a).1
    have hj := (fixedBand_range j).2
    omega
  · change digitBand i a = digitBand j b at h
    cases a <;> cases b <;> simp [digitBand] at h ⊢ <;> omega

private theorem roleBand_range {pairs : ℕ} (a : PortRole pairs) :
    1 ≤ roleBand a ∧ roleBand a ≤ 15 + 2 * pairs := by
  rcases a with i | ⟨j, b⟩
  · exact ⟨(fixedBand_range i).1, (fixedBand_range i).2.trans (by omega)⟩
  · exact ⟨(digitBand_range j b).1.trans' (by decide), (digitBand_range j b).2⟩

private def allFixedRoles (odd : Bool) : List (Fin 8) :=
  [0, 1, 2, 3, 4] ++ if odd then [5, 6] else [7]

private def digitRoles (pairs : ℕ) : List (PortRole pairs) :=
  (List.finRange pairs).flatMap fun j => [.inr (j, true), .inr (j, false)]

private def portRoles (pairs : ℕ) (odd : Bool) : List (PortRole pairs) :=
  (allFixedRoles odd).map Sum.inl ++ digitRoles pairs

private theorem digitRoles_nodup (pairs : ℕ) : (digitRoles pairs).Nodup := by
  rw [digitRoles, List.nodup_flatMap]
  refine ⟨fun j _ => by simp, (List.nodup_finRange pairs).imp ?_⟩
  intro i j hij a hi hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with h | h <;> exact hij (congrArg Prod.fst (Sum.inr.inj h))

private theorem portRoles_nodup (pairs : ℕ) (odd : Bool) : (portRoles pairs odd).Nodup := by
  rw [portRoles, List.nodup_append]
  refine ⟨?_, digitRoles_nodup pairs, ?_⟩
  · exact (show (allFixedRoles odd).Nodup by cases odd <;> decide).map Sum.inl_injective
  · intro a ha b hb he
    subst b
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hb
    simp at hj

variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs)

private def roleLine : PortRole pairs → ℕ
  | .inl i => anchor g.band (fixedBand i)
  | .inr (j, true) => (partnerPortLayout g hp hc).first j
  | .inr (j, false) => (partnerPortLayout g hp hc).second j

private theorem digitOffset_le (j : Fin pairs) :
    g.step * ((code / (codeBase s) ^ j.val) % codeBase s) ≤ g.band :=
  (Nat.mul_le_mul_left _ (Nat.mod_lt _ (by have := g.base; omega)).le).trans g.digit_fit

theorem partnerPortLayout_pair_sum (j : Fin pairs) :
    (partnerPortLayout g hp hc).first j + (partnerPortLayout g hp hc).second j =
      (partnerPortLayout g hp hc).digitSum j := by
  have h := digitOffset_le g (code := code) j
  unfold Layout.second
  have hle : (partnerPortLayout g hp hc).first j ≤ (partnerPortLayout g hp hc).digitSum j := by
    change anchor g.band (digitBand j true) +
      g.step * ((code / (codeBase s)^j.val) % codeBase s) ≤ digitTotal g.band j
    unfold digitTotal
    omega
  omega

private theorem roleLine_interval (a : PortRole pairs) :
    anchor g.band (roleBand a) ≤ roleLine g hp hc a ∧
      roleLine g hp hc a ≤ anchor g.band (roleBand a) + g.band := by
  rcases a with i | ⟨j, b⟩
  · exact ⟨le_rfl, Nat.le_add_right _ _⟩
  · have h := digitOffset_le g (code := code) j
    cases b
    · change anchor g.band (digitBand j false) ≤ (partnerPortLayout g hp hc).second j ∧
        (partnerPortLayout g hp hc).second j ≤ anchor g.band (digitBand j false) + g.band
      have he := partnerPortLayout_pair_sum g hp hc j
      change anchor g.band (digitBand j true) +
        g.step * ((code / (codeBase s)^j.val) % codeBase s) +
        (partnerPortLayout g hp hc).second j = digitTotal g.band j at he
      unfold digitTotal at he
      omega
    · change anchor g.band (digitBand j true) ≤ anchor g.band (digitBand j true) +
        g.step * ((code / (codeBase s)^j.val) % codeBase s) ∧
        anchor g.band (digitBand j true) + g.step * ((code / (codeBase s)^j.val) % codeBase s) ≤
          anchor g.band (digitBand j true) + g.band
      omega

private theorem roleLine_order {a b : PortRole pairs} (hab : roleBand a < roleBand b) :
    roleLine g hp hc a + g.band ≤ roleLine g hp hc b := by
  have hanchor : anchor g.band (roleBand a) + 2 * g.band ≤ anchor g.band (roleBand b) := by
    unfold anchor
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ha := (roleLine_interval g hp hc a).2
  have hb := (roleLine_interval g hp hc b).1
  omega

private theorem roleLine_injective : Function.Injective (roleLine g hp hc) := by
  intro a b h
  apply roleBand_injective pairs
  rcases lt_trichotomy (roleBand a) (roleBand b) with hab | hab | hab
  · have := roleLine_order g hp hc hab
    have := g.band_pos
    omega
  · exact hab
  · have := roleLine_order g hp hc hab
    have := g.band_pos
    omega

private theorem lineList_roles (a : PartnerFrame.Signs) :
    (partnerPortLayout g hp hc).lineList a =
      (portRoles pairs a.2).map (roleLine g hp hc) := by
  let L := partnerPortLayout g hp hc
  have hd : (List.ofFn (fun j : Fin pairs => [L.first j, L.second j])).flatten =
      (digitRoles pairs).map (roleLine g hp hc) := by
    simp only [digitRoles, List.ofFn_eq_map, List.flatMap, List.map_flatten, List.map_map]
    rfl
  have ha : List.ofFn L.angularLines ++ List.ofFn L.singletLines ++
      (if a.2 then List.ofFn L.split else [L.unsplit]) =
      ((allFixedRoles a.2).map Sum.inl).map (roleLine g hp hc) := by
    rcases a with ⟨_, b⟩
    cases b <;> rfl
  change ((List.ofFn L.angularLines ++ List.ofFn L.singletLines ++
      (if a.2 then List.ofFn L.split else [L.unsplit])) ++
      (List.ofFn (fun j : Fin pairs => [L.first j, L.second j])).flatten) = _
  rw [ha, hd, portRoles, List.map_append]

theorem partnerPortLayout_nodup (a : PartnerFrame.Signs) :
    ((partnerPortLayout g hp hc).lineList a).Nodup := by
  rw [lineList_roles]
  exact (portRoles_nodup pairs a.2).map (roleLine_injective g hp hc)

theorem partnerPortLayout_digit_positive (j : Fin pairs) :
    0 < (partnerPortLayout g hp hc).second j := by
  have h := (roleLine_interval g hp hc (.inr (j, false))).1
  have hpos : 0 < anchor g.band (digitBand j false) :=
    Nat.mul_pos (by have := (digitBand_range j false).1; omega) g.band_pos
  exact hpos.trans_le h

/-- The union of the occupied line sets of the two particle-parity choices. -/
def partnerPortLines : Finset ℕ :=
  Finset.univ.image (roleLine g hp hc)

theorem partnerPortLayout_line_mem (a : PartnerFrame.Signs) {l : ℕ}
    (hl : l ∈ (partnerPortLayout g hp hc).lineList a) : l ∈ partnerPortLines g hp hc := by
  rw [lineList_roles] at hl
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hl
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

theorem partnerPortLayout_top_mem : (partnerPortLayout g hp hc).topLine ∈ partnerPortLines g hp hc :=
  Finset.mem_image.mpr ⟨.inr ((partnerPortLayout g hp hc).topPair, true), Finset.mem_univ _, rfl⟩

theorem partnerPortLayout_highest {l : ℕ} (hl : l ∈ partnerPortLines g hp hc) :
    l ≤ (partnerPortLayout g hp hc).topLine := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  let t : PortRole pairs := .inr ((partnerPortLayout g hp hc).topPair, true)
  change roleLine g hp hc i ≤ roleLine g hp hc t
  have hband : roleBand i ≤ roleBand t := by
    rcases i with i | ⟨j, b⟩
    · have hi := (fixedBand_range i).2
      change fixedBand i ≤ 14 + 2 * (pairs - 1) + 1
      omega
    · have hj := j.isLt
      change digitBand j b ≤ 14 + 2 * (pairs - 1) + 1
      cases b <;> simp [digitBand] <;> omega
  rcases lt_or_eq_of_le hband with h | h
  · have := roleLine_order g hp hc h
    omega
  · rw [roleBand_injective pairs h]

/-- Distinct occupied lines are separated by at least one coarse band. -/
theorem partnerPortLayout_integer_gap {l k : ℕ} (hl : l ∈ partnerPortLines g hp hc)
    (hk : k ∈ partnerPortLines g hp hc) (hne : l ≠ k) :
    l + g.band ≤ k ∨ k + g.band ≤ l := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
  rcases lt_trichotomy (roleBand i) (roleBand j) with h | h | h
  · exact Or.inl (roleLine_order g hp hc h)
  · exact False.elim (hne (congrArg (roleLine g hp hc) (roleBand_injective pairs h)))
  · exact Or.inr (roleLine_order g hp hc h)

theorem partnerPortLayout_integer_bounds {l : ℕ} (hl : l ∈ partnerPortLines g hp hc) :
    2 * g.band ≤ l ∧ l ≤ (2 * (15 + 2 * pairs) + 1) * g.band := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨hlo, hhi⟩ := roleBand_range i
  obtain ⟨hi, hj⟩ := roleLine_interval g hp hc i
  constructor
  · exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * roleBand i)).trans hi
  · refine hj.trans ?_
    unfold anchor
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _


/-- The occupied index depends only on the coarse band and pair count. -/
def partnerPortGridPrice (K pairs : ℕ) : ℕ :=
  56 * K + ∑ j : Fin pairs, digitTotal K j

private def portIndexHom : IdleLaw.Word →+ ℕ where
  toFun := index
  map_zero' := by simp [index]
  map_add' := index_add

private theorem portIndex_single (a : IdleLaw.Bin) :
    portIndexHom (Finsupp.single a 1) = a.2 := by
  change index (Finsupp.single a 1) = a.2
  simp [index]

/-- Complementary digits and the equal sign split fix the price of every
encoded word in the angular support for the setting. -/
theorem partnerPortLayout_encode_index (a : PartnerFrame.Signs) (ν : IdleLaw.Word)
    (σ : Equiv.Perm (Fin 3)) (hν : (partnerPortLayout g hp hc).angularWord ν) :
    index ((partnerPortLayout g hp hc).encode a ν σ) = partnerPortGridPrice g.band pairs := by
  let L := partnerPortLayout g hp hc
  have hang : portIndexHom ν = 6 * g.band := by
    obtain ⟨_, _, i, j, rfl⟩ := hν
    rw [map_add, portIndex_single, portIndex_single]
    change anchor g.band 1 + anchor g.band 2 = _
    simp [anchor]
    omega
  have hsinglet : portIndexHom (L.singletWord a.1 σ) = 24 * g.band := by
    rcases a with ⟨b, _⟩
    cases b <;>
      simp [Layout.singletWord, mono, portIndex_single, Fin.sum_univ_succ,
        L, partnerPortLayout, anchor] <;> omega
  have hsign : portIndexHom (L.signWord a.2) = 26 * g.band := by
    rcases a with ⟨_, b⟩
    cases b <;> simp [Layout.signWord, mono, portIndex_single, L, partnerPortLayout, anchor]
    omega
  have hdigits : portIndexHom L.codeWord = ∑ j : Fin pairs, digitTotal g.band j := by
    unfold Layout.codeWord
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_add]
    unfold mono
    rw [portIndex_single, portIndex_single]
    exact partnerPortLayout_pair_sum g hp hc j
  change portIndexHom (ν + L.singletWord a.1 σ + L.signWord a.2 + L.codeWord) = _
  rw [map_add, map_add, map_add, hang, hsinglet, hsign, hdigits]
  unfold partnerPortGridPrice
  omega

theorem partnerPortLayout_occupied_price {μ : MeasureTheory.Measure Mat3}
    (D : PartnerFrame.Data s μ) (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
    (hangle : ∀ j ν, ν ∈ (angle j).support → (partnerPortLayout g hp hc).angularWord ν)
    {ν : IdleLaw.Word} (hν : ν ∈ occupiedWords (partnerPortLayout g hp hc) D angle) :
    mass s (index ν) = mass s (partnerPortGridPrice g.band pairs) := by
  obtain ⟨j, _, hν⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨u, hu, hν⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hν
  rw [partnerPortLayout_encode_index g hp hc _ _ _ (hangle _ _ hu)]


/-- The digit-scale energy before rounding to grid units. -/
def partnerPortDigitScale (s : IdleLaw.Setting) : ℝ := (r s.1) ^ (-1/10 : ℝ)

/-- A uniform constant for the physical windows at a fixed pair count. -/
def partnerPortWindowConstant (pairs : ℕ) : ℝ := 2 * (15 + 2 * (pairs : ℝ)) + 2

/-- Rounding bounds for the coarse and digit integers on the physical grid. -/
structure PartnerPortScales {s : IdleLaw.Setting} (g : PartnerPortIntegers s) : Prop where
  spacing_pos : 0 < spacing s
  band : (g.band : ℝ) * spacing s ∈ Set.Icc (bandScale s / 2) (bandScale s)
  digit : (g.step : ℝ) * spacing s ∈
    Set.Icc (partnerPortDigitScale s / 2) (partnerPortDigitScale s)

private theorem partnerPortWindowConstant_ge_two (pairs : ℕ) :
    2 ≤ partnerPortWindowConstant pairs := by
  unfold partnerPortWindowConstant
  linarith [Nat.cast_nonneg (α := ℝ) pairs]

theorem partnerPortWindowConstant_gt_one (pairs : ℕ) :
    1 < partnerPortWindowConstant pairs :=
  (by norm_num : (1 : ℝ) < 2).trans_le (partnerPortWindowConstant_ge_two pairs)

private theorem bandScale_nonneg (s : IdleLaw.Setting) : 0 ≤ bandScale s := by
  unfold bandScale r
  positivity

private theorem partnerPortDigitScale_nonneg (s : IdleLaw.Setting) :
    0 ≤ partnerPortDigitScale s := by
  unfold partnerPortDigitScale r
  positivity

/-- The grid window is exactly the open cell of its frequency center. -/
theorem partnerPortBand_eq_cell (d : Mesh s) (hs : 0 < spacing s) (l : ℕ) :
    portBand d l = Set.Ioo (mass s l - spacing s / 2) (mass s l + spacing s / 2) := by
  ext x
  have hw := width_pos d hs
  have he := width_mul_eps d hs
  change (-(1 + d.ε) / 2 < (x - mass s l) / width d ∧
      (x - mass s l) / width d < (1 + d.ε) / 2) ↔
    (mass s l - spacing s / 2 < x ∧ x < mass s l + spacing s / 2)
  rw [lt_div_iff₀ hw, div_lt_iff₀ hw]
  rw [show -(1 + d.ε) / 2 * width d = -(width d * (1 + d.ε)) / 2 by ring,
    show (1 + d.ε) / 2 * width d = (width d * (1 + d.ε)) / 2 by ring, he]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem partnerPort_spacing_le_band (h : PartnerPortScales g) :
    spacing s ≤ (g.band : ℝ) * spacing s := by
  have hb : (1 : ℝ) ≤ g.band := by exact_mod_cast g.band_pos
  simpa using mul_le_mul_of_nonneg_right hb h.spacing_pos.le

theorem partnerPortLayout_digit_resolution (h : PartnerPortScales g) (j : Fin pairs) :
    ((partnerPortLayout g hp hc).digitStep j : ℝ) * spacing s ∈
      Set.Icc (partnerPortDigitScale s / partnerPortWindowConstant pairs)
        (partnerPortWindowConstant pairs * partnerPortDigitScale s) := by
  change (g.step : ℝ) * spacing s ∈ _
  have hC := partnerPortWindowConstant_ge_two pairs
  have hd := partnerPortDigitScale_nonneg s
  refine ⟨?_, ?_⟩
  · exact (div_le_div_of_nonneg_left hd (by norm_num) hC).trans h.digit.1
  · exact h.digit.2.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ partnerPortWindowConstant pairs - 1) hd])

theorem partnerPortLayout_bands (d : Mesh s) (h : PartnerPortScales g) {l : ℕ}
    (hl : l ∈ partnerPortLines g hp hc) :
    portBand d l ⊆ Set.Icc (bandScale s / partnerPortWindowConstant pairs)
      (partnerPortWindowConstant pairs * bandScale s) := by
  intro x hx
  rw [partnerPortBand_eq_cell d h.spacing_pos] at hx
  obtain ⟨hlo, hhi⟩ := partnerPortLayout_integer_bounds g hp hc hl
  have hlo' : 2 * (g.band : ℝ) ≤ l := by exact_mod_cast hlo
  have hhi' : (l : ℝ) ≤ (partnerPortWindowConstant pairs - 1) * g.band := by
    rw [show partnerPortWindowConstant pairs - 1 = 2 * (15 + 2 * (pairs : ℝ)) + 1 by
      unfold partnerPortWindowConstant
      ring]
    exact_mod_cast hhi
  have hleft : 2 * ((g.band : ℝ) * spacing s) ≤ mass s l := by
    unfold IdleLaw.mass
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlo' h.spacing_pos.le
  have hright : mass s l ≤ (partnerPortWindowConstant pairs - 1) * ((g.band : ℝ) * spacing s) := by
    unfold IdleLaw.mass
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi' h.spacing_pos.le
  have hS := partnerPort_spacing_le_band g h
  have hband₀ : 0 ≤ (g.band : ℝ) * spacing s := mul_nonneg (Nat.cast_nonneg _) h.spacing_pos.le
  have hC := partnerPortWindowConstant_ge_two pairs
  refine ⟨?_, ?_⟩
  · refine (div_le_div_of_nonneg_left (bandScale_nonneg s) (by norm_num) hC).trans ?_
    linarith [hx.1, h.band.1]
  · have h₁ : x ≤ partnerPortWindowConstant pairs * ((g.band : ℝ) * spacing s) := by
      rw [sub_mul, one_mul] at hright
      linarith [hx.2]
    exact h₁.trans (mul_le_mul_of_nonneg_left h.band.2 (by linarith))

theorem partnerPortLayout_separated (d : Mesh s) (h : PartnerPortScales g)
    {l k : ℕ} (hl : l ∈ partnerPortLines g hp hc) (hk : k ∈ partnerPortLines g hp hc) (hne : l ≠ k) :
    Disjoint (portBand d l) (portBand d k) ∧
      bandScale s / partnerPortWindowConstant pairs ≤ |mass s l - mass s k| := by
  have hdist : (g.band : ℝ) * spacing s ≤ |mass s l - mass s k| := by
    rcases partnerPortLayout_integer_gap g hp hc hl hk hne with hgap | hgap
    · have hh : (l : ℝ) + g.band ≤ k := by exact_mod_cast hgap
      have hh := mul_le_mul_of_nonneg_right hh h.spacing_pos.le
      rw [add_mul] at hh
      unfold IdleLaw.mass
      rw [abs_of_nonpos (by linarith [mul_nonneg (Nat.cast_nonneg g.band) h.spacing_pos.le])]
      linarith
    · have hh : (k : ℝ) + g.band ≤ l := by exact_mod_cast hgap
      have hh := mul_le_mul_of_nonneg_right hh h.spacing_pos.le
      rw [add_mul] at hh
      unfold IdleLaw.mass
      rw [abs_of_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg g.band) h.spacing_pos.le])]
      linarith
  have hS := (partnerPort_spacing_le_band g h).trans hdist
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    rw [partnerPortBand_eq_cell d h.spacing_pos] at hx hy
    have hlt : |mass s l - mass s k| < spacing s :=
      abs_lt.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    exact (not_lt_of_ge hS) hlt
  · exact (div_le_div_of_nonneg_left (bandScale_nonneg s) (by norm_num)
      (partnerPortWindowConstant_ge_two pairs)).trans (h.band.1.trans hdist)

private theorem mass_floor_margin {X : ℝ} (hs : 0 < spacing s) (hX : 2 * spacing s ≤ X) :
    (⌊X / spacing s⌋₊ : ℝ) * spacing s ∈ Set.Icc (X / 2) X := by
  have hn : 0 ≤ X / spacing s := div_nonneg (by linarith) hs.le
  refine ⟨?_, (le_div_iff₀ hs).mp (Nat.floor_le hn)⟩
  have hl := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (X / spacing s))
  rw [add_mul, one_mul] at hl
  linarith

private theorem partnerPortDigitScale_le_bandScale (hr : 1 ≤ r s.1) :
    partnerPortDigitScale s ≤ bandScale s :=
  Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

private theorem partnerPortDigitScale_mul_sqrt (hr : 0 < r s.1) :
    partnerPortDigitScale s * Real.sqrt (r s.1) = bandScale s := by
  unfold partnerPortDigitScale bandScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
  norm_num

/-- Use the actual integer floors for both scales. The digit window fits
in one coarse band even at the largest base digit. -/
def roundedPartnerPortIntegers (hr : 4 ≤ r s.1) (hs : 0 < spacing s)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2) : PartnerPortIntegers s where
  band := ⌊bandScale s / spacing s⌋₊
  step := ⌊partnerPortDigitScale s / spacing s⌋₊
  base := by
    unfold codeBase
    apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
    norm_num
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hr)
  band_pos := by
    have h := (mass_floor_margin hs (show 2 * spacing s ≤ bandScale s from
      (by linarith : 2 * spacing s ≤ partnerPortDigitScale s).trans
        (partnerPortDigitScale_le_bandScale (by linarith : 1 ≤ r s.1)))).1
    have hpos : 0 < bandScale s / 2 := by
      unfold bandScale
      have hr' : 0 < r s.1 := by linarith
      positivity
    have hn := hpos.trans_le h
    exact_mod_cast pos_of_mul_pos_left hn hs.le
  step_pos := by
    have h := (mass_floor_margin hs (show 2 * spacing s ≤ partnerPortDigitScale s by linarith)).1
    have hpos : 0 < partnerPortDigitScale s / 2 := by
      unfold partnerPortDigitScale
      have hr' : 0 < r s.1 := by linarith
      positivity
    have hn := hpos.trans_le h
    exact_mod_cast pos_of_mul_pos_left hn hs.le
  digit_fit := by
    apply (Nat.le_floor_iff (div_nonneg (bandScale_nonneg s) hs.le)).mpr
    rw [Nat.cast_mul]
    have ha : (⌊partnerPortDigitScale s / spacing s⌋₊ : ℝ) ≤ partnerPortDigitScale s / spacing s :=
      Nat.floor_le (div_nonneg (partnerPortDigitScale_nonneg s) hs.le)
    have hb : (codeBase s : ℝ) ≤ Real.sqrt (r s.1) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    calc
      _ ≤ (partnerPortDigitScale s / spacing s) * Real.sqrt (r s.1) :=
        mul_le_mul ha hb (Nat.cast_nonneg _) (div_nonneg (partnerPortDigitScale_nonneg s) hs.le)
      _ = bandScale s / spacing s := by
        rw [div_mul_eq_mul_div, partnerPortDigitScale_mul_sqrt (by linarith)]

theorem roundedPartnerPortScales (hr : 4 ≤ r s.1) (hs : 0 < spacing s)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2) :
    PartnerPortScales (roundedPartnerPortIntegers hr hs hgrid) where
  spacing_pos := hs
  band := mass_floor_margin hs ((by linarith : 2 * spacing s ≤ partnerPortDigitScale s).trans
    (partnerPortDigitScale_le_bandScale (by linarith)))
  digit := mass_floor_margin hs (by linarith)

/-- An explicit large-radius margin. It holds on the active key range
because that range gives total mass at least a third of the radius. -/
theorem partnerPort_mesh_spacing_margin (hr : 4096 ≤ r s.1) (hR : r s.1 / 3 ≤ s.2.1) :
    0 < spacing s ∧ spacing s ≤ partnerPortDigitScale s / 2 := by
  have hr' : 0 < r s.1 := by linarith
  have hR' : 0 < s.2.1 := by linarith
  have hlog : 1 ≤ Real.log s.2.1 := (Real.le_log_iff_exp_le hR').mpr
    (by linarith [Real.exp_one_lt_d9])
  have hlength : 1 ≤ length₂ s := by
    unfold length₂
    nlinarith [sq_nonneg (Real.log s.2.1 - 1)]
  have hden : r s.1 / 3 ≤ s.2.1 * length₂ s := by
    exact hR.trans (by nlinarith [mul_nonneg hR'.le (sub_nonneg.mpr hlength)])
  have hden' : 0 < s.2.1 * length₂ s := mul_pos hR' (by linarith)
  refine ⟨div_pos (by positivity) hden', ?_⟩
  have hgeom : (48 : ℝ) ≤ r s.1 * partnerPortDigitScale s := by
    have hroot : (64 : ℝ) ≤ Real.sqrt (r s.1) :=
      (Real.le_sqrt (by norm_num) hr'.le).mpr (by norm_num; exact hr)
    calc
      48 ≤ Real.sqrt (r s.1) := by linarith
      _ = (r s.1) ^ (1/2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (r s.1) ^ (9/10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = r s.1 * partnerPortDigitScale s := by
        unfold partnerPortDigitScale
        calc
          _ = (r s.1) ^ ((1 : ℝ) + (-1/10 : ℝ)) := by norm_num
          _ = _ := by rw [Real.rpow_add hr', Real.rpow_one]
  calc
    spacing s = 2 * Real.pi / (s.2.1 * length₂ s) := rfl
    _ ≤ 8 / (s.2.1 * length₂ s) := by
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hden'.le
    _ ≤ 8 / (r s.1 / 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 24 / r s.1 := by ring
    _ ≤ partnerPortDigitScale s / 2 := (div_le_iff₀ hr').mpr (by nlinarith)

/-- An unconditional grid choice once the explicit large-radius and total
mass margins hold. -/
def largePartnerPortIntegers (hr : 4096 ≤ r s.1) (hR : r s.1 / 3 ≤ s.2.1) :
    PartnerPortIntegers s :=
  roundedPartnerPortIntegers (by linarith) (partnerPort_mesh_spacing_margin hr hR).1
    (partnerPort_mesh_spacing_margin hr hR).2

theorem largePartnerPortScales (hr : 4096 ≤ r s.1) (hR : r s.1 / 3 ≤ s.2.1) :
    PartnerPortScales (largePartnerPortIntegers hr hR) :=
  roundedPartnerPortScales _ _ _


theorem partnerPortLayout_distance_upper (d : Mesh s) (h : PartnerPortScales g)
    {l k : ℕ} (hl : l ∈ partnerPortLines g hp hc) (hk : k ∈ partnerPortLines g hp hc) :
    |mass s l - mass s k| ≤ partnerPortWindowConstant pairs * bandScale s := by
  have hcenter (j : ℕ) (hj : j ∈ partnerPortLines g hp hc) :
      mass s j ≤ partnerPortWindowConstant pairs * bandScale s := by
    have hm : mass s j ∈ portBand d j := by
      rw [partnerPortBand_eq_cell d h.spacing_pos]
      exact ⟨by linarith [h.spacing_pos], by linarith [h.spacing_pos]⟩
    exact (partnerPortLayout_bands g hp hc d h hj hm).2
  have hnonneg (j : ℕ) : 0 ≤ mass s j := mul_nonneg (Nat.cast_nonneg _) h.spacing_pos.le
  exact abs_le.mpr ⟨by linarith [hcenter k hk, hnonneg l], by linarith [hcenter l hl, hnonneg k]⟩

theorem partnerPortGridPrice_scale (K npairs : ℕ) :
    partnerPortGridPrice K npairs = partnerPortGridPrice 1 npairs * K := by
  simp only [partnerPortGridPrice, digitTotal, anchor, Nat.mul_one, Nat.add_mul, Finset.sum_mul, one_mul]

/-- The fixed occupied price is also of order the coarse physical scale
at fixed pair count. -/
theorem partnerPortGridPrice_band (h : PartnerPortScales g) (npairs : ℕ) :
    mass s (partnerPortGridPrice g.band npairs) ∈
      Set.Icc ((partnerPortGridPrice 1 npairs : ℝ) * (bandScale s / 2))
        ((partnerPortGridPrice 1 npairs : ℝ) * bandScale s) := by
  rw [partnerPortGridPrice_scale g.band npairs]
  unfold IdleLaw.mass
  rw [Nat.cast_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.band.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left h.band.2 (Nat.cast_nonneg _)⟩

end QG.Scalar.Microscopic
