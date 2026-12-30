import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh

/-! Retuned even scalar filling and both marker triples in a moving cell. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (scale)
open QG.Scalar.Binding.CalibratedRowPackets

namespace QG.Scalar.Binding.MovingFilling

open private kappa_pos leg
  leg_frequency from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private markerCentre markerTriangle_frequency
  marker_formula markerArg
  triangle triangle_sum triangle_norm
  frequency_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

variable {b : Radius} (p : Body.Calibration b) (c : Constants)

def target (a : Cell) : ℝ := (a.mid / Body.kappa p true) ^ (8 / 3 : ℝ) / a.scale

def fillingLeg (a : Cell) (D : ℝ) : ℝ := D / (2 * (a.scaleIndex : ℝ) ^ 8)

open private radius_pos lower_le_edge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh in
private theorem mid_pos (a : Cell) : 0 < a.mid := by
  unfold Cell.mid
  linarith [radius_pos a.dyad, lower_le_edge a a.index, lower_le_edge a (a.index + 1)]

/-- The explicit fourth-root rounding interval, uniform over the mesh. -/
theorem midpoint_rounding (a : Cell) (hm : 0 < a.scaleIndex) :
    (a.scaleIndex : ℝ) - 1 / 2 < a.mid ^ (1 / 4 : ℝ) ∧
      a.mid ^ (1 / 4 : ℝ) ≤ (a.scaleIndex : ℝ) + 1 / 2 := by
  have h := (Nat.ceil_eq_iff (Nat.ne_of_gt hm)).mp
    (show ⌈a.mid ^ (1 / 4 : ℝ) - 1 / 2⌉₊ = a.scaleIndex from rfl)
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem scale_pos (a : Cell) (hm : 0 < a.scaleIndex) : 0 < a.scale := by
  exact pow_pos (Nat.cast_pos.mpr hm) _

private theorem midpoint_ratio (a : Cell) (hm : 0 < a.scaleIndex) :
    (1 / 2 : ℝ) ^ 4 ≤ a.mid / a.scale ∧ a.mid / a.scale ≤ (3 / 2 : ℝ) ^ 4 := by
  let m : ℝ := a.scaleIndex
  have h1 : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 1 ≤ a.scaleIndex from hm)
  have ha := scale_pos a hm
  have hr := midpoint_rounding a hm
  have he : (a.mid ^ (1 / 4 : ℝ)) ^ 4 = a.mid := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mid_pos a).le]
    norm_num
  have hl : (1 / 2 : ℝ) * m ≤ a.mid ^ (1 / 4 : ℝ) := by linarith only [h1, hr.1]
  have hu : a.mid ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) * m := by linarith only [h1, hr.2]
  have hlo := pow_le_pow_left₀ (by dsimp [m]; positivity) hl 4
  have hhi := pow_le_pow_left₀ (Real.rpow_nonneg (mid_pos a).le _) hu 4
  rw [mul_pow, he] at hlo
  rw [mul_pow, he] at hhi
  exact ⟨(le_div_iff₀ ha).mpr hlo, (div_le_iff₀ ha).mpr hhi⟩

private def coefficient (u : ℝ) : ℝ := (u / Body.kappa p true) ^ (8 / 3 : ℝ) / 2

private theorem coefficient_pos {u : ℝ} (hu : 0 < u) : 0 < coefficient p u :=
  half_pos (Real.rpow_pos_of_pos (div_pos hu (kappa_pos p true)) _)

private theorem coefficient_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    coefficient p u ≤ coefficient p v :=
  div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg hu (kappa_pos p true).le)
      (div_le_div_of_nonneg_right huv (kappa_pos p true).le) (by norm_num))
    (by norm_num)

private theorem fillingLeg_eq (a : Cell) (hm : 0 < a.scaleIndex) :
    fillingLeg a (target p a) = coefficient p (a.mid / a.scale) * a.scale ^ (-1 / 3 : ℝ) := by
  have ha := scale_pos a hm
  have hk := kappa_pos p true
  have h8 : (a.scaleIndex : ℝ) ^ 8 = a.scale ^ 2 := by
    simp [Cell.scale, scale, ← pow_mul]
  have hd : a.mid / Body.kappa p true =
      a.mid / a.scale / Body.kappa p true * a.scale := by
    field_simp
  have he : a.scale ^ (8 / 3 : ℝ) = a.scale ^ (-1 / 3 : ℝ) * a.scale ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    norm_num
  rw [fillingLeg, target, h8, hd, Real.mul_rpow
    (div_nonneg (div_nonneg (mid_pos a).le ha.le) hk.le) ha.le, he, coefficient]
  field_simp

/-- The shifted primary marker has radius one twentieth of the low cut. -/
private def primary (A : ℝ) : Set ℝ := {h | Body.marker A true h ≠ 0}
private def secondary (A : ℝ) : Set ℝ := {h | Body.secondMarker A h}
private def fillWindow (A : ℝ) : Set ℝ := Set.Ioo (A ^ (-2 / 5 : ℝ)) (A ^ (-1 / 4 : ℝ))
private def primaryWindow (A : ℝ) : Set ℝ :=
  Set.Ioo (markerCentre A true - A ^ (-3 / 4 : ℝ) / 20)
    (markerCentre A true + A ^ (-3 / 4 : ℝ) / 20)
private def secondWindow (A : ℝ) : Set ℝ :=
  Set.Ioo (A ^ (-3 / 5 : ℝ) - A ^ (-3 / 5 : ℝ) / 30)
    (A ^ (-3 / 5 : ℝ) + A ^ (-3 / 5 : ℝ) / 30)

private theorem primary_eq {A : ℝ} (hA : 0 < A) : primary A = primaryWindow A := by
  ext h
  change Body.marker A true h ≠ 0 ↔ _
  rw [marker_formula]
  have hp : 0 < 20 * A ^ (3 / 4 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hA _)
  have he : 1 / (20 * A ^ (3 / 4 : ℝ)) = A ^ (-3 / 4 : ℝ) / 20 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by norm_num, Real.rpow_neg hA.le]
    ring
  have hh : |markerArg A true h| < 1 ↔ h ∈ primaryWindow A := by
    rw [markerArg, abs_mul, abs_of_pos hp, ← lt_div_iff₀' hp, he, abs_lt]
    change (_ ∧ _) ↔ (_ < h ∧ h < _)
    constructor <;> intro hk <;> constructor <;> linarith only [hk.1, hk.2]
  by_cases hmem : |markerArg A true h| < 1
  · simp [hmem, hh.mp hmem, Real.exp_ne_zero]
  · simp [hmem, mt hh.mpr hmem]

private theorem secondary_bounds {A h : ℝ} :
    h ∈ secondary A ↔ A ^ (-3 / 5 : ℝ) - A ^ (-3 / 5 : ℝ) / 30 ≤ h ∧
      h ≤ A ^ (-3 / 5 : ℝ) + A ^ (-3 / 5 : ℝ) / 30 := by
  change |h - A ^ (-3 / 5 : ℝ)| ≤ A ^ (-3 / 5 : ℝ) / 30 ↔ _
  rw [abs_le]
  constructor <;> intro hk <;> constructor <;> linarith only [hk.1, hk.2]

/-- Separation of the three canonical bands, with room above low and below hard. -/
structure Bands (a : Cell) : Prop where
  scale : 0 < a.scale
  fillingInterior : fillingLeg a (target p a) ∈ fillWindow a.scale
  lowSecond : a.scale ^ (-3 / 4 : ℝ) <
    a.scale ^ (-3 / 5 : ℝ) - a.scale ^ (-3 / 5 : ℝ) / 30
  secondPrimary : a.scale ^ (-3 / 5 : ℝ) + a.scale ^ (-3 / 5 : ℝ) / 30 <
    markerCentre a.scale true - a.scale ^ (-3 / 4 : ℝ) / 20
  primaryFilling : markerCentre a.scale true + a.scale ^ (-3 / 4 : ℝ) / 20 <
    a.scale ^ (-2 / 5 : ℝ)
  fillingHard : a.scale ^ (-1 / 4 : ℝ) < a.scale / 25

private theorem scaled_lt {A L K u v : ℝ} (hA : 0 < A)
    (h : L < K * A ^ (v - u)) : L * A ^ u < K * A ^ v := by
  have he : A ^ (v - u) * A ^ u = A ^ v := by rw [← Real.rpow_add hA, sub_add_cancel]
  simpa only [mul_assoc, he] using mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hA u)

theorem uniform_bands : ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex → Bands p a := by
  let lo := coefficient p ((1 / 2 : ℝ) ^ 4)
  let hi := coefficient p ((3 / 2 : ℝ) ^ 4)
  have hlo : 0 < lo := coefficient_pos p (by norm_num)
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have hb (s : ℝ) (hs' : 0 < s) (z : ℝ) :
      ∀ᶠ m : ℕ in atTop, z < (scale m) ^ s :=
    ((tendsto_rpow_atTop hs').comp hs).eventually_gt_atTop z
  have H : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 25 < scale m ∧
      lo⁻¹ < (scale m) ^ (1 / 15 : ℝ) ∧ hi < (scale m) ^ (1 / 12 : ℝ) ∧
      (30 / 29 : ℝ) < (scale m) ^ (3 / 20 : ℝ) ∧
      (31 / 30 : ℝ) < (scale m) ^ (1 / 10 : ℝ) ∧
      (31 / 20 : ℝ) < (scale m) ^ (1 / 10 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hs.eventually_gt_atTop (25 : ℝ),
      hb (1 / 15) (by norm_num) lo⁻¹, hb (1 / 12) (by norm_num) hi,
      hb (3 / 20) (by norm_num) (30 / 29), hb (1 / 10) (by norm_num) (31 / 30),
      hb (1 / 10) (by norm_num) (31 / 20)] with m h1 h25 hl hh hlS hSP hPF
    exact ⟨h1, h25, hl, hh, hlS, hSP, hPF⟩
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp H
  refine ⟨first, fun a ha => ?_⟩
  obtain ⟨hm, h25, hl, hh, hlS, hSP, hPF⟩ := hfirst _ ha
  change 25 < a.scale at h25
  change (30 / 29 : ℝ) < a.scale ^ (3 / 20 : ℝ) at hlS
  have hA := scale_pos a hm
  have h1 : 1 < a.scale := by linarith
  have hr := midpoint_ratio a hm
  have hcl : lo ≤ coefficient p (a.mid / a.scale) := coefficient_mono p (by norm_num) hr.1
  have hch : coefficient p (a.mid / a.scale) ≤ hi :=
    coefficient_mono p (div_nonneg (mid_pos a).le hA.le) hr.2
  have hpow : a.scale ^ (-3 / 4 : ℝ) ≤ a.scale ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
  have hpos := Real.rpow_pos_of_pos hA (-3 / 4 : ℝ)
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fillWindow, fillingLeg_eq p a hm]
    constructor
    · have ht : 1 < lo * a.scale ^ (1 / 15 : ℝ) := by
        calc
          1 = lo * lo⁻¹ := (mul_inv_cancel₀ hlo.ne').symm
          _ < _ := mul_lt_mul_of_pos_left hl hlo
      have h := scaled_lt (L := 1) (K := lo) (u := -2 / 5) (v := -1 / 3) hA (by
        rw [show (-1 / 3 - -2 / 5 : ℝ) = 1 / 15 by norm_num]
        exact ht)
      simpa only [one_mul] using h.trans_le
        (mul_le_mul_of_nonneg_right hcl (Real.rpow_nonneg hA.le _))
    · have h := scaled_lt (L := hi) (K := 1) (u := -1 / 3) (v := -1 / 4) hA (by
        rw [show (-1 / 4 - -1 / 3 : ℝ) = 1 / 12 by norm_num, one_mul]
        exact hh)
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hch (Real.rpow_nonneg hA.le _)).trans_lt h
  · have h := scaled_lt (L := 1) (K := 29 / 30) (u := -3 / 4) (v := -3 / 5) hA (by
      rw [show (-3 / 5 - -3 / 4 : ℝ) = 3 / 20 by norm_num]
      linarith only [hlS])
    linarith only [h]
  · have h := scaled_lt (L := 31 / 30) (K := 1) (u := -3 / 5) (v := -1 / 2) hA (by
      rw [show (-1 / 2 - -3 / 5 : ℝ) = 1 / 10 by norm_num, one_mul]
      exact hSP)
    simp only [markerCentre, ↓reduceIte]
    linarith only [h, hpos]
  · have h := scaled_lt (L := 31 / 20) (K := 1) (u := -1 / 2) (v := -2 / 5) hA (by
      rw [show (-2 / 5 - -1 / 2 : ℝ) = 1 / 10 by norm_num, one_mul]
      exact hPF)
    simp only [markerCentre, ↓reduceIte]
    linarith only [h, hpow]
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)).trans_lt (by linarith)

theorem eventually_bands :
    ∀ᶠ j : ℕ in atTop, ∀ a : Cell, a.dyad = j → Bands p a := by
  obtain ⟨first, hf⟩ := uniform_bands p
  filter_upwards [MovingMesh.eventually_scaleIndex_ge first] with j hj a ha
  exact hf a (hj a ha)

/-- There are two legs per filling pair and three per marker. -/
def size (a : Cell) : ℕ := a.scaleIndex ^ 8 * 2 + (3 + 3)

theorem size_even (a : Cell) : Even (size a) :=
  ⟨a.scaleIndex ^ 8 + 3, by unfold size; omega⟩

private abbrev Index (a : Cell) := (Fin (a.scaleIndex ^ 8) × Fin 2) ⊕ (Fin 3 ⊕ Fin 3)

private def index (a : Cell) : Index a ≃ Fin (size a) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv

private def secondaryTriangle (a : Cell) (j : Fin 3) : Space3 :=
  (a.scale ^ (-3 / 5 : ℝ) / c.length) • triangle j

private theorem secondaryTriangle_frequency (a : Cell) (hA : 0 < a.scale) (j : Fin 3) :
    frequency c (secondaryTriangle c a j) = a.scale ^ (-3 / 5 : ℝ) := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  rw [frequency, secondaryTriangle, norm_smul, triangle_norm, mul_one,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hA.le _) hc.le),
    mul_div_cancel₀ _ hc.ne']

private theorem secondaryTriangle_sum (a : Cell) : ∑ j, secondaryTriangle c a j = 0 := by
  simp [secondaryTriangle, ← Finset.smul_sum, triangle_sum]

/-- Antipodal filling pairs followed by the shifted and secondary equilateral triples. -/
def seed (a : Cell) (D : ℝ) : Shell (size a) := fun j =>
  match (index a).symm j with
  | .inl i => leg c (fillingLeg a D) i.2
  | .inr (.inl i) => markerTriangle c a.scale true i
  | .inr (.inr i) => secondaryTriangle c a i

private theorem seed_inl (a : Cell) (D : ℝ) (i : Fin (a.scaleIndex ^ 8) × Fin 2) :
    seed c a D (index a (.inl i)) = leg c (fillingLeg a D) i.2 := by simp [seed]
private theorem seed_primary (a : Cell) (D : ℝ) (i : Fin 3) :
    seed c a D (index a (.inr (.inl i))) = markerTriangle c a.scale true i := by simp [seed]
private theorem seed_secondary (a : Cell) (D : ℝ) (i : Fin 3) :
    seed c a D (index a (.inr (.inr i))) = secondaryTriangle c a i := by simp [seed]

private def Positioned (a : Cell) (k : Shell (size a)) : Prop :=
  (∀ i : Fin (a.scaleIndex ^ 8) × Fin 2, frequency c (k (index a (.inl i))) ∈ fillWindow a.scale) ∧
  (∀ i : Fin 3, frequency c (k (index a (.inr (.inl i)))) ∈ primaryWindow a.scale) ∧
  (∀ i : Fin 3, frequency c (k (index a (.inr (.inr i)))) ∈ secondWindow a.scale)

private theorem positioned_seed {a : Cell} (hA : 0 < a.scale) {D : ℝ}
    (hD : fillingLeg a D ∈ fillWindow a.scale) : Positioned c a (seed c a D) := by
  have hf : 0 ≤ fillingLeg a D := (Real.rpow_pos_of_pos hA _).le.trans hD.1.le
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simpa only [seed_inl, leg_frequency c hf] using hD
  · rw [seed_primary, markerTriangle_frequency c hA]
    exact ⟨sub_lt_self _ (div_pos (Real.rpow_pos_of_pos hA _) (by norm_num)),
      lt_add_of_pos_right _ (div_pos (Real.rpow_pos_of_pos hA _) (by norm_num))⟩
  · rw [seed_secondary, secondaryTriangle_frequency c a hA]
    exact ⟨sub_lt_self _ (div_pos (Real.rpow_pos_of_pos hA _) (by norm_num)),
      lt_add_of_pos_right _ (div_pos (Real.rpow_pos_of_pos hA _) (by norm_num))⟩

private theorem boundaries {a : Cell} (h : Bands p a) :
    a.scale ^ (-3 / 4 : ℝ) < a.scale ^ (-2 / 5 : ℝ) ∧
      a.scale ^ (-3 / 5 : ℝ) + a.scale ^ (-3 / 5 : ℝ) / 30 <
        a.scale ^ (-2 / 5 : ℝ) ∧
      a.scale ^ (-3 / 4 : ℝ) < markerCentre a.scale true - a.scale ^ (-3 / 4 : ℝ) / 20 ∧
      markerCentre a.scale true - a.scale ^ (-3 / 4 : ℝ) / 20 <
        markerCentre a.scale true + a.scale ^ (-3 / 4 : ℝ) / 20 := by
  have hL := Real.rpow_pos_of_pos h.scale (-3 / 4 : ℝ)
  have hS := Real.rpow_pos_of_pos h.scale (-3 / 5 : ℝ)
  refine ⟨?_, ?_, ?_, by linarith only [hL]⟩
  · linarith only [h.lowSecond, h.secondPrimary, h.primaryFilling, hL, hS]
  · linarith only [h.secondPrimary, h.primaryFilling, hL]
  · linarith only [h.lowSecond, h.secondPrimary, hS]

private theorem positioned_masks {a : Cell} (h : Bands p a) {k : Shell (size a)}
    (hk : Positioned c a k) (j : Index a) :
    (frequency c (k (index a j)) ∈ Body.filling a.scale ↔
      match j with | .inl _ => True | _ => False) ∧
    (frequency c (k (index a j)) ∈ primary a.scale ↔
      match j with | .inr (.inl _) => True | _ => False) ∧
    (frequency c (k (index a j)) ∈ secondary a.scale ↔
      match j with | .inr (.inr _) => True | _ => False) ∧
    frequency c (k (index a j)) ∉ Body.low a.scale ∪ Body.hardBand a.scale := by
  obtain ⟨hlf, hsf, hlp, hp⟩ := boundaries p h
  simp only [primary_eq h.scale, secondary_bounds]
  rcases j with j | (j | j)
  · obtain ⟨hl, hu⟩ := hk.1 j
    refine ⟨iff_true_intro ⟨hl.le, hu.le⟩,
      iff_false_intro (fun hp' => (hp'.2.trans (h.primaryFilling.trans hl)).false),
      iff_false_intro (fun hs' => (hs'.2.trans_lt (hsf.trans hl)).false), ?_⟩
    rintro (hh | hh)
    · exact (hh.2.trans_lt (hlf.trans hl)).false
    · exact (hh.1.trans (hu.trans h.fillingHard)).false
  · obtain ⟨hl, hu⟩ := hk.2.1 j
    refine ⟨iff_false_intro (fun hf' => (hf'.1.trans_lt (hu.trans h.primaryFilling)).false),
      iff_true_intro ⟨hl, hu⟩,
      iff_false_intro (fun hs' => (hs'.2.trans_lt (h.secondPrimary.trans hl)).false), ?_⟩
    rintro (hh | hh)
    · exact (hh.2.trans_lt (hlp.trans hl)).false
    · have hFU : a.scale ^ (-2 / 5 : ℝ) < a.scale ^ (-1 / 4 : ℝ) :=
        h.fillingInterior.1.trans h.fillingInterior.2
      exact (hh.1.trans (hu.trans (h.primaryFilling.trans (hFU.trans h.fillingHard)))).false
  · obtain ⟨hl, hu⟩ := hk.2.2 j
    refine ⟨iff_false_intro (fun hf' => (hf'.1.trans_lt (hu.trans hsf)).false),
      iff_false_intro (fun hp' => (hp'.1.trans (hu.trans h.secondPrimary)).false),
      iff_true_intro ⟨hl.le, hu.le⟩, ?_⟩
    rintro (hh | hh)
    · exact (hh.2.trans_lt (h.lowSecond.trans hl)).false
    · have hFU : a.scale ^ (-2 / 5 : ℝ) < a.scale ^ (-1 / 4 : ℝ) :=
        h.fillingInterior.1.trans h.fillingInterior.2
      exact (hh.1.trans (hu.trans (hsf.trans (hFU.trans h.fillingHard)))).false

private def fillingEnergy (a : Cell) (k : Shell (size a)) : ℝ :=
  ∑ j : Fin (a.scaleIndex ^ 8) × Fin 2, frequency c (k (index a (.inl j)))

private def fillingMomentum (a : Cell) (k : Shell (size a)) : Space3 :=
  c.length • ∑ j : Fin (a.scaleIndex ^ 8) × Fin 2, k (index a (.inl j))

private def primaryMomentum (a : Cell) (k : Shell (size a)) : Space3 :=
  c.length • ∑ j : Fin 3, k (index a (.inr (.inl j)))

private def secondaryMomentum (a : Cell) (k : Shell (size a)) : Space3 :=
  c.length • ∑ j : Fin 3, k (index a (.inr (.inr j)))

private theorem positioned_reads {a : Cell} (h : Bands p a) {k : Shell (size a)}
    (hk : Positioned c a k) :
    Body.bandSum c k (Body.filling a.scale) = fillingEnergy c a k ∧
    BodyPlacement.bandMomentum c k (Body.filling a.scale) = fillingMomentum c a k ∧
    BodyPlacement.bandMomentum c k (primary a.scale) = primaryMomentum c a k ∧
    BodyPlacement.bandMomentum c k (secondary a.scale) = secondaryMomentum c a k ∧
    ∀ j, frequency c (k j) ∈ Body.filling a.scale ∪ primary a.scale ∪ secondary a.scale ∧
      frequency c (k j) ∉ Body.low a.scale ∪ Body.hardBand a.scale := by
  have hm := positioned_masks p c h hk
  have reindex (g : Fin (size a) → ℝ) := (index a).sum_comp g
  have reindex₃ (g : Fin (size a) → Space3) := (index a).sum_comp g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Body.bandSum fillingEnergy
    rw [← reindex, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [(hm (.inl _)).1, (hm (.inr (.inl _))).1, (hm (.inr (.inr _))).1,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter,
      ← reindex₃, Fintype.sum_sum_type, fillingMomentum]
    simp only [(hm (.inl _)).1, (hm (.inr (.inl _))).1, (hm (.inr (.inr _))).1,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter,
      ← reindex₃, Fintype.sum_sum_type, primaryMomentum]
    simp only [(hm (.inl _)).2.1, (hm (.inr (.inl _))).2.1, (hm (.inr (.inr _))).2.1,
      ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter,
      ← reindex₃, Fintype.sum_sum_type, secondaryMomentum]
    simp only [(hm (.inl _)).2.2.1, (hm (.inr (.inl _))).2.2.1, (hm (.inr (.inr _))).2.2.1,
      ↓reduceIte, Finset.sum_const_zero, zero_add]
  · intro j
    obtain ⟨j, rfl⟩ := (index a).surjective j
    refine ⟨?_, (hm j).2.2.2⟩
    rcases j with j | (j | j)
    · exact Or.inl (Or.inl ((hm _).1.mpr trivial))
    · exact Or.inl (Or.inr ((hm _).2.1.mpr trivial))
    · exact Or.inr ((hm _).2.2.1.mpr trivial)

private theorem seed_energy {a : Cell} (hA : 0 < a.scale) {D : ℝ}
    (hD : fillingLeg a D ∈ fillWindow a.scale) :
    fillingEnergy c a (seed c a D) = D := by
  have hf : 0 ≤ fillingLeg a D := (Real.rpow_pos_of_pos hA _).le.trans hD.1.le
  have hm : (0 : ℝ) < a.scaleIndex := by
    by_contra! hn
    have he : a.scaleIndex = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    simp [Cell.scale, scale, he] at hA
  simp only [fillingEnergy, seed_inl, leg_frequency c hf, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  unfold fillingLeg
  field_simp

private theorem seed_fillingMomentum (a : Cell) (D : ℝ) :
    fillingMomentum c a (seed c a D) = 0 := by
  rw [fillingMomentum, Fintype.sum_prod_type]
  simp [seed_inl, leg, Fin.sum_univ_two]

private theorem seed_primaryMomentum (a : Cell) (D : ℝ) :
    primaryMomentum c a (seed c a D) = 0 := by
  simp [primaryMomentum, seed_primary, markerTriangle_sum]

private theorem seed_secondaryMomentum (a : Cell) (D : ℝ) :
    secondaryMomentum c a (seed c a D) = 0 := by
  simp [secondaryMomentum, seed_secondary, secondaryTriangle_sum]

private theorem momentum_split (a : Cell) (k : Shell (size a)) :
    Body.momentum c k = fillingMomentum c a k + (primaryMomentum c a k + secondaryMomentum c a k) := by
  unfold Body.momentum fillingMomentum primaryMomentum secondaryMomentum
  rw [← (index a).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [smul_add]

/-- The seed reads exactly the supplied filling energy and zero momentum in each band. -/
theorem seed_reads {a : Cell} (h : Bands p a) {D : ℝ}
    (hD : fillingLeg a D ∈ fillWindow a.scale) :
    Body.bandSum c (seed c a D) (Body.filling a.scale) = D ∧
    BodyPlacement.bandMomentum c (seed c a D) (Body.filling a.scale) = 0 ∧
    BodyPlacement.bandMomentum c (seed c a D) (primary a.scale) = 0 ∧
    BodyPlacement.bandMomentum c (seed c a D) (secondary a.scale) = 0 ∧
    Body.momentum c (seed c a D) = 0 := by
  obtain ⟨he, hf, hp, hs, _⟩ := positioned_reads p c h (positioned_seed c h.scale hD)
  simp only [he, hf, hp, hs, seed_energy c h.scale hD, momentum_split c a,
    seed_fillingMomentum, seed_primaryMomentum, seed_secondaryMomentum, add_zero, and_self]

/-- The retuned filling has exactly the label of the cell midpoint. -/
theorem target_charge {a : Cell} (hA : 0 < a.scale) :
    Body.charge p true (a.scale * target p a) = a.mid := by
  have hk := kappa_pos p true
  rw [target, mul_comm a.scale, div_mul_cancel₀ _ hA.ne', Body.charge,
    ← Real.rpow_mul (div_nonneg (mid_pos a).le hk.le),
    show (8 / 3 * (3 / 8) : ℝ) = 1 by norm_num, Real.rpow_one,
    mul_comm (Body.kappa p true), div_mul_cancel₀ _ hk.ne']

/-- Energies at which the balanced seed and the two scalar tolerances have strict room. -/
def energyWindow (a : Cell) (C τ : ℝ) : Set ℝ := {D |
  fillingLeg a D ∈ fillWindow a.scale ∧
  |D - target p a| < a.scale ^ (-1 + 2 * τ : ℝ) ∧
  |Body.charge p true (a.scale * D) - a.mid| < C * a.scale ^ (-5 / 3 + 2 * τ : ℝ)}

private theorem charge_continuous (A : ℝ) :
    Continuous (fun D : ℝ => Body.charge p true (A * D)) := by
  unfold Body.charge
  exact continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
    fun _ => Or.inr (by norm_num))

theorem energyWindow_open (a : Cell) (C τ : ℝ) : IsOpen (energyWindow p a C τ) := by
  have hf : Continuous (fillingLeg a) := continuous_id.div_const _
  exact (isOpen_Ioo.preimage hf).inter
    ((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((charge_continuous p a.scale).sub continuous_const).abs continuous_const))

theorem target_mem_energyWindow {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C) :
    target p a ∈ energyWindow p a C τ := by
  refine ⟨h.fillingInterior, ?_, ?_⟩
  · rw [sub_self, abs_zero]
    exact Real.rpow_pos_of_pos h.scale _
  · rw [target_charge p h.scale, sub_self, abs_zero]
    exact mul_pos hC (Real.rpow_pos_of_pos h.scale _)

private def Ordered (a : Cell) (C τ : ℝ) (V : Set ℝ) : Set (Shell (size a)) := {k |
  Positioned c a k ∧
  fillingEnergy c a k ∈ V ∧
  ‖fillingMomentum c a k‖ < a.scale ^ (-1 + 2 * τ : ℝ) ∧
  ‖primaryMomentum c a k‖ < a.scale ^ (-1 + τ : ℝ) ∧
  ‖secondaryMomentum c a k‖ < a.scale ^ (-1 + τ : ℝ) ∧
  ‖Body.momentum c k‖ < C * a.scale ^ (-1 + 2 * τ : ℝ)}

/-- The filling event is the union over every labeling of the three physical blocks. -/
def event (a : Cell) (C τ : ℝ) (V : Set ℝ) : Set (Shell (size a)) := {k |
  ∃ π : Equiv.Perm (Fin (size a)), k ∘ π ∈ Ordered c a C τ V}

private theorem positioned_open (a : Cell) : IsOpen {k | Positioned c a k} := by
  have hw (I : Set ℝ) (hI : IsOpen I) (j : Fin (size a)) :
      IsOpen {k : Shell (size a) | frequency c (k j) ∈ I} :=
    hI.preimage ((frequency_continuous c).comp (continuous_apply j))
  have hF := isOpen_iInter_of_finite fun i : Fin (a.scaleIndex ^ 8) × Fin 2 =>
    hw (fillWindow a.scale) isOpen_Ioo (index a (.inl i))
  have hP := isOpen_iInter_of_finite fun i : Fin 3 =>
    hw (primaryWindow a.scale) isOpen_Ioo (index a (.inr (.inl i)))
  have hS := isOpen_iInter_of_finite fun i : Fin 3 =>
    hw (secondWindow a.scale) isOpen_Ioo (index a (.inr (.inr i)))
  simpa only [Positioned, Set.ofPred_and, Set.ofPred_forall] using hF.inter (hP.inter hS)

private theorem fillingEnergy_continuous (a : Cell) : Continuous (fillingEnergy c a) :=
  continuous_finsetSum _ fun _ _ => (frequency_continuous c).comp (continuous_apply _)

private theorem sum_momentum_continuous {n : ℕ} {ι : Type*} [Fintype ι] (e : ι → Fin n) :
    Continuous (fun k : Shell n => c.length • ∑ i, k (e i)) :=
  (continuous_finsetSum Finset.univ fun j _ => continuous_apply (e j)).const_smul c.length

theorem event_open (a : Cell) (C τ : ℝ) {V : Set ℝ} (hV : IsOpen V) :
    IsOpen (event c a C τ V) := by
  have hF : Continuous (fillingMomentum c a) := sum_momentum_continuous c _
  have hP : Continuous (primaryMomentum c a) := sum_momentum_continuous c _
  have hS : Continuous (secondaryMomentum c a) := sum_momentum_continuous c _
  have hT : Continuous (Body.momentum c : Shell (size a) → Space3) :=
    sum_momentum_continuous c id
  have ho : IsOpen (Ordered c a C τ V) :=
    (positioned_open c a).inter ((hV.preimage (fillingEnergy_continuous c a)).inter
      ((isOpen_lt hF.norm continuous_const).inter ((isOpen_lt hP.norm continuous_const).inter
        ((isOpen_lt hS.norm continuous_const).inter (isOpen_lt hT.norm continuous_const)))))
  rw [show event c a C τ V =
    ⋃ π : Equiv.Perm (Fin (size a)), (fun k : Shell (size a) => k ∘ π) ⁻¹' Ordered c a C τ V by
      ext k
      simp [event]]
  exact isOpen_iUnion fun π => ho.preimage (continuous_pi fun j => continuous_apply (π j))

private theorem seed_mem_event {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} {D : ℝ} (hDV : D ∈ V) (hV : V ⊆ energyWindow p a C τ) :
    seed c a D ∈ event c a C τ V := by
  have hD := (hV hDV).1
  refine ⟨Equiv.refl _, ?_⟩
  change seed c a D ∈ Ordered c a C τ V
  refine ⟨positioned_seed c h.scale hD, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [seed_energy c h.scale hD] using hDV
  · simpa only [seed_fillingMomentum, norm_zero] using
      Real.rpow_pos_of_pos h.scale (-1 + 2 * τ)
  · simpa only [seed_primaryMomentum, norm_zero] using
      Real.rpow_pos_of_pos h.scale (-1 + τ)
  · simpa only [seed_secondaryMomentum, norm_zero] using
      Real.rpow_pos_of_pos h.scale (-1 + τ)
  · simpa only [momentum_split c a, seed_fillingMomentum,
      seed_primaryMomentum, seed_secondaryMomentum, add_zero, norm_zero] using
      mul_pos hC (Real.rpow_pos_of_pos h.scale (-1 + 2 * τ))

theorem event_nonempty {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ) :
    (event c a C τ V).Nonempty := by
  obtain ⟨D, hD⟩ := hne
  exact ⟨seed c a D, seed_mem_event p c h hC hD hV⟩

theorem event_perm (a : Cell) (C τ : ℝ) (V : Set ℝ)
    (k : Shell (size a)) (π : Equiv.Perm (Fin (size a))) :
    k ∘ π ∈ event c a C τ V ↔ k ∈ event c a C τ V := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.trans π, hρ⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.trans π.symm, ?_⟩
    have he : (k ∘ π) ∘ (ρ.trans π.symm) = k ∘ ρ := by
      funext j
      simp
    rw [he]
    exact hρ

private theorem orthogonal_momentum {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → Fin n) (k : Shell n) (g : Space3 ≃ₗᵢ[ℝ] Space3) :
    ‖c.length • ∑ j, g (k (e j))‖ = ‖c.length • ∑ j, k (e j)‖ := by
  have he : c.length • ∑ j, g (k (e j)) = g (c.length • ∑ j, k (e j)) := by
    rw [map_smul, map_sum]
  rw [he, g.norm_map]

theorem event_orthogonal (a : Cell) (C τ : ℝ) (V : Set ℝ) (k : Shell (size a))
    (g : Space3 ≃ₗᵢ[ℝ] Space3) :
    (fun j => g (k j)) ∈ event c a C τ V ↔ k ∈ event c a C τ V := by
  have h (π : Equiv.Perm (Fin (size a))) :
      ((fun j => g (k j)) ∘ π) ∈ Ordered c a C τ V ↔ k ∘ π ∈ Ordered c a C τ V := by
    simp only [Ordered, Set.mem_ofPred_eq, Positioned, fillingEnergy, fillingMomentum,
      primaryMomentum, secondaryMomentum, Body.momentum, Function.comp_apply]
    simp only [frequency, g.norm_map]
    rw [orthogonal_momentum c (fun j => π (index a (.inl j))) k g,
      orthogonal_momentum c (fun j => π (index a (.inr (.inl j)))) k g,
      orthogonal_momentum c (fun j => π (index a (.inr (.inr j)))) k g,
      orthogonal_momentum c π k g]
  exact exists_congr h

private theorem bandSum_perm {n : ℕ} (k : Shell n) (I : Set ℝ) (π : Equiv.Perm (Fin n)) :
    Body.bandSum c (k ∘ π) I = Body.bandSum c k I :=
  Equiv.sum_comp π (fun j => if frequency c (k j) ∈ I then frequency c (k j) else 0)

private theorem bandMomentum_perm {n : ℕ} (k : Shell n) (I : Set ℝ) (π : Equiv.Perm (Fin n)) :
    BodyPlacement.bandMomentum c (k ∘ π) I = BodyPlacement.bandMomentum c k I := by
  simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter]
  exact congrArg (c.length • ·) (Equiv.sum_comp π
    (fun j => if frequency c (k j) ∈ I then k j else 0))

private theorem momentum_perm {n : ℕ} (k : Shell n) (π : Equiv.Perm (Fin n)) :
    Body.momentum c (k ∘ π) = Body.momentum c k :=
  congrArg (c.length • ·) (Equiv.sum_comp π k)

/-- The frozen moving filling inequalities before the parity and spin read. -/
def Reads (a : Cell) (C τ : ℝ) (k : Shell (size a)) : Prop :=
  let D := Body.bandSum c k (Body.filling a.scale)
  |D - target p a| ≤ a.scale ^ (-1 + 2 * τ : ℝ) ∧
    ‖BodyPlacement.bandMomentum c k (Body.filling a.scale)‖ ≤ a.scale ^ (-1 + 2 * τ : ℝ) ∧
    ‖BodyPlacement.bandMomentum c k (primary a.scale)‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
    ‖BodyPlacement.bandMomentum c k (secondary a.scale)‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
    ‖Body.momentum c k‖ ≤ C * a.scale ^ (-1 + 2 * τ : ℝ) ∧
    |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5 / 3 + 2 * τ : ℝ) ∧
    ∀ j, frequency c (k j) ∈ Body.filling a.scale ∪ primary a.scale ∪ secondary a.scale

theorem event_reads {a : Cell} (h : Bands p a) {C τ : ℝ}
    {V : Set ℝ} (hV : V ⊆ energyWindow p a C τ)
    {k : Shell (size a)} (hk : k ∈ event c a C τ V) :
    Reads p c a C τ k ∧ Body.bandSum c k (Body.filling a.scale) ∈ V ∧
      ∀ j, frequency c (k j) ∉ Body.low a.scale ∪ Body.hardBand a.scale := by
  obtain ⟨π, hk⟩ := hk
  obtain ⟨hp, he, hf, hP, hS, hT⟩ := hk
  obtain ⟨hE, hF, hPrim, hSec, hsupport⟩ := positioned_reads p c h hp
  rw [bandSum_perm] at hE
  rw [bandMomentum_perm] at hF hPrim hSec
  rw [momentum_perm] at hT
  rw [← hE] at he
  have hs j := hsupport (π.symm j)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hs
  exact ⟨⟨(hV he).2.1.le, hF ▸ hf.le, hPrim ▸ hP.le, hSec ▸ hS.le, hT.le,
      (hV he).2.2.le, fun j => (hs j).1⟩, he, fun j => (hs j).2⟩

theorem event_bounded {a : Cell} (h : Bands p a) (C τ : ℝ) (V : Set ℝ) :
    Bornology.IsBounded (event c a C τ V) := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let R := a.scale / 25 / c.length
  have hR : 0 ≤ R := div_nonneg (div_nonneg h.scale.le (by norm_num)) hc.le
  apply (Metric.isBounded_closedBall (x := (0 : Shell (size a))) (r := R)).subset
  rintro k ⟨π, hπ⟩
  have hp : Positioned c a (k ∘ π) := hπ.1
  have hs := (positioned_reads p c h hp).2.2.2.2
  have hb (j : Fin (size a)) : frequency c ((k ∘ π) j) < a.scale / 25 := by
    rcases (hs j).1 with (hf | hP) | hS
    · exact hf.2.trans_lt h.fillingHard
    · rw [primary_eq h.scale] at hP
      exact hP.2.trans (h.primaryFilling.trans
        (h.fillingInterior.1.trans (h.fillingInterior.2.trans h.fillingHard)))
    · exact (secondary_bounds.mp hS).2.trans_lt
        ((boundaries p h).2.1.trans
          (h.fillingInterior.1.trans (h.fillingInterior.2.trans h.fillingHard)))
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro j
  apply (le_div_iff₀ hc).mpr
  simpa only [frequency, mul_comm c.length, Function.comp_apply, Equiv.apply_symm_apply]
    using (hb (π.symm j)).le

theorem event_volume {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hVo : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ) :
    0 < volume (event c a C τ V) ∧ volume (event c a C τ V) < ⊤ := by
  exact ⟨(event_open c a C τ hVo).measure_pos volume (event_nonempty p c h hC hne hV),
    (event_bounded p c h C τ V).measure_lt_top⟩

open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

private def scalar {n : ℕ} (S : Set (Shell n)) : Shell n → ℂ :=
  S.indicator (fun _ => ((Real.sqrt (volume S).toReal : ℝ)⁻¹ : ℝ))

private theorem scalar_memLp {n : ℕ} {S : Set (Shell n)}
    (hS : MeasurableSet S) (hfin : volume S < ⊤) : MemLp (scalar S) 2 volume :=
  memLp_indicator_const 2 hS.nullMeasurableSet _ (Or.inr hfin.ne)

private theorem scalar_nonzero {n : ℕ} {S : Set (Shell n)}
    (hpos : 0 < volume S) (hfin : volume S < ⊤) (k : Shell n) : scalar S k ≠ 0 ↔ k ∈ S := by
  have hs := Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' hfin.ne)
  by_cases hk : k ∈ S
  · simp [scalar, hk, hs.ne']
  · simp [scalar, hk]

private theorem scalar_inner_self {n : ℕ} {S : Set (Shell n)}
    (hS : MeasurableSet S) (hpos : 0 < volume S) (hfin : volume S < ⊤) :
    sectorInner (vacancyScalarSector (scalar S)) (vacancyScalarSector (scalar S)) = 1 := by
  rw [vacancyScalarSector_pairing]
  have he : (fun k => star (scalar S k) * scalar S k) =
      S.indicator (fun _ => ((((volume S).toReal)⁻¹ : ℝ) : ℂ)) := by
    funext k
    by_cases hk : k ∈ S
    · simp only [scalar, Set.indicator_of_mem hk, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      rw [← pow_two, inv_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    · simp [scalar, hk]
  rw [he, integral_indicator hS, setIntegral_const]
  change ((volume S).toReal : ℂ) * (((volume S).toReal)⁻¹ : ℝ) = 1
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin.ne).ne',
    Complex.ofReal_one]

private theorem scalar_inner_disjoint {n : ℕ} {S T : Set (Shell n)} (h : Disjoint S T) :
    sectorInner (vacancyScalarSector (scalar S)) (vacancyScalarSector (scalar T)) = 0 := by
  rw [vacancyScalarSector_pairing]
  have he (k : Shell n) : star (scalar S k) * scalar T k = 0 := by
    by_cases hS : k ∈ S
    · simp [scalar, fun hT : k ∈ T => Set.disjoint_left.mp h hS hT]
    · simp [scalar, hS]
  simp only [he, integral_zero]

/-- The normalized real, all-scalar wave on the permutation-saturated event. -/
def wave (a : Cell) (C τ : ℝ) (V : Set ℝ) : Sector (size a) :=
  vacancyScalarSector (scalar (event c a C τ V))

theorem wave_valid {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hVo : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ) :
    SymmetricSector (wave c a C τ V) := by
  have hv := event_volume p c h hC hVo hne hV
  apply vacancyScalarSector_valid (scalar_memLp (event_open c a C τ hVo).measurableSet hv.2)
  intro π k
  simp only [scalar, Set.indicator_apply, event_perm]

theorem wave_unit {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hVo : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ) :
    sectorInner (wave c a C τ V) (wave c a C τ V) = 1 := by
  have hv := event_volume p c h hC hVo hne hV
  exact scalar_inner_self (event_open c a C τ hVo).measurableSet hv.1 hv.2

theorem wave_orthogonal (a : Cell) (C τ : ℝ) (V : Set ℝ)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell (size a)) (σ : Spins (size a)) :
    wave c a C τ V (fun j => g (k j)) σ = wave c a C τ V k σ := by
  simp only [wave, vacancyScalarSector, scalar, Set.indicator_apply, event_orthogonal]

/-- All coefficients are real, so conjugation leaves the wave fixed. -/
theorem wave_conj (a : Cell) (C τ : ℝ) (V : Set ℝ)
    (k : Shell (size a)) (σ : Spins (size a)) :
    star (wave c a C τ V k σ) = wave c a C τ V k σ := by
  by_cases hσ : σ = vacancyScalarSpin (size a) <;>
    by_cases hk : k ∈ event c a C τ V <;>
    simp [wave, vacancyScalarSector, scalar, hσ, hk]


theorem wave_support {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hVo : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ)
    (k : Shell (size a)) (σ : Spins (size a)) :
    wave c a C τ V k σ ≠ 0 ↔ k ∈ event c a C τ V ∧ σ = vacancyScalarSpin (size a) := by
  have hv := event_volume p c h hC hVo hne hV
  by_cases hσ : σ = vacancyScalarSpin (size a)
  · simpa only [wave, vacancyScalarSector, hσ, ↓reduceIte, and_true] using
      scalar_nonzero hv.1 hv.2 k
  · simp [wave, vacancyScalarSector, hσ]

theorem wave_reads {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {V : Set ℝ} (hVo : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ energyWindow p a C τ)
    {k : Shell (size a)} {σ : Spins (size a)} (hk : wave c a C τ V k σ ≠ 0) :
    Reads p c a C τ k ∧
      Even (Finset.univ.filter (fun j => σ j = sc)).card ∧
      Body.bandSum c k (Body.filling a.scale) ∈ V ∧
      ∀ j, frequency c (k j) ∉ Body.low a.scale ∪ Body.hardBand a.scale := by
  obtain ⟨he, rfl⟩ := (wave_support p c h hC hVo hne hV k σ).mp hk
  obtain ⟨hr, hV, hnot⟩ := event_reads p c h hV he
  exact ⟨hr, by simpa [vacancyScalarSpin] using size_even a, hV, hnot⟩

theorem wave_pairing_zero {a : Cell} (h : Bands p a) {C τ : ℝ}
    {V W : Set ℝ} (hV : V ⊆ energyWindow p a C τ) (hW : W ⊆ energyWindow p a C τ)
    (hVW : Disjoint V W) :
    sectorInner (wave c a C τ V) (wave c a C τ W) = 0 := by
  apply scalar_inner_disjoint
  rw [Set.disjoint_left]
  intro k hkV hkW
  exact Set.disjoint_left.mp hVW (event_reads p c h hV hkV).2.1 (event_reads p c h hW hkW).2.1

open private disjoint_open_bins from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity

/-- Every finite digit count has disjoint open bins and an orthonormal all-scalar family. -/
theorem orthonormal_digits {a : Cell} (h : Bands p a) {C τ : ℝ}
    (hC : 0 < C) (N : ℕ) :
    ∃ V : Fin N → Set ℝ,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ energyWindow p a C τ) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, SymmetricSector (wave c a C τ (V i))) ∧
      ∀ i j, sectorInner (wave c a C τ (V i)) (wave c a C τ (V j)) =
        if i = j then 1 else 0 := by
  obtain ⟨V, hV, hd⟩ := disjoint_open_bins (energyWindow_open p a C τ)
    ⟨target p a, target_mem_energyWindow p h hC⟩ N
  refine ⟨V, hV, hd, fun i => wave_valid p c h hC (hV i).1 (hV i).2.1 (hV i).2.2, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact wave_unit p c h hC (hV i).1 (hV i).2.1 (hV i).2.2
  · rw [ite_eq_right hij]
    exact wave_pairing_zero p c h (hV i).2.2 (hV j).2.2 (hd hij)

/-- A finite family of filling waves extended by zero to all sectors and digits. -/
def fill (a : Cell) (C τ : ℝ) {N : ℕ} (V : Fin N → Set ℝ) (l i : ℕ) : Sector l :=
  if hl : l = size a then
    if hi : i < N then hl.symm ▸ wave c a C τ (V ⟨i, hi⟩) else 0
  else 0

@[simp] theorem fill_at_size (a : Cell) (C τ : ℝ) {N : ℕ} (V : Fin N → Set ℝ) (i : Fin N) :
    fill c a C τ V (size a) i = wave c a C τ (V i) := by
  simp [fill, i.isLt]

/-- The extended profile satisfies the frozen filling field of a moving row, pointwise. -/
theorem fill_reads {a : Cell} (h : Bands p a) {C τ : ℝ} (hC : 0 < C)
    {N : ℕ} {V : Fin N → Set ℝ}
    (hV : ∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ energyWindow p a C τ)
    (l i : ℕ) (k : Shell l) (σ : Spins l) (hk : fill c a C τ V l i k σ ≠ 0) :
    let D := Body.bandSum c k (Body.filling a.scale)
    let primary := {h | Body.marker a.scale true h ≠ 0}
    let secondary := {h | Body.secondMarker a.scale h}
    |D - (a.mid / Body.kappa p true) ^ (8 / 3 : ℝ) / a.scale| ≤ a.scale ^ (-1 + 2 * τ : ℝ) ∧
      ‖BodyPlacement.bandMomentum c k (Body.filling a.scale)‖ ≤ a.scale ^ (-1 + 2 * τ : ℝ) ∧
      ‖BodyPlacement.bandMomentum c k primary‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
      ‖BodyPlacement.bandMomentum c k secondary‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
      ‖Body.momentum c k‖ ≤ C * a.scale ^ (-1 + 2 * τ : ℝ) ∧
      |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5 / 3 + 2 * τ : ℝ) ∧
      Even (Finset.univ.filter (fun j => σ j = sc)).card ∧
      ∀ j, frequency c (k j) ∈ Body.filling a.scale ∪ primary ∪ secondary := by
  by_cases hl : l = size a
  · subst l
    by_cases hi : i < N
    · have hv := hV ⟨i, hi⟩
      change fill c a C τ V (size a) (⟨i, hi⟩ : Fin N) k σ ≠ 0 at hk
      rw [fill_at_size] at hk
      obtain ⟨⟨hE, hF, hP, hS, hT, hcharge, hs⟩, hEven, _, _⟩ :=
        wave_reads p c h hC hv.1 hv.2.1 hv.2.2 hk
      exact ⟨hE, hF, hP, hS, hT, hcharge, hEven, hs⟩
    · simp [fill, hi] at hk
  · simp [fill, hl] at hk

end QG.Scalar.Binding.MovingFilling
