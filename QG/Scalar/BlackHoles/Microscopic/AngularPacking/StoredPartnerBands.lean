import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerColumns
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

/-! Physical six- and seven-leg centres at the original stored price, and
open cut room with positive Cartesian Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.StoredPartnerBands

open StoredPolygonCoordinates StoredPartnerColumns
open private triangle triangle_sum triangle_norm from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

private def pair : Fin 2 → Space3 := ![axis 2, -axis 2]

private theorem pair_sum : ∑ j, pair j = 0 := by simp [pair, Fin.sum_univ_two]

private theorem pair_norm (j : Fin 2) : ‖pair j‖ = 1 := by
  fin_cases j <;> simp [pair, axis]

/-- The six-leg seed uses three pairs. The seven-leg seed uses a centred
equilateral triangle and two pairs. -/
def seed (odd : Bool) : Shell (count odd) :=
  match odd with
  | false => Fin.append pair (Fin.append pair pair)
  | true => Fin.append triangle (Fin.append pair pair)

theorem seed_sum (odd : Bool) : ∑ j, seed odd j = 0 := by
  cases odd
  · change (∑ j : Fin (2+(2+2)), Fin.append pair (Fin.append pair pair) j) = 0
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, pair_sum, add_zero]
  · change (∑ j : Fin (3+(2+2)), Fin.append triangle (Fin.append pair pair) j) = 0
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, pair_sum, triangle_sum, add_zero]

theorem seed_norm (odd : Bool) (j : Fin (count odd)) : ‖seed odd j‖ = 1 := by
  cases odd
  · change ‖Fin.append pair (Fin.append pair pair) j‖ = 1
    refine Fin.addCases (m := 2) (n := 2+2) (fun i => ?_) (fun v => ?_) j
    · simp [pair_norm]
    · rw [Fin.append_right]
      exact Fin.addCases (m := 2) (n := 2) (fun i => by simpa only [Fin.append_left] using pair_norm i)
        (fun i => by simpa only [Fin.append_right] using pair_norm i) v
  · change ‖Fin.append triangle (Fin.append pair pair) j‖ = 1
    refine Fin.addCases (m := 3) (n := 2+2) (fun i => ?_) (fun v => ?_) j
    · simp [triangle_norm]
    · rw [Fin.append_right]
      exact Fin.addCases (m := 2) (n := 2) (fun i => by simpa only [Fin.append_left] using pair_norm i)
        (fun i => by simpa only [Fin.append_right] using pair_norm i) v

private theorem count_pos (odd : Bool) : 0 < count odd := by cases odd <;> decide

def centre (c : Constants) (e : ℝ) (odd : Bool) : Shell (count odd) :=
  ((e / count odd) / c.length) • seed odd

theorem centre_frequency (c : Constants) (e : ℝ) (he : 0 < e) (odd : Bool) (j : Fin (count odd)) :
    frequency c (centre c e odd j) = e / count odd := by
  have hn : (0:ℝ) < count odd := Nat.cast_pos.mpr (count_pos odd)
  have hh := div_pos (div_pos he hn) (length_pos c)
  simp only [frequency, centre, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    seed_norm, mul_one]
  field_simp [(length_pos c).ne']

theorem centre_price (c : Constants) (e : ℝ) (he : 0 < e) (odd : Bool) :
    Body.energy c (centre c e odd) = e ∧ Body.momentum c (centre c e odd) = 0 := by
  constructor
  · simp only [Body.energy, centre_frequency c e he odd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : (count odd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (count_pos odd).ne'
    field_simp
  · simp [Body.momentum, centre, ← Finset.smul_sum, seed_sum]

def room (s : IdleLaw.Setting) (e C : ℝ) : Prop :=
  ∀ odd : Bool, e / count odd ∈ interior (BodyPlacement.partnerBand s C)

def event (c : Constants) (s : IdleLaw.Setting) (e δ C : ℝ) (odd : Bool) :
    Set (Shell (count odd)) :=
  {k | (∀ j, frequency c (k j) ∈ interior (BodyPlacement.partnerBand s C)) ∧
    |Body.energy c k-e| + ‖Body.momentum c k‖ < δ}

theorem event_open (c : Constants) (s : IdleLaw.Setting) (e δ C : ℝ) (odd : Bool) :
    IsOpen (event c s e δ C odd) := by
  have hleg (j : Fin (count odd)) : Continuous (fun k : Shell (count odd) => frequency c (k j)) := by
    unfold frequency
    fun_prop
  have hE : Continuous (Body.energy c : Shell (count odd) → ℝ) :=
    continuous_finsetSum _ fun j _ => hleg j
  have hP : Continuous (Body.momentum c : Shell (count odd) → Space3) := by
    unfold Body.momentum
    fun_prop
  have he : event c s e δ C odd =
      (⋂ j : Fin (count odd), (fun k => frequency c (k j)) ⁻¹' interior (BodyPlacement.partnerBand s C)) ∩
      {k | |Body.energy c k-e| + ‖Body.momentum c k‖ < δ} := by ext k; simp [event]
  rw [he]
  exact (isOpen_iInter_of_finite fun j => isOpen_interior.preimage (hleg j)).inter
    (isOpen_lt (((hE.sub continuous_const).abs).add hP.norm) continuous_const)

theorem centre_mem (c : Constants) {s : IdleLaw.Setting} {e δ C : ℝ}
    (he : 0 < e) (hδ : 0 < δ) (h : room s e C) (odd : Bool) :
    centre c e odd ∈ event c s e δ C odd := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [centre_frequency c e he odd]
    exact h odd
  · rw [(centre_price c e he odd).1, (centre_price c e he odd).2]
    simpa only [sub_self, abs_zero, norm_zero, zero_add] using hδ

theorem event_positive (c : Constants) {s : IdleLaw.Setting} {e δ C : ℝ}
    (he : 0 < e) (hδ : 0 < δ) (h : room s e C) (odd : Bool) :
    0 < volume (event c s e δ C odd) :=
  (event_open c s e δ C odd).measure_pos volume ⟨_, centre_mem c he hδ h odd⟩

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

/-- An occupied port carries at least one frequency at the scale of the
selected opening. Its original grid price gives a lower bound on d.partner. -/
theorem original_price_lower (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    PartnerPorts.bandScale s / P.ports.C ≤ P.d.partner := by
  obtain ⟨ν, hν⟩ := P.ports.usedNonempty
  have hp := P.ports.price ν hν
  have hpos : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hne : ν.support.Nonempty := by
    by_contra! hh
    have hz := Finsupp.support_eq_empty.mp hh
    simp [hz, index, IdleLaw.mass] at hp
    linarith
  obtain ⟨j, hj⟩ := hne
  have hl := P.ports.usedLines ν hν j hj
  have hcentre : IdleLaw.mass s j.2 ∈ PartnerPorts.portBand P.d j.2 := by
    change (IdleLaw.mass s j.2 - IdleLaw.mass s j.2) / (2 * Real.pi / period P.d) ∈
      Ioo (-(1 + P.d.ε) / 2) ((1 + P.d.ε) / 2)
    have hε := P.d.allowed.2.2.2.2.2.1.1
    rw [sub_self, zero_div]
    constructor <;> linarith
  have hle : j.2 ≤ index ν := by
    unfold index Finsupp.sum
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))).trans
      (Finset.single_le_sum (f := fun i => i.2 * ν i) (fun _ _ => Nat.zero_le _) hj)
  exact ((P.ports.bands j.2 hl hcentre).1).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) P.ports.spacingPositive.le).trans_eq hp)

/-- A band constant with explicit room for all six- and seven-leg centres. -/
theorem room_of_original_price (P : QG.Canonical.BH.IdleLaw.Opening B s) {C : ℝ}
    (h₁ : 7 * P.ports.C < C) (h₂ : P.d.C < C) :
    room s P.d.partner C := by
  have hr : 0 < PartnerPorts.bandScale s := by unfold PartnerPorts.bandScale r; positivity
  have hp := original_price_lower P
  have hpc : 0 < P.ports.C := zero_lt_one.trans P.ports.large
  have hc : 0 < C := (mul_pos (by norm_num) hpc).trans h₁
  have hu : P.d.partner ≤ P.d.C * PartnerPorts.bandScale s := P.d.allowed.2.2.2.2.2.2.2.2.2
  intro odd
  have hn : (0:ℝ) < count odd := Nat.cast_pos.mpr (count_pos odd)
  have h7 : (count odd : ℝ) ≤ 7 := by cases odd <;> norm_num [StoredPartnerColumns.count]
  have h1 : (1:ℝ) ≤ count odd := by cases odd <;> norm_num [StoredPartnerColumns.count]
  change P.d.partner / count odd ∈ interior (Icc (PartnerPorts.bandScale s / C)
    (C * PartnerPorts.bandScale s))
  rw [interior_Icc]
  constructor
  · have hh : (count odd : ℝ) * P.ports.C < C :=
      (mul_le_mul_of_nonneg_right h7 hpc.le).trans_lt h₁
    have hscale := div_lt_div_of_pos_left hr (mul_pos hn hpc) hh
    exact hscale.trans_le (by
      rw [mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hp hn.le)
  · have hz : 0 ≤ P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1.le
    calc
      P.d.partner / count odd ≤ P.d.partner := (div_le_iff₀ hn).mpr (le_mul_of_one_le_right hz h1)
      _ ≤ P.d.C * PartnerPorts.bandScale s := hu
      _ < C * PartnerPorts.bandScale s := mul_lt_mul_of_pos_right h₂ hr

end QG.Scalar.Microscopic.StoredPartnerBands
