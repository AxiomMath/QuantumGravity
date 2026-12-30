import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassTruncation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! The literal finite-design main mass rate at continuous normalized mass. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators NNReal

namespace QG.Scalar.Microscopic.MainMassReference

open MainMassDrift
open QG.Scalar.Barriers
open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
open private stationaryBinGrid stationaryBinGrid_bounds stationaryBinGrid_card
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace
open private cavityFrequency cavityTransmission from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace

variable {s : IdleLaw.Setting}

/-- The fixed main bin list of the design, independent of the source index. -/
def mainBins (d : Mesh s) : Finset Bin :=
  d.list ×ˢ stationaryBinGrid (s.2.1 * spacing s) d.low d.high

/-- Dimensionless oscillator frequency used in the main mass drift. -/
def scaledFrequency (s : IdleLaw.Setting) (j : ℕ) : ℝ :=
  s.2.1 * IdleLaw.mass s j

theorem mem_mainBins_iff (d : Mesh s) (hM : 0 < s.2.1) (hL : 0 < length₂ s) (i : Bin) :
    i ∈ mainBins d ↔ i.1 ∈ d.list ∧ scaledFrequency s i.2 ∈ Icc d.low d.high := by
  let ω := s.2.1 * spacing s
  have hω : 0 < ω := mul_pos hM (div_pos (by positivity) (mul_pos hM hL))
  have he : (i.2 : ℝ) * ω = scaledFrequency s i.2 := by
    unfold scaledFrequency IdleLaw.mass ω
    ring
  rw [mainBins, Finset.mem_product]
  refine and_congr_right fun _ => ⟨fun hi => he ▸
    (stationaryBinGrid_bounds hω d.allowed.2.1 d.allowed.2.2.1.le hi).2, fun hi => ?_⟩
  rw [← he] at hi
  exact Finset.mem_Icc.mpr ⟨(Nat.ceil_le.mpr ((div_le_iff₀ hω).mpr hi.1)),
    (Nat.le_floor ((le_div_iff₀ hω).mpr hi.2))⟩

/-- At every main source the actual allocation is the same fixed design list. -/
theorem mainBins_eq_allocated {d : Mesh s} (D : Allocation d) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) :
    mainBins d = D.I m := by
  ext i
  rw [mem_mainBins_iff d hM hL, D.bands, listed, ite_eq_left hm]
  refine ⟨fun hi => ⟨?_, hi⟩, And.right⟩
  by_contra! hz
  have hj : i.2 = 0 := Nat.eq_zero_of_le_zero hz
  have hlo := hi.2.1
  rw [hj, scaledFrequency, IdleLaw.mass, Nat.cast_zero, zero_mul, mul_zero] at hlo
  exact d.allowed.2.1.not_ge hlo

/-- One bin's contribution to the positive finite-design debit rate at normalized mass. -/
def mainBinRate (d : Mesh s) (F : Barrier) (i : Bin) (x : ℝ) : ℝ :=
  let k := scaledFrequency s i.2
  k * (Γ F i.1.type i.1.degree (x * k) / (Real.exp (2 * d.rate * (x * k)) - 1))

/-- The positive finite-design rate at continuous normalized mass. The signed mass drift is
its negative. -/
def mainMassRate (d : Mesh s) (F : Barrier) (x : ℝ) : ℝ :=
  (∑ i ∈ mainBins d, mainBinRate d F i x) / length₂ s

/-- At an actual main source the continuous rate is precisely the
nominal thinned product mean per unit length₂. -/
theorem mainMassRate_eq_nominal {d : Mesh s} {F : Barrier} (g : Gates F d)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) :
    mainMassRate d F (IdleLaw.mass s m / s.2.1) =
      productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m) / length₂ s := by
  unfold mainMassRate
  rw [mainBins_eq_allocated g.slots hM hL hm]
  congr 1
  unfold productMean
  have hterm (i : g.slots.I m) :
      s.2.1 * cavityFrequency g.slots m i *
        (cavityTransmission g.slots F m i /
          (Real.exp (2 * d.rate * IdleLaw.mass s m * cavityFrequency g.slots m i) - 1)) =
      mainBinRate d F i.val (IdleLaw.mass s m / s.2.1) := by
    have harg : IdleLaw.mass s m / s.2.1 * scaledFrequency s i.val.2 =
        IdleLaw.mass s m * IdleLaw.mass s i.val.2 := by
      unfold scaledFrequency
      field_simp
    simp only [mainBinRate]
    rw [harg]
    simp only [cavityFrequency, cavityTransmission, scaledFrequency]
    rw [mul_assoc (2 * d.rate)]
  simp_rw [hterm]
  exact (Finset.sum_coe_sort (g.slots.I m) (fun i =>
    mainBinRate d F i (IdleLaw.mass s m / s.2.1))).symm

/-- The unnormalized nominal mean is the finite-design rate times the mesh length. -/
theorem length_mul_mainMassRate_eq_nominal {d : Mesh s} {F : Barrier} (g : Gates F d)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) :
    length₂ s * mainMassRate d F (IdleLaw.mass s m / s.2.1) =
      productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m) := by
  rw [mainMassRate_eq_nominal g hM hL hm, mul_comm, div_mul_cancel₀ _ hL.ne']

/-- Uniform cardinal bound for the fixed main design, with no source-index witness. -/
theorem mainBins_card_le (d : Mesh s) (hM : 0 < s.2.1) (hL : 1 ≤ length₂ s)
    {H K : ℝ} (hH : d.high ≤ H) (hK : (d.list.card : ℝ) ≤ K) :
    ((mainBins d).card : ℝ) ≤ K * (H / (2 * Real.pi) + 1) * length₂ s := by
  let L := length₂ s
  let ω := s.2.1 * spacing s
  have hL₀ := zero_lt_one.trans_le hL
  have hω : 0 < ω := mul_pos hM (div_pos (by positivity) (mul_pos hM hL₀))
  have hpos : 0 ≤ d.high := (d.allowed.2.1.trans d.allowed.2.2.1).le
  have hn : ((stationaryBinGrid ω d.low d.high).card : ℝ) ≤ H / (2 * Real.pi) * L + 1 := by
    let B := Finset.range (⌊d.high / ω⌋₊ + 1)
    have hsub : stationaryBinGrid ω d.low d.high ⊆ B := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    unfold B at hc
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hc
    have hdiv : d.high / ω ≤ H / (2 * Real.pi) * L := calc
      _ ≤ H / ω := div_le_div_of_nonneg_right hH hω.le
      _ = _ := by rw [show ω = 2 * Real.pi / L from spacing_mul_mass hM hL₀]; field_simp
    exact hc.trans (add_le_add_left ((Nat.floor_le (div_nonneg hpos hω.le)).trans hdiv) 1)
  rw [mainBins, Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ K * (H / (2 * Real.pi) * L + 1) :=
      mul_le_mul hK hn (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hK)
    _ ≤ K * ((H / (2 * Real.pi) + 1) * L) := by
      apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans hK)
      linarith only [hL]
    _ = _ := by ring


/-- A fixed finite family of valid barrier modes has a joint transmission derivative bound
over a compact positive argument interval. -/
theorem gamma_derivative_bound (F : Barrier) (modes : Finset ModeIndex)
    {p q : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i ∈ modes, ∀ z ∈ Icc p q, ‖deriv (Γ F i.type i.degree) z‖ ≤ C := by
  have hlocal (i : modes) : ∃ C : ℝ, ∀ z ∈ Icc p q,
      ‖deriv (Γ F i.val.type i.val.degree) z‖ ≤ C := by
    have hc := (gamma_smooth F i.val.high 1).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    exact isCompact_Icc.exists_bound_of_continuousOn (hc.mono fun _ hz => hp.trans_le hz.1)
  choose bound hbound using hlocal
  let C := ∑ i : modes, max (bound i) 0
  refine ⟨C, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro i hi z hz
  let j : modes := ⟨i, hi⟩
  exact (hbound j z hz).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_right (bound k) 0) (Finset.mem_univ j)))

private def thermalKernel (F : Barrier) (i : ModeIndex) (r z : ℝ) : ℝ :=
  Γ F i.type i.degree z / (Real.exp (2 * r * z) - 1)

private theorem thermalKernel_lipschitz_bound (F : Barrier) (i : ModeIndex)
    {p q ρ rmax C r : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hr₁ : ρ ≤ r) (hr₂ : r ≤ rmax)
    (hC : 0 ≤ C) (hder : ∀ z ∈ Icc p q, ‖deriv (Γ F i.type i.degree) z‖ ≤ C)
    {z z' : ℝ} (hz : z ∈ Icc p q) (hz' : z' ∈ Icc p q) :
    let b := Real.exp (2 * ρ * p) - 1
    |thermalKernel F i r z - thermalKernel F i r z'| ≤
      (C / b + (2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2) * |z - z'| := by
  let b := Real.exp (2 * ρ * p) - 1
  let d (v : ℝ) := Real.exp (2 * r * v) - 1
  let P (v : ℝ) := (d v)⁻¹
  let G := Γ F i.type i.degree
  let k := thermalKernel F i r
  have hr := hρ.trans_le hr₁
  have hrmax := hr.trans_le hr₂
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hdiff (v : ℝ) (hv : v ∈ Icc p q) :
      ∃ a : ℝ, HasDerivAt k a v ∧
        ‖a‖ ≤ C / b + (2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2 := by
    have hv₀ := hp.trans_le hv.1
    have hd : b ≤ d v := by
      unfold b d
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr₁ (by norm_num)) hv.1 hp.le (by positivity)
    have hd₀ := hb.trans_le hd
    have hnum : 2 * r * Real.exp (2 * r * v) ≤ 2 * rmax * Real.exp (2 * rmax * q) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hr₂ (by norm_num)) _ (Real.exp_pos _).le (by positivity)
      exact Real.exp_le_exp.mpr
        (mul_le_mul (mul_le_mul_of_nonneg_left hr₂ (by norm_num)) hv.2 hv₀.le (by positivity))
    have hdD : HasDerivAt d (2 * r * Real.exp (2 * r * v)) v := by
      have he : HasDerivAt (fun y : ℝ => 2 * r * y) (2 * r) v := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul (2 * r)
      simpa only [d, mul_comm (Real.exp _)] using he.exp.sub_const 1
    have hdP : HasDerivAt P (-(2 * r * Real.exp (2 * r * v)) / d v ^ 2) v :=
      hdD.inv hd₀.ne'
    have hdG : HasDerivAt G (deriv G v) v :=
      ((gamma_smooth F i.high 1).differentiableOn (by norm_num)).differentiableAt (lt_mem_nhds hv₀) |>.hasDerivAt
    have hGP : HasDerivAt k
        (deriv G v * P v + G v * (-(2 * r * Real.exp (2 * r * v)) / d v ^ 2)) v := by
      rw [show k = G * P from funext fun _ => div_eq_mul_inv _ _]
      exact hdG.mul hdP
    have hG := transmission_bounds F i.high hv₀
    have hP : ‖P v‖ ≤ b⁻¹ := by
      unfold P
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le)]
      exact inv_anti₀ hb hd
    have hPd : ‖-(2 * r * Real.exp (2 * r * v)) / d v ^ 2‖ ≤
        (2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2 := by
      rw [Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 * r * Real.exp (2 * r * v)),
        abs_of_nonneg (sq_nonneg (d v))]
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hd _)
    refine ⟨_, hGP, (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [norm_mul, div_eq_mul_inv]
      exact mul_le_mul (hder v hv) hP (norm_nonneg _) hC
    · rw [norm_mul, Real.norm_of_nonneg hG.1.le, ← one_mul ((2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2)]
      exact mul_le_mul hG.2 hPd (norm_nonneg _) zero_le_one
  have hdif (v : ℝ) (hv : v ∈ Icc p q) : DifferentiableAt ℝ k v :=
    (hdiff v hv).choose_spec.1.differentiableAt
  have hnorm (v : ℝ) (hv : v ∈ Icc p q) : ‖deriv k v‖ ≤
      C / b + (2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2 := by
    obtain ⟨a, ha, hbnd⟩ := hdiff v hv
    rwa [ha.deriv]
  simpa only [k, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) hdif hnorm (convex_Icc p q) hz' hz

/-- Uniform Lipschitz control of the fixed finite main mass rate across
meshes. The constant depends only on the barrier, fixed mode set,
compact mass interval, rate floor, spectral edges and line count. -/
theorem mainMassRate_uniform_lipschitz (F : Barrier) (modes : Finset ModeIndex)
    (ρ a H K xlo xhi : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hxlo : 0 < xlo) :
    ∃ C : ℝ≥0, ∀ {s : IdleLaw.Setting} (d : Mesh s),
      0 < s.2.1 → 1 ≤ length₂ s →
      ρ ≤ d.rate → a ≤ d.low → d.high ≤ H → (d.list.card : ℝ) ≤ K → d.list ⊆ modes →
      LipschitzOnWith C (mainMassRate d F) (Icc xlo xhi) := by
  let p := xlo * a
  let q := xhi * H
  let rmax := 4 * Real.pi
  let b := Real.exp (2 * ρ * p) - 1
  let N := K * (H / (2 * Real.pi) + 1)
  have hp : 0 < p := mul_pos hxlo ha
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hrmax : 0 < rmax := by unfold rmax; positivity
  obtain ⟨D, hD, hder⟩ := gamma_derivative_bound F modes (q := q) hp
  let C := D / b + (2 * rmax * Real.exp (2 * rmax * q)) / b ^ 2
  have hN : 0 ≤ N := by unfold N; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨⟨N * (H ^ 2 * C), by positivity⟩,
    fun {s} d hM hL hrate hlo hhi hcard hmodes => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  let L := length₂ s
  have hL₀ := zero_lt_one.trans_le hL
  have hn : ((mainBins d).card : ℝ) ≤ N * L := mainBins_card_le d hM hL hhi hcard
  have hbin (i : Bin) (hi : i ∈ mainBins d) :
      |mainBinRate d F i x - mainBinRate d F i y| ≤ H ^ 2 * C * |x - y| := by
    let k := scaledFrequency s i.2
    obtain ⟨hiM, hik⟩ := (mem_mainBins_iff d hM hL₀ i).mp hi
    have hk₀ : a ≤ k := hlo.trans hik.1
    have hk : 0 < k := ha.trans_le hk₀
    have hkH : k ≤ H := hik.2.trans hhi
    have hz (v : ℝ) (hv : v ∈ Icc xlo xhi) : v * k ∈ Icc p q :=
      ⟨mul_le_mul hv.1 hk₀ ha.le (hxlo.le.trans hv.1),
        mul_le_mul hv.2 hkH hk.le (hxlo.le.trans (hv.1.trans hv.2))⟩
    have hker := thermalKernel_lipschitz_bound F i.1 hp hρ hrate
      (show d.rate ≤ rmax from d.allowed.2.2.2.2.1.2.le) hD
      (hder i.1 (hmodes hiM)) (hz x hx) (hz y hy)
    change |k * thermalKernel F i.1 d.rate (x * k) -
      k * thermalKernel F i.1 d.rate (y * k)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hk.le]
    calc
      _ ≤ k * (C * |x * k - y * k|) := mul_le_mul_of_nonneg_left hker hk.le
      _ = k ^ 2 * C * |x - y| := by rw [← sub_mul, abs_mul, abs_of_nonneg hk.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hkH _) hC) (abs_nonneg _)
  rw [Real.dist_eq, Real.dist_eq]
  change |(∑ i ∈ mainBins d, mainBinRate d F i x) / L -
    (∑ i ∈ mainBins d, mainBinRate d F i y) / L| ≤ N * (H ^ 2 * C) * |x - y|
  rw [← sub_div, abs_div, abs_of_pos hL₀, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hL₀).mpr
  calc
    _ ≤ ∑ i ∈ mainBins d, |mainBinRate d F i x - mainBinRate d F i y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ mainBins d, H ^ 2 * C * |x - y| := Finset.sum_le_sum hbin
    _ = (mainBins d).card * (H ^ 2 * C * |x - y|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N * L) * (H ^ 2 * C * |x - y|) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring


/-- A mesh-independent lower rate from the literal monopole bins and
the certified static transmission lower bound. The width condition
allows at least a linear-in-length number of distinct monopole bins. -/
theorem mainMassRate_positive_lower (d : Mesh s) (F : Barrier) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {a H w xlo xhi x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hxlo : 0 < xlo) (hx : x ∈ Icc xlo xhi)
    (hlo : a ≤ d.low) (hhi : d.high ≤ H) (hwidth : w ≤ d.high - d.low)
    (hstep : 2 * (2 * Real.pi / length₂ s) ≤ w) :
    let p := xlo * a
    let q := xhi * H
    let lower := (w / (4 * Real.pi)) *
      (a * ((16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (8 * Real.pi * q) - 1)))
    0 < lower ∧ lower ≤ mainMassRate d F x := by
  let L := length₂ s
  let ω := s.2.1 * spacing s
  let p := xlo * a
  let q := xhi * H
  let B := 16 * p ^ 2 / (1 + 16 * q ^ 2)
  let D := Real.exp (8 * Real.pi * q) - 1
  let β := a * (B / D)
  let P := stationaryBinGrid ω d.low d.high
  let f (j : ℕ) : Bin := (monopole, j)
  let J := P.image f
  have hlo₀ : 0 < d.low := d.allowed.2.1
  have hH₀ : 0 < H := (hlo₀.trans d.allowed.2.2.1).trans_le hhi
  have hx₀ := hxlo.trans_le hx.1
  have hq : 0 < q := mul_pos (hx₀.trans_le hx.2) hH₀
  have hp : 0 < p := mul_pos hxlo ha
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hβ : 0 < β := mul_pos ha (div_pos hB hD)
  have hω : 0 < ω := mul_pos hM (div_pos (by positivity) (mul_pos hM hL))
  have hunit : ω = 2 * Real.pi / L := spacing_mul_mass hM hL
  have hcount : (w / (4 * Real.pi)) * L ≤ (J.card : ℝ) := by
    have hcard : J.card = P.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    rw [hcard]
    have hh := stationaryBinGrid_card hω hlo₀ ((show 2 * ω ≤ w by rw [hunit]; exact hstep).trans hwidth)
    calc
      _ = w / (2 * ω) := by rw [hunit]; field_simp; ring
      _ ≤ (d.high - d.low) / (2 * ω) :=
        div_le_div_of_nonneg_right hwidth (mul_nonneg (by norm_num) hω.le)
      _ ≤ _ := hh
  have hsub : J ⊆ mainBins d := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨d.allowed.1.1, hj⟩
  have hbin (i : Bin) (hi : i ∈ mainBins d) :
      a ≤ scaledFrequency s i.2 ∧
      x * scaledFrequency s i.2 ∈ Icc p q := by
    have hiB := ((mem_mainBins_iff d hM hL i).mp hi).2
    have hka := hlo.trans hiB.1
    have hkH := hiB.2.trans hhi
    refine ⟨hka, mul_le_mul hx.1 hka ha.le hx₀.le,
      mul_le_mul hx.2 hkH (ha.le.trans hka) (hx₀.le.trans hx.2)⟩
  have hpos (i : Bin) (hi : i ∈ mainBins d) : 0 ≤ mainBinRate d F i x := by
    obtain ⟨hk, hz⟩ := hbin i hi
    have hz₀ := hp.trans_le hz.1
    have hden := sub_pos.mpr (Real.one_lt_exp_iff.mpr (show 0 < 2 * d.rate * (x * scaledFrequency s i.2)
      from mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) hz₀))
    exact mul_nonneg (ha.le.trans hk) (div_nonneg (transmission_bounds F i.1.high hz₀).1.le hden.le)
  have hmono (i : Bin) (hi : i ∈ J) : β ≤ mainBinRate d F i x := by
    obtain ⟨hk, hz⟩ := hbin i (hsub hi)
    have hin : i.1 = monopole := by
      obtain ⟨j, _, hi⟩ := Finset.mem_image.mp hi
      rw [← hi]
    let z := x * scaledFrequency s i.2
    have hz₀ : 0 < z := hp.trans_le hz.1
    have hΓ : B ≤ Γ F i.1.type i.1.degree z := by
      rw [hin]
      refine le_trans ?_ (gamma_monopole_static F hz₀)
      unfold B
      have h0 := pow_le_pow_left₀ hp.le hz.1 2
      have h1 := pow_le_pow_left₀ hz₀.le hz.2 2
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h0 (by norm_num))
        (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) 1)
    have hden₀ : 0 < Real.exp (2 * d.rate * z) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) hz₀))
    have hden : Real.exp (2 * d.rate * z) - 1 ≤ D := by
      unfold D
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      have hr := d.allowed.2.2.2.2.1.2.le
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hz.2 hz₀.le
        (by positivity : 0 ≤ 2 * (4 * Real.pi))
      linarith only [h]
    exact mul_le_mul hk (div_le_div₀ (transmission_bounds F i.1.high hz₀).1.le hΓ hden₀ hden)
      (div_nonneg hB.le hD.le) (ha.le.trans hk)
  change 0 < (w / (4 * Real.pi)) * β ∧ (w / (4 * Real.pi)) * β ≤ mainMassRate d F x
  refine ⟨mul_pos (div_pos hw (by positivity)) hβ, ?_⟩
  unfold mainMassRate
  apply (le_div_iff₀ hL).mpr
  calc
    _ = ((w / (4 * Real.pi)) * L) * β := by ring
    _ ≤ J.card * β := mul_le_mul_of_nonneg_right hcount hβ.le
    _ = ∑ _i ∈ J, β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, mainBinRate d F i x := Finset.sum_le_sum hmono
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hpos i hi)

end QG.Scalar.Microscopic.MainMassReference
