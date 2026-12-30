import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassReference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Temperature derivatives of the conditional main-list word likelihood. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped BigOperators Classical Topology

namespace QG.Scalar.Microscopic.MainWordTemperature

open MainMassReference QG.Scalar.Barriers
open private thermalParameter thermalParameter_bounds cavityFrequency cavityTransmission
  cavityTransmission_bounds conditional_eq_geometric from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace

/-- The positive logarithm argument on the relevant temperature and transmission domain. -/
def shiftedExp (k r β : ℝ) : ℝ := Real.exp (k * β) - r

def shiftedScore (k r β : ℝ) : ℝ := k * Real.exp (k * β) / shiftedExp k r β

def shiftedCurvature (k r β : ℝ) : ℝ := -(r * k ^ 2 * Real.exp (k * β)) / shiftedExp k r β ^ 2

def binScore (k T : ℝ) (count : ℕ) (β : ℝ) : ℝ :=
  shiftedScore k 1 β - ((count : ℝ) + 1) * shiftedScore k (1 - T) β

def binCurvature (k T : ℝ) (count : ℕ) (β : ℝ) : ℝ :=
  shiftedCurvature k 1 β - ((count : ℝ) + 1) * shiftedCurvature k (1 - T) β

private theorem shiftedExp_pos {k r β : ℝ} (hk : 0 < k) (hr : r ≤ 1) (hβ : 0 < β) :
    0 < shiftedExp k r β :=
  sub_pos.mpr (hr.trans_lt (Real.one_lt_exp_iff.mpr (mul_pos hk hβ)))

private theorem shiftedExp_sub_transmission (k T β : ℝ) :
    shiftedExp k (1 - T) β = shiftedExp k 1 β + T := by
  unfold shiftedExp
  ring

private theorem thermalParameter_ratio {k T β : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (hβ : 0 < β) :
    thermalParameter k T β = T / shiftedExp k (1 - T) β := by
  let D := shiftedExp k 1 β
  have hD : 0 < D := shiftedExp_pos hk le_rfl hβ
  have hDT : 0 < D + T := add_pos_of_pos_of_nonneg hD hT
  rw [shiftedExp_sub_transmission]
  have hE : Real.exp (β * k) - 1 = D := by rw [mul_comm]; rfl
  rw [thermalParameter, hE]
  change (T / D) / (1 + T / D) = T / (D + T)
  rw [show 1 + T / D = (D + T) / D by field_simp [hD.ne']]
  field_simp [hD.ne', hDT.ne']

private theorem one_sub_thermalParameter_ratio {k T β : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (hβ : 0 < β) :
    1 - thermalParameter k T β = shiftedExp k 1 β / shiftedExp k (1 - T) β := by
  rw [thermalParameter_ratio hk hT hβ, shiftedExp_sub_transmission]
  have hden := add_pos_of_pos_of_nonneg (shiftedExp_pos hk le_rfl hβ) hT
  field_simp [hden.ne']
  ring

/-- A closed transmission line has only the vacuum outcome, at every temperature. -/
theorem binWeight_zero_transmission (k β : ℝ) (count : ℕ) :
    geometricOccupationWeight (thermalParameter k 0 β) count = if count = 0 then 1 else 0 := by
  cases count <;> simp [thermalParameter, geometricOccupationWeight]

/-- A bin has positive weight precisely if it is empty or has open transmission. -/
theorem binWeight_pos_iff {k T β : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (hβ : 0 < β) (count : ℕ) :
    0 < geometricOccupationWeight (thermalParameter k T β) count ↔ count = 0 ∨ 0 < T := by
  rcases hT.eq_or_lt with h | h
  · rw [← h, binWeight_zero_transmission]
    split_ifs with hz <;> simp [hz]
  · have hq : 0 < thermalParameter k T β := by
      rw [thermalParameter_ratio hk h.le hβ]
      exact div_pos h (shiftedExp_pos hk (sub_le_self _ h.le) hβ)
    have he := (thermalParameter_bounds hk h.le hβ).2
    simpa only [h, or_true, iff_true, geometricOccupationWeight] using
      mul_pos (sub_pos.mpr he) (pow_pos hq count)

private theorem log_binWeight_eq {k T β : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (hβ : 0 < β)
    {count : ℕ} (hcount : count = 0 ∨ 0 < T) :
    Real.log (geometricOccupationWeight (thermalParameter k T β) count) =
      Real.log (shiftedExp k 1 β) - ((count : ℝ) + 1) * Real.log (shiftedExp k (1 - T) β) +
        (if count = 0 then 0 else (count : ℝ) * Real.log T) := by
  have hD := shiftedExp_pos hk le_rfl hβ
  have hA := shiftedExp_pos hk (sub_le_self _ hT) hβ
  cases count with
  | zero =>
    simp only [geometricOccupationWeight, pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul,
      ite_true, add_zero, one_sub_thermalParameter_ratio hk hT hβ]
    exact Real.log_div hD.ne' hA.ne'
  | succ count =>
    have hT₀ : 0 < T := hcount.resolve_left (Nat.succ_ne_zero _)
    have hq : 0 < thermalParameter k T β := by
      rw [thermalParameter_ratio hk hT hβ]
      exact div_pos hT₀ hA
    rw [geometricOccupationWeight, Real.log_mul (sub_pos.mpr (thermalParameter_bounds hk hT hβ).2).ne'
      (pow_ne_zero _ hq.ne'), Real.log_pow, one_sub_thermalParameter_ratio hk hT hβ,
      thermalParameter_ratio hk hT hβ, Real.log_div hD.ne' hA.ne', Real.log_div hT₀.ne' hA.ne',
      ite_eq_right (Nat.succ_ne_zero _)]
    ring

private theorem hasDerivAt_exp_mul (k β : ℝ) :
    HasDerivAt (fun v => Real.exp (k * v)) (k * Real.exp (k * β)) β := by
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id β).const_mul k).exp

private theorem hasDerivAt_shiftedLog {k r β : ℝ} (h : shiftedExp k r β ≠ 0) :
    HasDerivAt (fun v => Real.log (shiftedExp k r v)) (shiftedScore k r β) β :=
  ((hasDerivAt_exp_mul k β).sub_const r).log h

private theorem hasDerivAt_shiftedScore {k r β : ℝ} (h : shiftedExp k r β ≠ 0) :
    HasDerivAt (shiftedScore k r) (shiftedCurvature k r β) β := by
  have he := hasDerivAt_exp_mul k β
  have hd := (he.const_mul k).fun_div (he.sub_const r) h
  have heq : (k * (k * Real.exp (k * β)) * (Real.exp (k * β) - r) -
      k * Real.exp (k * β) * (k * Real.exp (k * β))) / (Real.exp (k * β) - r) ^ 2 =
      shiftedCurvature k r β := by
    unfold shiftedCurvature shiftedExp
    ring
  rw [← heq]
  exact hd

private theorem hasDerivAt_binLog {k T β : ℝ} {count : ℕ} (hk : 0 < k) (hT : 0 ≤ T)
    (hβ : 0 < β) (hcount : count = 0 ∨ 0 < T) :
    HasDerivAt (fun v => Real.log (geometricOccupationWeight (thermalParameter k T v) count))
      (binScore k T count β) β := by
  have hd := (hasDerivAt_shiftedLog (shiftedExp_pos hk le_rfl hβ).ne').sub
    ((hasDerivAt_shiftedLog (shiftedExp_pos hk (sub_le_self 1 hT) hβ).ne').const_mul ((count : ℝ) + 1))
  refine (hd.add_const (if count = 0 then 0 else (count : ℝ) * Real.log T)).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ v in 𝓝 β, 0 < v := Ioi_mem_nhds hβ
  filter_upwards [hnear] with v hv
  exact log_binWeight_eq hk hT hv hcount

private theorem hasDerivAt_binScore {k T β : ℝ} (count : ℕ) (hk : 0 < k) (hT : 0 ≤ T)
    (hβ : 0 < β) : HasDerivAt (binScore k T count) (binCurvature k T count β) β :=
  (hasDerivAt_shiftedScore (shiftedExp_pos hk le_rfl hβ).ne').sub
    ((hasDerivAt_shiftedScore (shiftedExp_pos hk (sub_le_self 1 hT) hβ).ne').const_mul ((count : ℝ) + 1))


variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The physical transmission at the fixed incoming mass of the contact. -/
def binTransmission (s : IdleLaw.Setting) (F : Barrier) (m : ℕ) (i : Bin) : ℝ :=
  Γ F i.1.type i.1.degree (IdleLaw.mass s m * IdleLaw.mass s i.2)

/-- The literal installed conditional word law in the dimensionless variable `β`. -/
def mainLikelihood (g : Gates F d) (m : ℕ) (α : IdleLaw.Word) (β : ℝ) : ℝ :=
  conditional g m (s.2.1 * β) α

/-- The first log derivative, summed over the fixed main-list bins. -/
def wordScore (d : Mesh s) (F : Barrier) (m : ℕ) (α : IdleLaw.Word) (β : ℝ) : ℝ :=
  ∑ i ∈ mainBins d, binScore (scaledFrequency s i.2) (binTransmission s F m i) (α i) β

/-- The second log derivative, summed over the same fixed bins. -/
def wordCurvature (d : Mesh s) (F : Barrier) (m : ℕ) (α : IdleLaw.Word) (β : ℝ) : ℝ :=
  ∑ i ∈ mainBins d, binCurvature (scaledFrequency s i.2) (binTransmission s F m i) (α i) β

private theorem main_index_pos (hM : 0 < s.2.1) {m : ℕ} (hm : main d m) : 0 < m := by
  by_contra! hn
  have hz := Nat.eq_zero_of_le_zero hn
  have h : d.x₀ * s.2.1 ≤ 0 := by simpa only [hz, IdleLaw.mass, Nat.cast_zero, zero_mul] using hm.1
  exact (mul_pos d.allowed.2.2.2.1.1 hM).not_ge h

private theorem spacing_pos (hM : 0 < s.2.1) (hL : 0 < length₂ s) : 0 < spacing s :=
  div_pos (by positivity) (mul_pos hM hL)

private theorem scaledFrequency_pos (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {i : Bin} (hi : i ∈ mainBins d) : 0 < scaledFrequency s i.2 :=
  d.allowed.2.1.trans_le (((mem_mainBins_iff d hM hL i).mp hi).2.1)

private theorem binTransmission_mem (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {i : Bin} (hi : i ∈ mainBins d) :
    binTransmission s F m i ∈ Icc (0 : ℝ) 1 := by
  have hI := mainBins_eq_allocated g.slots hM hL hm
  have hi' : i ∈ g.slots.I m := hI ▸ hi
  exact cavityTransmission_bounds g.slots F (spacing_pos hM hL) (main_index_pos hM hm) ⟨i, hi'⟩

/-- The original conditional law on a main-list word is exactly the thermal product
at the rescaled temperature, with the same physical transmission in every factor. -/
theorem mainLikelihood_eq_product (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} (hα : part α (mainBins d))
    {β : ℝ} (hβ : 0 < β) :
    mainLikelihood g m α β = ∏ i ∈ mainBins d,
      geometricOccupationWeight (thermalParameter (scaledFrequency s i.2) (binTransmission s F m i) β)
        (α i) := by
  have hI := mainBins_eq_allocated g.slots hM hL hm
  have hα' : part α (g.slots.I m) := hI ▸ hα
  rw [mainLikelihood, conditional_eq_geometric g (spacing_pos hM hL) (main_index_pos hM hm)
    (mul_pos hM hβ) hα']
  let f (i : Bin) := geometricOccupationWeight
    (thermalParameter (IdleLaw.mass s i.2) (binTransmission s F m i) (s.2.1 * β)) (α i)
  change (∏ i : g.slots.I m, f i.val) = _
  rw [Finset.prod_coe_sort (g.slots.I m) f, ← hI]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [f, thermalParameter, scaledFrequency]
  rw [show s.2.1 * β * IdleLaw.mass s i.2 = β * (s.2.1 * IdleLaw.mass s i.2) by ring]

/-- Positive-temperature support depends only on the fixed main bins and transmission. -/
theorem mainLikelihood_pos_iff (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {β : ℝ} (hβ : 0 < β) :
    0 < mainLikelihood g m α β ↔
      part α (mainBins d) ∧ ∀ i ∈ mainBins d, α i = 0 ∨ 0 < binTransmission s F m i := by
  by_cases hα : part α (mainBins d)
  · rw [mainLikelihood_eq_product g hM hL hm hα hβ]
    simp only [hα, true_and]
    constructor
    · intro hp i hi
      by_cases hc : α i = 0
      · exact Or.inl hc
      · by_cases hT : 0 < binTransmission s F m i
        · exact Or.inr hT
        · have hz := le_antisymm (le_of_not_gt hT) (binTransmission_mem g hM hL hm hi).1
          have hf : geometricOccupationWeight
              (thermalParameter (scaledFrequency s i.2) (binTransmission s F m i) β) (α i) = 0 := by
            rw [hz, binWeight_zero_transmission, ite_eq_right hc]
          exact False.elim (hp.ne' (Finset.prod_eq_zero hi hf))
    · intro hp
      exact Finset.prod_pos fun i hi => (binWeight_pos_iff (scaledFrequency_pos hM hL hi)
        (binTransmission_mem g hM hL hm hi).1 hβ _).mpr (hp i hi)
  · have hI := mainBins_eq_allocated g.slots hM hL hm
    rw [mainLikelihood, conditional, ← hI, ite_eq_right (mul_pos hM hβ).not_ge, ite_eq_right hα]
    simp [hα]

/-- First derivative of the log of a positive likelihood in the dimensionless temperature. -/
theorem hasDerivAt_logLikelihood (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {β : ℝ} (hβ : 0 < β)
    (hpositive : 0 < mainLikelihood g m α β) :
    HasDerivAt (fun v => Real.log (mainLikelihood g m α v)) (wordScore d F m α β) β := by
  have hw := (mainLikelihood_pos_iff g hM hL hm hβ).mp hpositive
  have hd := HasDerivAt.fun_sum (u := mainBins d) (fun i hi =>
    hasDerivAt_binLog (scaledFrequency_pos hM hL hi) (binTransmission_mem g hM hL hm hi).1
      hβ (hw.2 i hi))
  refine hd.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ v in 𝓝 β, 0 < v := Ioi_mem_nhds hβ
  filter_upwards [hnear] with v hv
  rw [mainLikelihood_eq_product g hM hL hm hw.1 hv]
  exact Real.log_prod (fun i hi => ((binWeight_pos_iff (scaledFrequency_pos hM hL hi)
    (binTransmission_mem g hM hL hm hi).1 hv _).mpr (hw.2 i hi)).ne')

/-- Second derivative of the same literal log likelihood on its positive-temperature support. -/
theorem hasDerivAt_deriv_logLikelihood (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {β : ℝ} (hβ : 0 < β)
    (hpositive : 0 < mainLikelihood g m α β) :
    HasDerivAt (deriv (fun v => Real.log (mainLikelihood g m α v))) (wordCurvature d F m α β) β := by
  have hw := (mainLikelihood_pos_iff g hM hL hm hβ).mp hpositive
  have hd := HasDerivAt.fun_sum (u := mainBins d) (fun i hi =>
    hasDerivAt_binScore (α i) (scaledFrequency_pos hM hL hi)
      (binTransmission_mem g hM hL hm hi).1 hβ)
  refine hd.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ v in 𝓝 β, 0 < v := Ioi_mem_nhds hβ
  filter_upwards [hnear] with v hv
  exact (hasDerivAt_logLikelihood g hM hL hm hv ((mainLikelihood_pos_iff g hM hL hm hv).mpr hw)).deriv


/-- Uniform lower bound for the thermal denominator in the selected band. -/
def denominatorFloor (βlo klo : ℝ) : ℝ := Real.exp (klo * βlo) - 1

/-- A uniform bound for one shifted-log first derivative. -/
def scoreCap (βlo klo khi : ℝ) : ℝ := khi * (1 + 1 / denominatorFloor βlo klo)

/-- A uniform bound for one shifted-log second derivative. -/
def curvatureCap (βlo klo khi : ℝ) : ℝ :=
  khi ^ 2 * (1 + 1 / denominatorFloor βlo klo) / denominatorFloor βlo klo

private theorem denominatorFloor_pos {βlo klo : ℝ} (hβlo : 0 < βlo) (hklo : 0 < klo) :
    0 < denominatorFloor βlo klo :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hklo hβlo))

private theorem shifted_caps {βlo klo khi β k r : ℝ} (hβlo : 0 < βlo) (hklo : 0 < klo)
    (hβ : βlo ≤ β) (hk : k ∈ Icc klo khi) (hr : r ∈ Icc (0 : ℝ) 1) :
    |shiftedScore k r β| ≤ scoreCap βlo klo khi ∧
      |shiftedCurvature k r β| ≤ curvatureCap βlo klo khi := by
  let D := denominatorFloor βlo klo
  let A := shiftedExp k r β
  let E := Real.exp (k * β)
  have hk₀ := hklo.le.trans hk.1
  have hhi := hk₀.trans hk.2
  have hD : 0 < D := denominatorFloor_pos hβlo hklo
  have hDA : D ≤ A := sub_le_sub
    (Real.exp_le_exp.mpr (mul_le_mul hk.1 hβ hβlo.le hk₀)) hr.2
  have hA := hD.trans_le hDA
  have hratio₀ : 0 ≤ E / A := div_nonneg (Real.exp_nonneg _) hA.le
  have hratio : E / A ≤ 1 + 1 / D := by
    calc
      _ = 1 + r / A := by
        dsimp only [E, A, shiftedExp] at hA ⊢
        field_simp [hA.ne']
        ring
      _ ≤ _ := add_le_add le_rfl (div_le_div₀ zero_le_one hr.2 hD hDA)
  constructor
  · change |k * E / A| ≤ _
    rw [mul_div_assoc, abs_of_nonneg (mul_nonneg hk₀ hratio₀)]
    exact mul_le_mul hk.2 hratio hratio₀ hhi
  · change |-(r * k ^ 2 * E) / A ^ 2| ≤ _
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg hr.1 (sq_nonneg _)) (Real.exp_nonneg _)) (sq_nonneg _))]
    have hrpow : r * k ^ 2 ≤ khi ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg _) hr.2).trans (pow_le_pow_left₀ hk₀ hk.2 2)
    calc
      _ = (r * k ^ 2 * (E / A)) / A := by rw [pow_two A, ← div_div, mul_div_assoc]
      _ ≤ _ := div_le_div₀ (mul_nonneg (sq_nonneg _)
        (add_nonneg zero_le_one (div_nonneg zero_le_one hD.le)))
        (mul_le_mul hrpow hratio hratio₀ (sq_nonneg _)) hD hDA

private theorem abs_sub_countMul_le {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) (count : ℕ) :
    |x - ((count : ℝ) + 1) * y| ≤ C * ((count : ℝ) + 2) := by
  calc
    _ ≤ |x| + ((count : ℝ) + 1) * |y| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (count : ℝ) + 1)] using
        abs_add_le x (-(((count : ℝ) + 1) * y))
    _ ≤ C + ((count : ℝ) + 1) * C := add_le_add hx (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = _ := by ring

/-- The total count on the fixed main-list word. -/
def wordCount (d : Mesh s) (α : IdleLaw.Word) : ℕ := ∑ i ∈ mainBins d, α i

private theorem abs_wordSum_le {α : IdleLaw.Word} {C : ℝ} {f : Bin → ℝ}
    (hf : ∀ i ∈ mainBins d, |f i| ≤ C * ((α i : ℝ) + 2)) :
    |∑ i ∈ mainBins d, f i| ≤ C * (2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ)) := by
  calc
    _ ≤ ∑ i ∈ mainBins d, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ mainBins d, C * ((α i : ℝ) + 2) := Finset.sum_le_sum hf
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        wordCount, Nat.cast_sum]
      ring

/-- The log derivative magnitudes are linear in the bin count and the total occupation.
Only the lower endpoint of a positive compact temperature band enters the constants. -/
theorem log_derivative_bounds (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {βlo klo khi β : ℝ}
    (hβlo : 0 < βlo) (hklo : 0 < klo) (hβ : βlo ≤ β) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi)
    (hpositive : 0 < mainLikelihood g m α β) :
    let logWord := fun v => Real.log (mainLikelihood g m α v)
    let size := 2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ)
    |deriv logWord β| ≤ scoreCap βlo klo khi * size ∧
      |deriv (deriv logWord) β| ≤ curvatureCap βlo klo khi * size := by
  dsimp only
  have hβ₀ := hβlo.trans_le hβ
  rw [(hasDerivAt_logLikelihood g hM hL hm hβ₀ hpositive).deriv,
    (hasDerivAt_deriv_logLikelihood g hM hL hm hβ₀ hpositive).deriv]
  have hfreq (i : Bin) (hi : i ∈ mainBins d) : scaledFrequency s i.2 ∈ Icc klo khi := by
    have h := ((mem_mainBins_iff d hM hL i).mp hi).2
    exact ⟨hlow.trans h.1, h.2.trans hhigh⟩
  have hcap (i : Bin) (hi : i ∈ mainBins d) :=
    shifted_caps hβlo hklo hβ (hfreq i hi) (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hcapT (i : Bin) (hi : i ∈ mainBins d) :=
    shifted_caps hβlo hklo hβ (hfreq i hi)
      (show 1 - binTransmission s F m i ∈ Icc (0 : ℝ) 1 from
        ⟨sub_nonneg.mpr (binTransmission_mem g hM hL hm hi).2,
          sub_le_self _ (binTransmission_mem g hM hL hm hi).1⟩)
  exact ⟨abs_wordSum_le (fun i hi => abs_sub_countMul_le (hcap i hi).1 (hcapT i hi).1 (α i)),
    abs_wordSum_le (fun i hi => abs_sub_countMul_le (hcap i hi).2 (hcapT i hi).2 (α i))⟩

/-- On the clipped word class, the derivative bounds are uniform multiples of the contact length. -/
theorem log_derivative_bounds_length₂ (g : Gates F d) (hM : 0 < s.2.1) (hL : 1 ≤ length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {βlo klo khi β K C : ℝ}
    (hβlo : 0 < βlo) (hklo : 0 < klo) (hβ : βlo ≤ β) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi)
    (hK : (d.list.card : ℝ) ≤ K) (hC : (wordCount d α : ℝ) ≤ C * length₂ s)
    (hpositive : 0 < mainLikelihood g m α β) :
    let logWord := fun v => Real.log (mainLikelihood g m α v)
    let budget := (2 * (K * (khi / (2 * Real.pi) + 1)) + C) * length₂ s
    |deriv logWord β| ≤ scoreCap βlo klo khi * budget ∧
      |deriv (deriv logWord) β| ≤ curvatureCap βlo klo khi * budget := by
  have hsize : 2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ) ≤
      (2 * (K * (khi / (2 * Real.pi) + 1)) + C) * length₂ s := by
    have hcard := mainBins_card_le d hM hL hhigh hK
    nlinarith only [hcard, hC]
  have hhi : 0 ≤ khi := ((hklo.le.trans hlow).trans d.allowed.2.2.1.le).trans hhigh
  have hD := denominatorFloor_pos hβlo hklo
  have h := log_derivative_bounds g hM (zero_lt_one.trans_le hL) hm hβlo hklo hβ hlow hhigh hpositive
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hsize (by unfold scoreCap; positivity)),
    h.2.trans (mul_le_mul_of_nonneg_left hsize (by unfold curvatureCap; positivity))⟩

end QG.Scalar.Microscopic.MainWordTemperature
