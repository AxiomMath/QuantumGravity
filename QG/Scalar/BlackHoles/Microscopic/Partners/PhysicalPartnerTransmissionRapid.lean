import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! Rapid approach of the attained physical partner transmission to one,
conditional on the uniform estimate for the original scalar barrier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical

namespace QG.Scalar.Microscopic

open private center_mem_partnerPort from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend

/-- The original scalar-barrier estimate needed on the partner crossing window. The degrees
include the growing angular sector as well as degrees zero and one. See the WKB argument in
Volume V, `sp:V:wkb`. -/
def OriginalPartnerScalarTransmissionRapid (F : Barrier) : Prop :=
  ∀ C > (1 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ l : ℕ, (l ≤ 1 ∨ l ∈ Finset.Icc (2 * ⌈r j ^ (9/8 : ℝ)⌉₊)
      (4 * ⌈r j ^ (9/8 : ℝ)⌉₊)) →
    ∀ z ∈ Set.Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
      1 - Γ F .scalar l z ≤ r j ^ (-a)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  (P : PartnerPorts.Data x H F d D)

private theorem usedWord_encode {ν : IdleLaw.Word} (hν : ν ∈ P.usedWords) :
    ∃ a : D.Index, ∃ τ ∈ (P.angle a.1).support, ∃ σ : Equiv.Perm (Fin 3),
      P.layout.encode a.2 τ σ = ν := by
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨τ, hτ, henc⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp henc
  exact ⟨a, τ, hτ, σ, hσ⟩

private def scalarDegree (s : IdleLaw.Setting) (i : Bin) : Prop :=
  i.1.type = .scalar ∧
    (i.1.degree ≤ 1 ∨ i.1.degree ∈ Finset.Icc (2 * Jp s) (4 * Jp s))

private theorem support_add_closed {p : Bin → Prop} {v w : IdleLaw.Word}
    (hv : ∀ i ∈ v.support, p i) (hw : ∀ i ∈ w.support, p i) :
    ∀ i ∈ (v + w).support, p i := by
  intro i hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi' | hi'
  · exact hv i hi'
  · exact hw i hi'

private theorem support_sum_closed {ι : Type*} {p : Bin → Prop} {S : Finset ι} {v : ι → IdleLaw.Word}
    (hv : ∀ j ∈ S, ∀ i ∈ (v j).support, p i) :
    ∀ i ∈ (∑ j ∈ S, v j).support, p i := by
  intro i hi
  obtain ⟨j, hj, hi'⟩ := Finsupp.mem_support_finsetSum i hi
  exact hv j hj i hi'

private theorem support_single_closed {p : Bin → Prop} {b : Bin}
    (hb : p b) : ∀ i ∈ (Finsupp.single b (1 : ℕ)).support, p i := by
  simpa using hb

private theorem scalarDegree_mono (s : IdleLaw.Setting) (n : ℕ) :
    ∀ i ∈ (mono n).support, scalarDegree s i :=
  support_single_closed ⟨rfl, Or.inl (Nat.zero_le 1)⟩

private theorem usedWord_scalarDegree {ν : IdleLaw.Word} (hν : ν ∈ P.usedWords) :
    ∀ i ∈ ν.support, scalarDegree s i := by
  obtain ⟨a, τ, hτ, σ, rfl⟩ := usedWord_encode P hν
  obtain ⟨l, hl, b₀, b₁, rfl⟩ := P.angleSupport a.1 τ hτ
  unfold Layout.encode
  refine support_add_closed (support_add_closed (support_add_closed ?_ ?_) ?_) ?_
  · exact support_add_closed (support_single_closed ⟨rfl, Or.inr hl⟩)
      (support_single_closed ⟨rfl, Or.inr hl⟩)
  · unfold Layout.singletWord
    cases h : a.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact support_sum_closed fun j _ => scalarDegree_mono s _
    · simp only [↓reduceIte]
      exact support_sum_closed fun j _ => support_single_closed ⟨rfl, Or.inl le_rfl⟩
  · unfold Layout.signWord
    cases h : a.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact scalarDegree_mono s _
    · simp only [↓reduceIte]
      exact support_add_closed (scalarDegree_mono s _) (scalarDegree_mono s _)
  · exact support_sum_closed fun j _ =>
      support_add_closed (scalarDegree_mono s _) (scalarDegree_mono s _)

private def particleCount (ν : IdleLaw.Word) : ℕ := ν.sum (fun _ n => n)

@[simp] private theorem particleCount_add (v w : IdleLaw.Word) :
    particleCount (v + w) = particleCount v + particleCount w :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] private theorem particleCount_single (i : Bin) :
    particleCount (Finsupp.single i 1) = 1 :=
  Finsupp.sum_single_index (h := fun _ n => n) rfl

@[simp] private theorem particleCount_mono (n : ℕ) : particleCount (mono n) = 1 :=
  particleCount_single _

@[simp] private theorem particleCount_sum {ι : Type*} (S : Finset ι) (f : ι → IdleLaw.Word) :
    particleCount (∑ j ∈ S, f j) = ∑ j ∈ S, particleCount (f j) :=
  (Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)).symm

private theorem usedWord_particleCount {ν : IdleLaw.Word} (hν : ν ∈ P.usedWords) :
    particleCount ν ≤ 7 + 2 * P.pairs := by
  obtain ⟨a, τ, hτ, σ, rfl⟩ := usedWord_encode P hν
  obtain ⟨l, _, b₀, b₁, rfl⟩ := P.angleSupport a.1 τ hτ
  have hs : particleCount (P.layout.singletWord a.2.1 σ) = 3 := by
    cases a.2.1 <;> simp [Layout.singletWord]
  have ht : particleCount (P.layout.signWord a.2.2) = if a.2.2 then 2 else 1 := by
    cases a.2.2 <;> simp [Layout.signWord]
  have hc : particleCount P.layout.codeWord = 2 * P.pairs := by
    simp [Layout.codeWord, Nat.mul_comm]
  have ht' : (if a.2.2 then 2 else 1 : ℕ) ≤ 2 := by split <;> decide
  simp only [Layout.encode, particleCount_add, particleCount_single, hs, ht, hc]
  omega

private theorem usedWord_argument_window {C : ℝ} (hC : P.C ≤ C)
    {m : ℕ} (hm : crosses s m) {ν : IdleLaw.Word} (hν : ν ∈ P.usedWords) {i : Bin}
    (hi : i ∈ ν.support) :
    mass s m * mass s i.2 ∈
      Set.Ioc (r s.1 ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r s.1 ^ (13/10 : ℝ)) := by
  have hr : 0 < r s.1 := by unfold r; positivity
  have hCp : 0 < P.C := zero_lt_one.trans P.large
  have hC' : 0 < C := hCp.trans_le hC
  have hb := P.bands i.2 (P.usedLines ν hν i hi) (center_mem_partnerPort (d := d) i.2)
  have hband : 0 < bandScale s := Real.rpow_pos_of_pos hr _
  have hlow : bandScale s / C ≤ mass s i.2 :=
    (div_le_div_of_nonneg_left hband.le hCp hC).trans hb.1
  have hhigh : mass s i.2 ≤ C * bandScale s :=
    hb.2.trans (mul_le_mul_of_nonneg_right hC hband.le)
  have hpow : threshold s * bandScale s = r s.1 ^ (13/10 : ℝ) := by
    unfold threshold bandScale
    rw [← Real.rpow_add hr]
    norm_num
  have hsource : 0 < threshold s := Real.rpow_pos_of_pos hr _
  constructor
  · calc
      r s.1 ^ (13/10 : ℝ) / C = threshold s * (bandScale s / C) := by rw [← hpow, mul_div_assoc]
      _ ≤ threshold s * mass s i.2 := mul_le_mul_of_nonneg_left hlow hsource.le
      _ < mass s m * mass s i.2 :=
        mul_lt_mul_of_pos_right hm.1 ((div_pos hband hC').trans_le hlow)
  · calc
      mass s m * mass s i.2 ≤ ((10/9 : ℝ) * threshold s) * (C * bandScale s) :=
        mul_le_mul hm.2 hhigh ((div_pos hband hC').trans_le hlow).le (by positivity)
      _ = (10/9 : ℝ) * C * r s.1 ^ (13/10 : ℝ) := by rw [← hpow]; ring

private theorem one_sub_mul_le {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    1 - u * v ≤ (1 - u) + (1 - v) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

private theorem one_sub_pow_le {u : ℝ} (hu : u ∈ Set.Icc 0 1) (n : ℕ) :
    1 - u ^ n ≤ (n : ℝ) * (1 - u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (one_sub_mul_le (pow_le_one₀ hu.1 hu.2) hu.2).trans
      (add_le_add_left ih _)

private theorem one_sub_product_le {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ S, u i ∈ Set.Icc 0 1) :
    1 - ∏ i ∈ S, u i ≤ ∑ i ∈ S, (1 - u i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, u j ∈ Set.Icc 0 1 :=
      fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (one_sub_mul_le (hu i (Finset.mem_insert_self i S)).2
      (Finset.prod_le_one₀ (fun j hj => (hS j hj).1) (fun j hj => (hS j hj).2))).trans
      (add_le_add_right (ih hS) _)

private theorem usedWord_transmission_deficit {m : ℕ} {ν : IdleLaw.Word} (hν : ν ∈ P.usedWords)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hΓ : ∀ i ∈ ν.support,
      Γ F i.1.type i.1.degree (mass s m * mass s i.2) ∈ Set.Icc 0 1 ∧
      1 - Γ F i.1.type i.1.degree (mass s m * mass s i.2) ≤ ε) :
    1 - allTrigger F m ν s ≤ (7 + 2 * (P.pairs : ℝ)) * ε := by
  let u (i : Bin) := Γ F i.1.type i.1.degree (mass s m * mass s i.2)
  have hpow (i : Bin) (hi : i ∈ ν.support) : u i ^ ν i ∈ Set.Icc 0 1 :=
    ⟨pow_nonneg (hΓ i hi).1.1 _, pow_le_one₀ (hΓ i hi).1.1 (hΓ i hi).1.2⟩
  have hcount : (particleCount ν : ℝ) ≤ 7 + 2 * (P.pairs : ℝ) := by
    exact_mod_cast usedWord_particleCount P hν
  calc
    1 - allTrigger F m ν s ≤ ∑ i ∈ ν.support, (1 - u i ^ ν i) :=
      one_sub_product_le ν.support (fun i => u i ^ ν i) hpow
    _ ≤ ∑ i ∈ ν.support, (ν i : ℝ) * ε := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact (one_sub_pow_le (hΓ i hi).1 _).trans
        (mul_le_mul_of_nonneg_left (hΓ i hi).2 (Nat.cast_nonneg _))
    _ = (particleCount ν : ℝ) * ε := by rw [← Finset.sum_mul]; simp [particleCount, Finsupp.sum]
    _ ≤ (7 + 2 * (P.pairs : ℝ)) * ε := mul_le_mul_of_nonneg_right hcount hε

/-- The attained minimum of the actual occupied whole-word transmissions
has rapid deficit, uniformly in the setting and crossing level at a dyad
and over ports with bounded window constant and code-pair count. -/
theorem physicalPartnerTransmission_rapid (hΓ : OriginalPartnerScalarTransmissionRapid F)
    {C : ℝ} (hC : 1 < C) (B : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
      ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
        (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
          ∀ m, crosses s m → 1 - P.transmission m ≤ r j ^ (-a) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hΓ C hC (a + 1) (by linarith),
    hr.eventually_ge_atTop (7 + 2 * (B : ℝ))] with j hj hsize
  intro s hsj d μ D P hPC hPB m hm
  have hrj : 0 < r j := by unfold r; positivity
  have hε : 0 ≤ r j ^ (-(a + 1)) := Real.rpow_nonneg hrj.le _
  have hcount : 7 + 2 * (P.pairs : ℝ) ≤ r j := by
    have hb : (P.pairs : ℝ) ≤ (B : ℝ) := by exact_mod_cast hPB
    linarith
  obtain ⟨ν, hν, hmin⟩ := (P.minimum m).1
  have hword := usedWord_transmission_deficit P hν hε (m := m) (fun i hi => by
    obtain ⟨ht, hl⟩ := usedWord_scalarDegree P hν i hi
    have hz := usedWord_argument_window P hPC hm hν hi
    rw [hsj] at hz
    have hzpos := (div_pos (Real.rpow_pos_of_pos hrj _) (zero_lt_one.trans hC)).trans hz.1
    have hbounds := QG.Scalar.Barriers.transmission_bounds F i.1.high hzpos
    rw [ht] at hbounds ⊢
    unfold Jp at hl
    rw [hsj] at hl
    exact ⟨⟨hbounds.1.le, hbounds.2⟩, hj i.1.degree hl _ hz⟩)
  rw [← hmin]
  calc
    1 - allTrigger F m ν s ≤ (7 + 2 * (P.pairs : ℝ)) * r j ^ (-(a + 1)) := hword
    _ ≤ r j * r j ^ (-(a + 1)) := mul_le_mul_of_nonneg_right hcount hε
    _ = r j ^ (1 : ℝ) * r j ^ (-(a + 1)) := by rw [Real.rpow_one]
    _ = r j ^ (-a) := by
      rw [← Real.rpow_add hrj]
      congr 1
      ring

end QG.Scalar.Microscopic
