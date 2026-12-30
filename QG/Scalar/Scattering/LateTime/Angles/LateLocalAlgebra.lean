import QG.Scalar.Scattering.LateTime.Angles.LateLocal

/-! Operations on the two-point bounds used in the physical charts. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.LateLocal

variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z] [NormedAddCommGroup V] {S : ℝ → Set X}
  {f g : ℝ → X → Y} {v : ℝ → X → Z}

private theorem price (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc (0 : ℝ) 1 ∧ 2 ≤ η⁻¹ ∧ C ≤ η⁻¹ := by
  filter_upwards [Ioc_mem_nhdsGT one_pos,
    Ioc_mem_nhdsGT (inv_pos.mpr (show 0 < |C| + 2 by positivity))] with η he hc
  have h : |C| + 2 ≤ η⁻¹ := by simpa only [inv_inv] using inv_anti₀ he.1 hc.2
  exact ⟨he,by linarith only [h,abs_nonneg C],by linarith only [h,le_abs_self C]⟩

theorem const (c : Y) : LateLocal S (fun _ _ => c) := by
  refine ⟨1,?_⟩
  filter_upwards [price ‖c‖] with η he x _ y _
  rw [pow_one]
  exact ⟨he.2.2,he.2.2,by rw [sub_self,norm_zero]; positivity [he.1.1]⟩

theorem parameter : LateLocal S (fun η _ => η) := by
  refine ⟨0,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with η he x _ y _
  rw [pow_zero,inv_one]
  have h : ‖η‖ ≤ 1 := (Real.norm_of_nonneg he.1.le).trans_le he.2
  exact ⟨h,h,by rw [sub_self,norm_zero]; positivity⟩

theorem input {M : ℝ} (h : ∀ η, ∀ x ∈ S η, ‖x‖ ≤ M) :
    LateLocal S (fun _ x => x) := by
  refine ⟨1,?_⟩
  filter_upwards [price (M+1)] with η he x hx y hy
  rw [pow_one] at hy ⊢
  have hx' := h η x hx
  refine ⟨hx'.trans ((le_add_of_nonneg_right zero_le_one).trans he.2.2),?_,
    le_mul_of_one_le_left (norm_nonneg _) (by linarith only [he.2.1])⟩
  have hnorm := norm_sub_norm_le y x
  rw [norm_sub_rev] at hnorm
  linarith only [hnorm,hx',hy,he.1.2,he.2.2]

private theorem combine (hf : LateLocal S f) (hv : LateLocal S v)
    (op : Y → Z → V) (M : ℝ)
    (hop : ∀ {T r : ℝ}, 1 ≤ T → M ≤ T → 0 ≤ r → ∀ {a b : Y} {u w : Z},
      LateSecant T r a b → LateSecant T r u w →
      LateSecant (2*T*T) r (op a u) (op b w)) :
    LateLocal S (fun η x => op (f η x) (v η x)) := by
  obtain ⟨p,hp⟩ := hf.grow
  obtain ⟨q,hq⟩ := hv.grow
  let n := max p q + 1
  refine ⟨n+n+1,?_⟩
  filter_upwards [hp n (by unfold n; omega),hq n (by unfold n; omega),price M]
    with η h₁ h₂ he x hx y hy
  have hη : 0 < η := he.1.1
  have hy' := hy.trans (pow_le_pow_of_le_one hη.le he.1.2 (by omega : n ≤ n+n+1))
  have ht : η⁻¹ ≤ (η^n)⁻¹ :=
    inv_anti₀ (pow_pos hη _) (pow_le_of_le_one hη.le he.1.2 (by unfold n; omega))
  have ht' : 1 ≤ (η^n)⁻¹ := (by norm_num : (1:ℝ) ≤ 2).trans (he.2.1.trans ht)
  refine (hop ht' (he.2.2.trans ht) (norm_nonneg _) (h₁ x hx y hy') (h₂ x hx y hy')).mono
    (norm_nonneg _) ?_
  rw [pow_succ η (n+n),pow_add η n n,mul_inv_rev,mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_right he.2.1
    (mul_nonneg (zero_le_one.trans ht') (zero_le_one.trans ht'))

theorem comp (hf : LateLocal S f) (op : Y → Z)
    (h : ∃ C ≥ (0 : ℝ), ∀ a b, ‖op a - op b‖ ≤ C*‖a-b‖) :
    LateLocal S (fun η x => op (f η x)) := by
  obtain ⟨C,hC,hg⟩ := h
  refine hf.combine hf (fun a _ => op a) (max C ‖op 0‖) ?_
  intro T r hT hM hr a b _ _ hab _
  have ht := zero_le_one.trans hT
  have hCT := (le_max_left _ _).trans hM
  have hsize (u : Y) (hu : ‖u‖ ≤ T) : ‖op u‖ ≤ 2*T*T := by
    have h₁ := (norm_sub_norm_le (op u) (op 0)).trans (hg u 0)
    rw [sub_zero] at h₁
    linarith only [h₁,mul_le_mul hCT hu (norm_nonneg _) ht,
      (le_max_right _ _).trans hM,le_mul_of_one_le_left ht hT]
  refine ⟨hsize a hab.left,hsize b hab.right,(hg a b).trans ?_⟩
  calc
    C*‖a-b‖ ≤ T*(T*r) := mul_le_mul hCT hab.diff (norm_nonneg _) ht
    _ ≤ _ := by linarith only [mul_nonneg (mul_nonneg ht ht) hr]

theorem contraction (hf : LateLocal S f) (op : Y → Z)
    (h : ∀ a b, ‖op a - op b‖ ≤ ‖a-b‖) :
    LateLocal S (fun η x => op (f η x)) :=
  hf.comp op ⟨1,zero_le_one,fun a b => by rw [one_mul]; exact h a b⟩

theorem norm (hf : LateLocal S f) : LateLocal S (fun η x => ‖f η x‖) :=
  hf.contraction (‖·‖) fun a b => by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _

theorem neg (hf : LateLocal S f) : LateLocal S (fun η x => -f η x) :=
  hf.contraction (fun a => -a) fun a b => by rw [neg_sub_neg,norm_sub_rev]

theorem add (hf : LateLocal S f) (hg : LateLocal S g) :
    LateLocal S (fun η x => f η x + g η x) := by
  refine hf.combine hg (· + ·) 0 ?_
  intro T r hT ht hr a b u w h₁ h₂
  have hm : T+T ≤ 2*T*T := by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) hT
  refine LateSecant.mono (A := T+T) ⟨(norm_add_le _ _).trans (add_le_add h₁.left h₂.left),
    (norm_add_le _ _).trans (add_le_add h₁.right h₂.right),?_⟩ hr hm
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁.diff h₂.diff)

theorem sub (hf : LateLocal S f) (hg : LateLocal S g) :
    LateLocal S (fun η x => f η x - g η x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair (hf : LateLocal S f) (hv : LateLocal S v) :
    LateLocal S (fun η x => (f η x,v η x)) := by
  refine hf.combine hv Prod.mk 0 ?_
  intro T r hT ht hr a b u w h₁ h₂
  refine LateSecant.mono (A := T) ⟨max_le h₁.left h₂.left,max_le h₁.right h₂.right,
    max_le h₁.diff h₂.diff⟩ hr ?_
  exact le_mul_of_one_le_left ht (by linarith only [hT])

private theorem bilinear (hf : LateLocal S f) (hv : LateLocal S v) (op : Y → Z → V)
    (hb : ∀ a b u w, op a u - op b w = op (a-b) u + op b (u-w))
    (hn : ∀ a u, ‖op a u‖ ≤ ‖a‖*‖u‖) :
    LateLocal S (fun η x => op (f η x) (v η x)) := by
  refine hf.combine hv op 0 ?_
  intro T r _ ht hr a b u w h₁ h₂
  have hsize (c : Y) (z : Z) (hc : ‖c‖ ≤ T) (hz : ‖z‖ ≤ T) : ‖op c z‖ ≤ 2*T*T :=
    (hn _ _).trans (mul_le_mul (hc.trans (by linarith only [ht])) hz (norm_nonneg _) (by positivity))
  refine ⟨hsize a u h₁.left h₂.left,hsize b w h₁.right h₂.right,?_⟩
  rw [hb]
  calc
    _ ≤ ‖op (a-b) u‖ + ‖op b (u-w)‖ := norm_add_le _ _
    _ ≤ (T*r)*T + T*(T*r) :=
      add_le_add ((hn _ _).trans (mul_le_mul h₁.diff h₂.left (norm_nonneg _) (by positivity)))
        ((hn _ _).trans (mul_le_mul h₁.right h₂.diff (norm_nonneg _) ht))
    _ = _ := by ring

theorem smul [NormedSpace ℝ Y] {a : ℝ → X → ℝ} (ha : LateLocal S a) (hf : LateLocal S f) :
    LateLocal S (fun η x => a η x • f η x) :=
  ha.bilinear hf (· • ·) (by intros; rw [sub_smul,smul_sub,sub_add_sub_cancel])
    (fun _ _ => (norm_smul _ _).le)

theorem mul {a b : ℝ → X → ℝ} (ha : LateLocal S a) (hb : LateLocal S b) :
    LateLocal S (fun η x => a η x * b η x) :=
  ha.smul hb

theorem inner [InnerProductSpace ℝ Y] (hf : LateLocal S f) (hg : LateLocal S g) :
    LateLocal S (fun η x => ⟪f η x,g η x⟫_ℝ) :=
  hf.bilinear hg (fun a b => ⟪a,b⟫_ℝ)
    (by intros; rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel])
    (fun _ _ => norm_inner_le_norm _ _)

theorem pow {a : ℝ → X → ℝ} (ha : LateLocal S a) (n : ℕ) :
    LateLocal S (fun η x => (a η x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (S := S) (1 : ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul ha

end QG.Scalar.Scattering.LateLocal
