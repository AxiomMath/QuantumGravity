import QG.Geometry.Hamiltonian.BulkEnergy

/-! Pointwise bounds uniform in the entire spatial variable. The
comparison of f with g gains a factor ‖Z‖ after d powers of the
square root of the energy density have been removed. This estimate
allows weak-energy comparison even for high-frequency free data. -/

noncomputable section
open Filter Asymptotics
open scoped Topology
namespace QG.Geometry
open ScalarModel

def strength (c : Constants) (z : Label) (x : Space3) :=
  Real.sqrt (totalSquare z (einsteinSolve c z) x)

def Weak (c : Constants) (d : ℕ) (f g : Label → Function3) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0, ∀ z : Label, includeLabel 5 z = Z → ∀ x,
    ‖f z x‖ ≤ K * strength c z x ^ d ∧ ‖g z x‖ ≤ K * strength c z x ^ d ∧
    ‖f z x - g z x‖ ≤ K * ‖Z‖ * strength c z x ^ d

theorem strength_nonneg (c : Constants) (z : Label) (x : Space3) :
    0 ≤ strength c z x := Real.sqrt_nonneg _

namespace Weak

variable {c : Constants} {d k : ℕ} {f g u v : Label → Function3}

theorem congr (h : Weak c d f g) (hf : ∀ z x, f z x = u z x) (hg : ∀ z x, g z x = v z x) :
    Weak c d u v := by
  rwa [← funext (fun z => funext (hf z)), ← funext (fun z => funext (hg z))]

theorem refl (h : Weak c d f g) : Weak c d f f := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with Z hZ z hz x
  have := strength_nonneg c z x
  exact ⟨(hZ z hz x).1, (hZ z hz x).1, by rw [sub_self, norm_zero]; positivity⟩

theorem bound {K : ℝ} (hK : 0 < K) (hb : ∀ z x, ‖f z x‖ ≤ K * strength c z x ^ d) :
    Weak c d f f := by
  refine ⟨K, hK, .of_forall fun Z z _ x => ⟨hb z x, hb z x, ?_⟩⟩
  have := strength_nonneg c z x
  rw [sub_self, norm_zero]
  positivity

theorem const (c : Constants) (r : ℝ) : Weak c 0 (fun _ _ => r) (fun _ _ => r) :=
  bound (K := ‖r‖ + 1) (by positivity) fun _ _ => by simp

theorem zero (c : Constants) (d : ℕ) : Weak c d (fun _ _ => 0) (fun _ _ => 0) :=
  bound (K := 1) one_pos fun z x => by
    have := strength_nonneg c z x
    rw [norm_zero]
    positivity

theorem add (h : Weak c d f g) (h' : Weak c d u v) :
    Weak c d (fun z x => f z x + u z x) (fun z x => g z x + v z x) := by
  obtain ⟨A, ha, h⟩ := h
  obtain ⟨B, hb, h'⟩ := h'
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [h, h'] with Z hf hu z hz x
  obtain ⟨h₁, h₂, h₃⟩ := hf z hz x
  obtain ⟨h₄, h₅, h₆⟩ := hu z hz x
  simp only [add_mul, add_sub_add_comm (f z x) (u z x)]
  exact ⟨(norm_add_le ..).trans (add_le_add h₁ h₄), (norm_add_le ..).trans (add_le_add h₂ h₅),
    (norm_add_le ..).trans (add_le_add h₃ h₆)⟩

theorem mul (h : Weak c d f g) (h' : Weak c k u v) :
    Weak c (d+k) (fun z x => f z x * u z x) (fun z x => g z x * v z x) := by
  obtain ⟨A, ha, h⟩ := h
  obtain ⟨B, hb, h'⟩ := h'
  refine ⟨2*A*B, by positivity, ?_⟩
  filter_upwards [h, h'] with Z hf hu z hz x
  obtain ⟨h₁, h₂, h₃⟩ := hf z hz x
  obtain ⟨h₄, h₅, h₆⟩ := hu z hz x
  have := strength_nonneg c z x
  have hle : A * strength c z x ^ d * (B * strength c z x ^ k) ≤
      2*A*B * strength c z x ^ (d+k) := by
    rw [pow_add]
    nlinarith [show 0 ≤ A * strength c z x ^ d * (B * strength c z x ^ k) by positivity]
  rw [norm_mul, norm_mul]
  refine ⟨(mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity)).trans hle,
    (mul_le_mul h₂ h₅ (norm_nonneg _) (by positivity)).trans hle, ?_⟩
  rw [show f z x * u z x - g z x * v z x =
    (f z x - g z x) * u z x + g z x * (u z x - v z x) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity))
    (mul_le_mul h₂ h₆ (norm_nonneg _) (by positivity))).trans (by rw [pow_add]; exact le_of_eq (by ring))

theorem scale (h : Weak c d f g) (r : ℝ) :
    Weak c d (fun z x => r * f z x) (fun z x => r * g z x) := by
  simpa only [Nat.zero_add] using (const c r).mul h

theorem mul_const (h : Weak c d f g) (r : ℝ) :
    Weak c d (fun z x => f z x * r) (fun z x => g z x * r) := h.mul (const c r)

theorem div_const (h : Weak c d f g) (r : ℝ) :
    Weak c d (fun z x => f z x / r) (fun z x => g z x / r) := by
  simp only [div_eq_mul_inv]
  exact h.mul_const r⁻¹

theorem sub (h : Weak c d f g) (h' : Weak c d u v) :
    Weak c d (fun z x => f z x - u z x) (fun z x => g z x - v z x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.scale (-1))

theorem sq (h : Weak c d f g) :
    Weak c (d+d) (fun z x => f z x ^ 2) (fun z x => g z x ^ 2) := by
  simp only [pow_two]
  exact h.mul h

theorem sum {ι : Type*} {F G : ι → Label → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Weak c d (F i) (G i)) :
    Weak c d (fun z x => ∑ i ∈ s, F i z x) (fun z x => ∑ i ∈ s, G i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

set_option synthInstance.maxSize 1024 in
theorem coefficient {s : ℕ} {a : FreeData 5 → Function3} (r : ℝ)
    (ha : WithConstant s a) (h0 : ∀ x, a 0 x = r) (c : Constants) :
    Weak c 0 (fun z => a (includeLabel 5 z)) (fun _ _ => r) := by
  obtain ⟨A, hz, han, he, _⟩ := ha.subtract h0
  let G := sobValue s 0 ∘ A
  have hG : AnalyticAt ℝ G 0 := ((sobValue s 0).analyticAt _).comp han
  obtain ⟨C, hC, h⟩ := hG.differentiableAt.isBigO_sub.exists_pos
  have hG0 : G 0 = 0 := by simp [G, hz]
  simp only [hG0, sub_zero] at h
  refine ⟨C + ‖r‖, by positivity, ?_⟩
  filter_upwards [he, h.bound, Metric.ball_mem_nhds (0 : FreeData 5) one_pos] with Z hZ hb hn z hz' x
  rw [hz', pow_zero, mul_one, mul_one]
  have hd : ‖a Z x - r‖ ≤ C * ‖Z‖ := by
    rw [congrFun hZ x]
    exact ((G Z).norm_coe_le_norm _).trans hb
  rw [Metric.mem_ball, dist_zero_right] at hn
  refine ⟨?_, by linarith, hd.trans (by gcongr; simp)⟩
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hd.trans
    (mul_le_of_le_one_right hC.le hn.le)) le_rfl)

end Weak
end QG.Geometry
