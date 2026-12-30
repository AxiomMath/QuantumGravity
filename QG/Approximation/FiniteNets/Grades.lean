import QG.Approximation.FiniteNets.GridError

/-! Graph seminorms on the entire common smooth domain. The order and all constants are set before choosing the finite spectral lines. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {x y : H.E} {p q : ℕ} {r : ℝ}

def grade (E : Spectrum H) (p : ℕ) (x : H.E) := ‖applied (E.power p) x‖

theorem grade_nonneg (E : Spectrum H) (p : ℕ) (x : H.E) : 0 ≤ grade E p x := norm_nonneg _

@[simp] theorem grade_zero (E : Spectrum H) (x : H.E) : grade E 0 x = ‖x‖ :=
  congrArg norm (applied_eq ((energy_zero E x x).mpr rfl))

theorem grade_le (h : E.graphBound p x r) : grade E p x ≤ r := by
  obtain ⟨y,hy,he⟩ := h
  rwa [grade,applied_eq hy]

theorem reg_graph (h : x ∈ regularSet E) (p : ℕ) :
    Graph (E.power p) x (applied (E.power p) x) := by
  obtain ⟨y,hy⟩ := h p
  rwa [applied_eq hy]

theorem grade_mono (hp : E.nonnegative) (hx : x ∈ regularSet E) (hle : p ≤ q) :
    grade E p x ≤ grade E q x :=
  grade_le (energy_mono hp hle (reg_graph hx _))

theorem le_grade (hp : E.nonnegative) (hx : x ∈ regularSet E) (p : ℕ) :
    ‖x‖ ≤ grade E p x :=
  energy_norm_le hp p (reg_graph hx _)

theorem reg_sub (hx : x ∈ regularSet E) (hy : y ∈ regularSet E) : x-y ∈ regularSet E :=
  fun p => ⟨_, graphSub (reg_graph hx p) (reg_graph hy p)⟩

theorem grade_sub (hx : x ∈ regularSet E) (hy : y ∈ regularSet E) (p : ℕ) :
    grade E p (x-y) ≤ grade E p x + grade E p y := by
  rw [grade,applied_eq (graphSub (reg_graph hx p) (reg_graph hy p))]
  exact norm_sub_le ..

theorem grade_middle (hp : E.nonnegative) (hx : x ∈ regularSet E) (p : ℕ) :
    grade E p x ^ 2 ≤ ‖x‖ * grade E (2*p) x := by
  obtain ⟨z,hz,hn⟩ := powerMidpoint hp (Nat.cast_nonneg (α := ℝ) (2*p))
    ((powerZero E x x).mpr rfl) (reg_graph hx (2*p))
  rw [show (0+(↑(2*p : ℕ) : ℝ))/2 = p by push_cast; ring] at hz
  rw [grade,applied_eq hz]
  exact hn

theorem grade_accuracy (hp : E.nonnegative) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (p : ℕ) :
    ∃ δ > 0, ∀ x y, x ∈ regularSet E → y ∈ regularSet E →
      grade E (2*p) x ≤ R → grade E (2*p) y ≤ R →
        dist x y ≤ δ → grade E p (x-y) ≤ ε := by
  refine ⟨ε^2 / (R+R+1), by positivity, fun x y hx hy ha hb hd => le_of_sq_le_sq ?_ hε.le⟩
  rw [dist_eq_norm_sub] at hd
  apply (grade_middle hp (reg_sub hx hy) p).trans
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((le_div_iff₀ (by positivity : 0 < R+R+1)).mp hd)
  exact ((grade_sub hx hy _).trans (add_le_add ha hb)).trans (le_add_of_nonneg_right zero_le_one)

theorem reg_energy (hp : E.nonnegative) (hx : x ∈ regularSet E) :
    Graph E.operator x (applied E.operator x) ∧ applied E.operator x ∈ regularSet E ∧
    ∀ p, grade E p (applied E.operator x) ≤ 2 * grade E (p+1) x := by
  have he (p : ℕ) : Graph E.operator x (applied E.operator x) ∧
      E.graphBound p (applied E.operator x) (2 * grade E (p+1) x) := by
    obtain ⟨y,hy,hz⟩ := (energy_succ hp p x _).mp (reg_graph hx _)
    have h := graphSub hz (reg_graph hx p)
    rw [add_sub_cancel_left] at h
    rw [applied_eq hy]
    exact ⟨hy,_,h,(norm_sub_le ..).trans ((add_le_add le_rfl
      (grade_mono hp hx (Nat.le_succ p))).trans_eq (two_mul _).symm)⟩
  exact ⟨(he 0).1,fun p => by obtain ⟨_,h,_⟩ := (he p).2; exact ⟨_,h⟩,
    fun p => grade_le (he p).2⟩

theorem reg_flight (hx : x ∈ regularSet E) (ζ : Cutoffs.Date) :
    flight E ζ x ∈ regularSet E ∧ ∀ p, grade E p (flight E ζ x) ≤ grade E p x :=
  ⟨fun p => ⟨_,flight_power E ζ p (reg_graph hx p)⟩, fun p =>
    grade_le ⟨_,flight_power E ζ p (reg_graph hx p),flight_norm_le ..⟩⟩

end QG.Approximation
