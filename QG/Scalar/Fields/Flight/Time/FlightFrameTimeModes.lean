import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier

/-! Finite polynomial Gaussian sums and uniform approximations to all
orders on the optical time strip. Separate smooth parameter dependence
from bounded coefficients that depend only on the fixed width. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local notation "Poly" => MvPolynomial Axis ℂ
local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

local notation "Mode" => E → ℝ → Space3 → Space3 → FourierLp
variable {X Y : E → ℝ → Space3 → Space3 → FourierLp}

inductive FlightFrameTimeModes (K : Set E) : (Mode) → Prop where
  | zero : FlightFrameTimeModes K 0
  | forward (P : Poly) :
      FlightFrameTimeModes K (fun _ l y p => flightFrameTimeCarrier l y p P)
  | backward (P : Poly) :
      FlightFrameTimeModes K (fun _ l y p => flightFrameTimeCarrier l y (-p) P)
  | add {X Y : Mode} (hX : FlightFrameTimeModes K X) (hY : FlightFrameTimeModes K Y) :
      FlightFrameTimeModes K (fun t l y p => X t l y p + Y t l y p)
  | width {X : Mode} (hX : FlightFrameTimeModes K X)
      (a : ℝ → ℂ) {D : ℝ} (ha : ∀ l, 2 ≤ l → ‖a l‖ ≤ D) :
      FlightFrameTimeModes K (fun t l y p => a l • X t l y p)
  | smooth {X : Mode} (hX : FlightFrameTimeModes K X)
      (a : E × Space3 × Space3 → ℂ) (ha : ∀ t ∈ K ×ˢ univ, ContDiffAt ℝ ∞ a t) :
      FlightFrameTimeModes K (fun t l y p => a (t,y,p) • X t l y p)

theorem FlightFrameTimeModes.sum {ι : Type*} (S : Finset ι) {f : ι → Mode}
    (hf : ∀ i ∈ S, FlightFrameTimeModes K (f i)) :
    FlightFrameTimeModes K (fun t l y p => ∑ i ∈ S, f i t l y p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hi₀ := hf i (Finset.mem_insert_self ..)
    have h₀ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd := hi₀.add h₀
    exact hadd

def FlightFrameTimeFit (K : Set E) (X : Mode) : Prop :=
  ∀ n : ℕ, ∃ Y : Mode, FlightFrameTimeModes K Y ∧
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ∀ y : Space3, ‖y‖ ≤ 1 →
      ∀ p : Space3, 3/4 ≤ ‖p‖ → ‖p‖ ≤ 1 →
      ‖X t l y p - Y t l y p‖ ≤ C*(l⁻¹)^n

theorem FlightFrameTimeModes.fit (h : FlightFrameTimeModes K X) : FlightFrameTimeFit K X :=
  fun _ => ⟨X,h,0,le_rfl,fun _ _ _ _ _ _ _ _ _ => by rw [sub_self,norm_zero,zero_mul]⟩

theorem FlightFrameTimeFit.of_estimate
    (h : ∀ n : ℕ, ∃ Y : Mode, FlightFrameTimeFit K Y ∧
      ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ∀ y : Space3, ‖y‖ ≤ 1 →
        ∀ p : Space3, 3/4 ≤ ‖p‖ → ‖p‖ ≤ 1 →
        ‖X t l y p - Y t l y p‖ ≤ C*(l⁻¹)^n) : FlightFrameTimeFit K X := by
  intro n
  obtain ⟨Y,hY,C,hC,c⟩ := h n
  obtain ⟨Z,hZ,D,hD,d⟩ := hY n
  refine ⟨Z,hZ,C+D,add_nonneg hC hD,?_⟩
  intro t ht l hl y hy p hp hq
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y t l y p) _).trans
    (add_le_add (c t ht l hl y hy p hp hq) (d t ht l hl y hy p hp hq))

namespace FlightFrameTimeFit

theorem congr (h : FlightFrameTimeFit K X)
    (he : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ y p, Y t l y p = X t l y p) :
    FlightFrameTimeFit K Y := by
  intro n
  obtain ⟨P,hP,C,hC,price⟩ := h n
  exact ⟨P,hP,C,hC,fun t ht l hl y hy p hp hq => by
    rw [he t ht l hl y p]
    exact price t ht l hl y hy p hp hq⟩

theorem add (h : FlightFrameTimeFit K X) (g : FlightFrameTimeFit K Y) :
    FlightFrameTimeFit K (fun t l y p => X t l y p + Y t l y p) := by
  intro n
  obtain ⟨P,hP,C,hC,c⟩ := h n
  obtain ⟨Q,hQ,D,hD,d⟩ := g n
  refine ⟨_,hP.add hQ,C+D,add_nonneg hC hD,?_⟩
  intro t ht l hl y hy p hp hq
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (c t ht l hl y hy p hp hq) (d t ht l hl y hy p hp hq))

theorem sum {ι : Type*} (S : Finset ι) {f : ι → Mode} (hf : ∀ i ∈ S, FlightFrameTimeFit K (f i)) :
    FlightFrameTimeFit K (fun t l y p => ∑ i ∈ S, f i t l y p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact FlightFrameTimeModes.zero.fit
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hi₀ := hf i (Finset.mem_insert_self ..)
    have h₀ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd := hi₀.add h₀
    exact hadd

theorem width (h : FlightFrameTimeFit K X) (a : ℝ → ℂ) {D : ℝ} (ha : ∀ l, 2 ≤ l → ‖a l‖ ≤ D) :
    FlightFrameTimeFit K (fun t l y p => a l • X t l y p) := by
  have hD := (norm_nonneg _).trans (ha 2 le_rfl)
  intro n
  obtain ⟨P,hP,C,hC,c⟩ := h n
  refine ⟨_,hP.width a ha,D*C,mul_nonneg hD hC,?_⟩
  intro t ht l hl y hy p hp hq
  rw [← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul (ha l hl) (c t ht l hl y hy p hp hq) (norm_nonneg _) hD

theorem smooth (h : FlightFrameTimeFit K X) (hK : IsCompact K)
    (a : E × Space3 × Space3 → ℂ) (ha : ∀ t ∈ K ×ˢ univ, ContDiffAt ℝ ∞ a t) :
    FlightFrameTimeFit K (fun t l y p => a (t,y,p) • X t l y p) := by
  let S := closedBall (0:Space3) 1
  have hc : IsCompact S := isCompact_closedBall ..
  have cont : ContinuousOn a (K ×ˢ S ×ˢ S) := fun t ht =>
    (ha t ⟨ht.1,mem_univ _⟩).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (hK.prod (hc.prod hc)).exists_bound_of_continuousOn cont
  intro n
  obtain ⟨P,hP,C,hC,c⟩ := h n
  have hD' : 0 ≤ max D 0 := le_max_right ..
  refine ⟨_,hP.smooth a ha,max D 0*C,mul_nonneg hD' hC,?_⟩
  intro t ht l hl y hy p hp hq
  have hB := hD (t,y,p) ⟨ht,by simpa only [S,mem_closedBall,dist_zero_right] using hy,
    by simpa only [S,mem_closedBall,dist_zero_right] using hq⟩
  rw [← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul (hB.trans (le_max_left ..)) (c t ht l hl y hy p hp hq) (norm_nonneg _) hD'

end FlightFrameTimeFit

end QG.Scalar.Fields
