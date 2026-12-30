import QG.Scalar.Fields.Newton.Spin.HighSpinCoefficient
import QG.Scalar.Fields.Newton.Spin.HighSpinBall
import QG.Scalar.Fields.Newton.Spin.HighSpinForm
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree

/-! Collecting the moving spin coefficients by total number of open
legs. The width and price apply before choosing the incident energy. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "J" => S.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (S.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The laboratory spin polynomial has the same transfer width and
half-degree cap bound at every time in the moving chart. -/
structure HighSpinBand (q : ℕ) (d K : ℝ) (T : ℝ → EndJ) : Prop where
  continuous : ∀ v : Core, Continuous (fun t => (T t v).val)
  symmetric : ∀ t v w, ⟪(T t v).val,w.val⟫_ℂ = ⟪v.val,(T t w).val⟫_ℂ
  cap : ∀ t, ∀ G : Spectrum H, G = J ∨ G = E →
    ∀ b : ℝ, 0 ≤ b → ∀ v : Core, G.P (Iic b) v.val = v.val →
      G.P (Iic (b+d)) (T t v).val = (T t v).val ∧
      ‖(T t v).val‖ ≤ K*Real.sqrt ((1+b)^q)*‖v.val‖

theorem high_spin_degree (m n : ℕ) (d K : ℕ → ℕ → ℝ)
    (hd : ∀ l k, 1 ≤ d l k) (hK : ∀ l k, 0 ≤ K l k) :
    ∃ a ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ T : ℕ → ℕ → ℝ → EndJ,
      (∀ l k, HighSpinBand S c (l+k) (d l k) (K l k) (T l k)) →
      ∀ q : ℕ, HighSpinBand S c q a C
        (fun t => ∑ z ∈ newtonSpinDegree m n q, T z.1 z.2 t) := by
  let I := (Finset.range (m+1)) ×ˢ (Finset.range (n+1))
  let a := 1 + ∑ z ∈ I, d z.1 z.2
  let C := ∑ z ∈ I, K z.1 z.2
  have hd₀ (z : ℕ × ℕ) (_ : z ∈ I) := zero_le_one.trans (hd z.1 z.2)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Finset.sum_nonneg hd₀)
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => hK z.1 z.2
  refine ⟨a,ha,C,hC,?_⟩
  intro T hT q
  have hSub : newtonSpinDegree m n q ⊆ I := Finset.filter_subset _ _
  have hPrice : (∑ z ∈ newtonSpinDegree m n q, K z.1 z.2) ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => hK z.1 z.2)
  constructor
  · intro v
    simp only [LinearMap.sum_apply,Submodule.coe_sum]
    exact continuous_finsetSum _ fun z _ => (hT z.1 z.2).continuous v
  · intro t v w
    simp only [LinearMap.sum_apply,Submodule.coe_sum,sum_inner,inner_sum]
    exact Finset.sum_congr rfl fun z _ => (hT z.1 z.2).symmetric t v w
  · intro t G hG b hb v hv
    simp only [LinearMap.sum_apply,Submodule.coe_sum]
    constructor
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have hda : d z.1 z.2 ≤ a :=
        (Finset.single_le_sum hd₀ (hSub hz)).trans (le_add_of_nonneg_left zero_le_one)
      exact high_cap_mono (add_le_add_right hda b) ((hT z.1 z.2).cap t G hG b hb v hv).1
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ z ∈ newtonSpinDegree m n q, K z.1 z.2*Real.sqrt ((1+b)^q)*‖v.val‖ := by
          apply Finset.sum_le_sum
          intro z hz
          rw [← ((newtonSpinDegree_mem m n q z).mp hz).2.2]
          exact ((hT z.1 z.2).cap t G hG b hb v hv).2
        _ ≤ C * Real.sqrt ((1+b)^q)*‖v.val‖ := by
          rw [← Finset.sum_mul,← Finset.sum_mul]
          gcongr

/-- The common joint domain needs only three extra input orders
at degree two. This is the graph bound used by the propagator. -/
theorem high_spin_graph (q m : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C ≥ (0:ℝ), ∀ {K : ℝ}, 0 ≤ K → ∀ {T : ℝ → EndJ},
      HighSpinBand S c q d K T → ∀ t,
      movingCoreBound (T t) m (m+(q+1)/2+2) (C*K) := by
  let n := (q+1)/2
  obtain ⟨C,hC,price⟩ := newton_cubic_power_degree m n d hd
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have dom (b : ℝ) (hb : 0 ≤ b) (v : H.E) (hv : (J).P (Iic b) v = v) : v ∈ Core := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    exact (reached_wait_capped_power J hJ hb (Nat.cast_nonneg i) hv).choose_spec.1.1
  refine ⟨C,hC,?_⟩
  intro K hK T hT t v
  let Z := (Core).subtype.comp (T t)
  have hPrice (b : ℝ) (hb : 0 ≤ b) (w : Core) (hw : (J).P (Iic b) w.val = w.val) :
      ‖Z w‖ ≤ K*(1+b)^n*‖w.val‖ := by
    have hRoot : Real.sqrt ((1+b)^q) ≤ (1+b)^n := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [pow_two,← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by unfold n; omega)
    refine (hT.cap t J (Or.inl rfl) b hb w hw).2.trans ?_
    gcongr
  obtain ⟨y,hy,hyN⟩ := price J hJ Core dom Z (hT.symmetric t) hK
    (fun b hb w hw => (hT.cap t J (Or.inl rfl) b hb w hw).1) hPrice v
    (movingCorePower_graph J (m+n+2) v)
  rw [graphUnique (movingCorePower_graph J m (T t v)) hy]
  exact hyN

/-- All orders of the two marginal form estimates for the quadratic term. -/
theorem high_spin_quadratic (p : ℕ) (hp : 1 ≤ p) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C ≥ (0:ℝ), ∀ {K : ℝ}, 0 ≤ K → ∀ {T : ℝ → EndJ},
      HighSpinBand S c 2 d K T → ∀ t, ∀ G : Spectrum H, G = J ∨ G = E →
        BroadImaginary J G p (T t) (C*K) := by
  obtain ⟨C,hC,price⟩ := high_spin_form S c p hp hd
  refine ⟨C,hC,?_⟩
  intro K hK T hT t
  apply price hK (T t) (hT.symmetric t)
  intro G hG b hb v hv
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ 1+b)] using hT.cap t G hG b hb v hv

end QG.Scalar.Fields
