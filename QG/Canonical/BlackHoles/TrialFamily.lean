import QG.Canonical.BlackHoles.Incoming

/-! Volume IV · The incoming characteristic chart and the smooth histories on which the
wave equation is solved before closing the delayed mass law. -/

noncomputable section
open MeasureTheory
open scoped ContDiff Topology Classical

namespace QG.Canonical.TrialFamily

open ScalarModel ScalarModel.BH

def source (d : Taper) (a b : ℝ) : Set Plane :=
  Set.Icc a b ×ˢ Set.Ioc d.collar d.D

/-- The physical strip between the first and last incoming rays, with
their times evaluated at the normalized radius of the physical point. -/
def target (d : Taper) (m : ℝ → ℝ) (u : Plane → Plane) (a b : ℝ) : Set Plane :=
  {p | pos m p ∈ Set.Ioc d.collar d.D ∧
    p.1 ∈ Set.Icc (u (a,pos m p)).1 (u (b,pos m p)).1}

def incomingWeight {d : Taper} (S : Static d) (m : ℝ → ℝ) (p : Plane) : ℝ :=
  (fieldN S m p)⁻¹ * (1 - S.b (pos m p))

def incomingDenominator {d : Taper} (S : Static d) (m : ℝ → ℝ) (p : Plane) : ℝ :=
  fieldF S m p + deriv m p.1 * pos m p * incomingWeight S m p

def incomingSlope {d : Taper} (S : Static d) (m : ℝ → ℝ) (p : Plane) : ℝ :=
  let x := pos m p
  if x ≤ 3 then 0 else -incomingWeight S m p / incomingDenominator S m p

structure RayChart {d : Taper} (S : Static d) (m η t : ℝ → ℝ)
    (u : Plane → Plane) (a b : ℝ) : Prop where
  ordered : a ≤ b
  mass : ∀ z, 0 < m z
  radius : ∀ q ∈ source d a b, pos m (u q) = q.2
  outer : ∀ s ∈ Set.Icc a b, (u (s,d.D)).1 = t s
  smooth : ∀ q ∈ source d a b, ContDiffAt ℝ ∞ u q
  increasing : ∀ q ∈ source d a b, 0 < deriv (fun s => (u (s,q.2)).1) q.1
  noncharacteristic : ∀ q ∈ source d a b, 3 < q.2 → 0 < incomingDenominator S m (u q)
  incoming : ∀ q ∈ source d a b,
    HasDerivAt (fun x => η (u (q.1,x)).1) (incomingSlope S m (u q)) q.2
  inverse : ∃ v : Plane → Plane, Set.LeftInvOn v u (source d a b) ∧
    ∀ p ∈ target d m u a b, ContDiffAt ℝ ∞ v p

theorem RayChart.timeOrder {d : Taper} {S : Static d} {m η t : ℝ → ℝ}
    {u : Plane → Plane} {a b x : ℝ} (h : RayChart S m η t u a b)
    (hx : x ∈ Set.Ioc d.collar d.D) :
    StrictMonoOn (fun s => (u (s,x)).1) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro s hs
    have hu := (h.smooth (s,x) ⟨hs,hx⟩).continuousAt
    have hc : ContinuousAt (fun v : ℝ => (v,x)) s := continuousAt_id.prodMk continuousAt_const
    exact (continuous_fst.continuousAt.comp (hu.comp_of_eq hc rfl)).continuousWithinAt
  · intro s hs
    exact h.increasing (s,x) ⟨interior_subset hs,hx⟩

theorem RayChart.coverage {d : Taper} {S : Static d} {m η t : ℝ → ℝ}
    {u : Plane → Plane} {a b : ℝ} (h : RayChart S m η t u a b) :
    Set.BijOn u (source d a b) (target d m u a b) := by
  have left : a ∈ Set.Icc a b := ⟨le_rfl, h.ordered⟩
  have right : b ∈ Set.Icc a b := ⟨h.ordered, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s,x⟩ ⟨hs,hx⟩
    have hr := h.radius (s,x) ⟨hs,hx⟩
    have hm := (h.timeOrder hx).monotoneOn
    change pos m (u (s,x)) ∈ Set.Ioc d.collar d.D ∧ _
    exact ⟨hr ▸ hx, by
      rw [hr]
      exact ⟨hm left hs hs.1, hm hs right hs.2⟩⟩
  · obtain ⟨v, hv, _⟩ := h.inverse
    exact hv.injOn
  · intro p hp
    rcases hp with ⟨hx, hb⟩
    let x := pos m p
    have hc : ContinuousOn (fun s => (u (s,x)).1) (Set.Icc a b) := by
      intro s hs
      have hu := (h.smooth (s,x) ⟨hs,hx⟩).continuousAt
      have hc : ContinuousAt (fun v : ℝ => (v,x)) s := continuousAt_id.prodMk continuousAt_const
      exact (continuous_fst.continuousAt.comp (hu.comp_of_eq hc rfl)).continuousWithinAt
    obtain ⟨s, hs, ht⟩ := intermediate_value_Icc h.ordered hc hb
    refine ⟨(s,x), ⟨hs,hx⟩, Prod.ext ht ?_⟩
    have hr := h.radius (s,x) ⟨hs,hx⟩
    dsimp only [pos] at hr
    change (u (s,x)).1 = p.1 at ht
    rw [ht] at hr
    have he := (div_eq_iff (h.mass p.1).ne').mp hr
    exact he.trans (div_mul_cancel₀ p.2 (h.mass p.1).ne')

theorem RayChart.smoothInverse {d : Taper} {S : Static d} {m η t : ℝ → ℝ}
    {u : Plane → Plane} {a b : ℝ} (h : RayChart S m η t u a b) :
    ∃ v : Plane → Plane, Set.LeftInvOn v u (source d a b) ∧
      Set.RightInvOn v u (target d m u a b) ∧
      ∀ p ∈ target d m u a b, ContDiffAt ℝ ∞ v p := by
  obtain ⟨v, hv, hs⟩ := h.inverse
  refine ⟨v, hv, ?_, hs⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := h.coverage.surjOn hp
  exact congrArg u (hv hq)

/-- Backward incoming characteristics continue from the cut to the
already prescribed static exterior. -/
def StaticReturn {d : Taper} {S : Static d} {l : Tag} {m η t mark : ℝ → ℝ} {a : ℝ}
    (T : Incoming.Trace S l m η t mark a) : Prop :=
  ∀ p ∈ Incoming.exterior d l m η, -1 ≤ η p.1 →
    ∃ z₀ ≤ p.1, η z₀ = -1 ∧ ∃ r : ℝ → ℝ,
      r p.1 = p.2 ∧ T.V p = T.V (z₀,r z₀) ∧
      ∀ z ∈ Set.Icc z₀ p.1, (z,r z) ∈ Incoming.exterior d l m η ∧
        HasDerivAt r (-Incoming.speed S m (z,r z)) z

/-- Volume IV · Choose the finite list of input bounds before solving on the whole trial
family. Even the clock correction to a power jet of order j uses the rate jet of order j+1.
Output costs may use the entire list. -/
structure JetPlan where
  input : ℕ
  output : ℕ
  reserve : output < input
  cost : ℕ → ℝ

structure RateWindow where
  travel : ℝ
  lower : ℝ
  positive : 0 < travel ∧ 0 < lower
  jets : JetPlan

structure History (l : Tag) (B : ℕ → ℝ) (W : RateWindow) where
  m : ℝ → ℝ
  η : ℝ → ℝ
  t : ℝ → ℝ
  smooth : ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ t
  clock : η 0 = 0 ∧ ∀ z, 0 < m z ∧ (η z ≤ -1 → m z = M l) ∧
    HasDerivAt η (m z)⁻¹ z ∧ t (η z) = z ∧ η (t z) = z
  bounds : ∀ v ∈ Set.Icc 0 (last l+2),
    let ρ := fun s => m (M l*s)/M l
    ρ v ∈ Set.Icc 0.97 (1+B 0/(M l)^2) ∧
      (∀ j : ℕ, 0 < j → j ≤ W.jets.input → |iteratedDeriv j ρ v| ≤ B j/(M l)^2)
  residence : 0 < η (M l*(last l+2))
  /-- Continue the bounded history past the last outer stamp through
  the travel of its entire incoming ray. The feedback stops at the stamp. -/
  extension : ∀ s ∈ Set.Icc (η (M l*(last l+2))) (η (M l*(last l+2))+W.travel),
    m (t s)/M l ∈ Set.Icc 0.97 (1+B 0/(M l)^2)
  rate : ∀ s ∈ Set.Icc (-1) (η (M l*(last l+2))+W.travel),
    let p := fun y => -deriv m (t y)
    let Q := (m (t s))⁻¹ ^ 2
    0 ≤ p s ∧ p s ≤ B 0 * Q ∧
      (0 ≤ s → W.lower * Q ≤ p s) ∧
      ∀ j : ℕ, 0 < j → j ≤ W.jets.input → |iteratedDeriv j p s| ≤ B j * Q

def History.finish {l : Tag} {B : ℕ → ℝ} {W : RateWindow} (h : History l B W) : ℝ :=
  h.η (M l * (last l+2))

/-- The selected mass and its own pilot retain their positive-order
bounds, including the last inward travel. -/
def History.fullJets {l : Tag} {B : ℕ → ℝ} {W : RateWindow} (h : History l B W) : Prop :=
  ∀ j : ℕ, 0 < j →
    (∀ v ∈ Set.Icc 0 (last l+2),
      |iteratedDeriv j (fun u => h.m (M l*u)/M l) v| ≤ B j/(M l)^2) ∧
    ∀ s ∈ Set.Icc (-1) (h.finish+W.travel),
      |iteratedDeriv j (fun y => -deriv h.m (h.t y)) s| ≤ B j * (h.m (h.t s))⁻¹ ^ 2

def History.samePast {l : Tag} {B : ℕ → ℝ} {W : RateWindow}
    (h g : History l B W) (σ : ℝ) : Prop :=
  h.t σ = g.t σ ∧ Set.EqOn h.m g.m (Set.Iic (h.t σ)) ∧
    Set.EqOn h.t g.t (Set.Iic σ)

def key (l : Tag) : ℕ × ℝ × ℝ := (l.1,total l,prompt l)

def History.sameClock {l : Tag} {B : ℕ → ℝ} {W : RateWindow}
    (h : History l B W) (m η t : ℝ → ℝ) : Prop :=
  h.m = m ∧ h.η = η ∧ h.t = t

/-- Smooth dependence tested jointly on smooth finite-dimensional
families and the entire characteristic strip. -/
def SmoothWave {d : Taper} {l : Tag} {B : ℕ → ℝ} {W : RateWindow} (a : ℝ)
    (wave : History l B W → ScalarModel.BH.Modes) : Prop :=
  ∀ n (O : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → History l B W), IsOpen O →
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (h p.1).m p.2) (O ×ˢ Set.univ) →
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (h p.1).η p.2) (O ×ˢ Set.univ) →
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (h p.1).t p.2) (O ×ˢ Set.univ) →
    ∀ i ∈ d.list, ∀ k > (0:ℝ),
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × Plane => wave (h p.1) i k p.2)
        {p | p.1 ∈ O ∧ p.2 ∈ source d a (h p.1).finish}

end QG.Canonical.TrialFamily
