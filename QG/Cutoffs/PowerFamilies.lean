import QG.Cutoffs.WallPowers
import QG.Cutoffs.BoxLabels
import QG.Oscillator.FieldGraphs

/-! Bounds on all powers, with a degree threshold allowed to depend
on the order. The parameter can index tests and input columns jointly. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {H : Hilbert} {ι Ω : Type} {l : Filter ι} {F G : ι → Spectrum H}
    {Y : ι → Ω → H.E}

def BoundedPowers (l : Filter ι) (F : ι → Spectrum H) (Y : ι → Ω → H.E) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ t, (F i).graphBound k (Y i t) C

theorem BoundedPowers.transfer (h : BoundedPowers l F Y)
    (ht : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, PowerEstimate (F i) (G i) k k C) :
    BoundedPowers l G Y := by
  intro k
  obtain ⟨M,hM,hm⟩ := h k
  obtain ⟨C,hC,hc⟩ := ht k
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  filter_upwards [hm,hc] with i hi hi' t
  obtain ⟨y,hy,hb⟩ := hi t
  obtain ⟨z,hz,hz'⟩ := hi' _ _ hy
  exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_left hb hC)⟩

variable {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {D : ι → Dynamics H hbar}
    {B : ι → Resolution g s} {d : ι → Occupation (g+s) → ℝ}

def profileSpectrum (hh : 0 < hbar) {n : ℕ} (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (d : ι → Occupation n → ℝ) (i : ι) :=
  weightSpectrum (occupationBasis hh U) (d i)

/-- Uniform estimates on the common carrier. Both the frame and the
energy may vary. Each power has its own threshold. -/
structure PowerControl (l : Filter ι) (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (B : ι → Resolution g s)
    (D : ι → Dynamics H hbar) (d : ι → Occupation (g+s) → ℝ) : Prop where
  steps : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
    (∀ m, shiftLevel m ≤ d i m) ∧ LogSteps (d i) C
  equivalent : ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l,
    PowerEstimate (D i).energy (profileSpectrum hh U d i) k k C ∧
    PowerEstimate (profileSpectrum hh U d i) (D i).energy k k C
  actions : ∀ᶠ i in l,
    (D i).field = fields hh (B i) U ∧
    ∀ z, (D i).S.act (.disp z) = disp hh (B i) U z

namespace PowerControl
variable (P : PowerControl l hh U B D d)
include P

theorem powerEquiv {x : ι → Ω → H.E} :
    BoundedPowers l (profileSpectrum hh U d) x ↔
      BoundedPowers l (fun i => (D i).energy) x := by
  constructor
  · intro h
    apply h.transfer
    intro k
    obtain ⟨C,hC,hc⟩ := P.equivalent k
    exact ⟨C,zero_le_one.trans hC,hc.mono fun _ hm => hm.2⟩
  · intro h
    apply h.transfer
    intro k
    obtain ⟨C,hC,hc⟩ := P.equivalent k
    exact ⟨C,zero_le_one.trans hC,hc.mono fun _ hm => hm.1⟩

theorem vacuumPowers :
    BoundedPowers (Ω := Ω) l (profileSpectrum hh U d)
      (fun m _ => (D m).S.vacuum) := by
  apply P.powerEquiv.mpr
  intro k
  refine ⟨1,zero_le_one,.of_forall fun m _ => ?_⟩
  let A := D m
  refine ⟨A.S.vacuum,?_,(vacuumNorm _).le⟩
  change Graph (A.energy.power k) A.S.vacuum A.S.vacuum
  induction k with
  | zero => exact (energy_zero _ _ _).mpr rfl
  | succ k ih => exact (energy_succ A.positive k _ _).mpr ⟨_,A.zero,by rwa [add_zero]⟩

variable {x y : ι → Ω → H.E} {n : ℕ}
    {K : Set (Sample n)} {z : Ω → Sample n}
    (hK : IsCompact K) (hz : ∀ t, z t ∈ K)

include hK hz in
theorem fieldPowers {f : Sample n → Label} (hf : Continuous f)
    (h : ∀ᶠ m in l, ∀ t,
      Graph ((D m).field (f (z t))).operator (x m t) (y m t))
    (hx : BoundedPowers l (profileSpectrum hh U d) x) :
    BoundedPowers l (profileSpectrum hh U d) y := by
  intro k
  obtain ⟨M,hM,hm⟩ := hx (k+1)
  obtain ⟨L,hD,hs⟩ := P.steps
  obtain ⟨R,hR,hr⟩ := projectLabels (g := g) (s := s) hf hK
  obtain ⟨C,hC,hb⟩ := field_weight_graph hh U (R+R) L k
    hD.le (Nat.cast_nonneg _)
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [hm,h,hs,P.actions] with m hi hg hd he t
  obtain ⟨u,hu,hu'⟩ := hi t
  rw [Nat.cast_succ] at hu
  have hp := hr (B m) _ (hz t)
  obtain ⟨v,hv,w,hw,hw'⟩ := hb (B m) _ (add_le_add hp.1 hp.2)
    (d m) hd.1 hd.2 _ _ hu
  have hy := hg t
  rw [he.1] at hy
  rw [graphUnique hv hy] at hw
  exact ⟨w,hw,hw'.trans (mul_le_mul_of_nonneg_left hu' hC.le)⟩

include hK hz in
theorem displacementPowers {f : Sample n → Label} (hf : Continuous f)
    (h : ∀ᶠ m in l, ∀ t,
      y m t = (D m).S.act (.disp (f (z t))) (x m t))
    (hx : BoundedPowers l (profileSpectrum hh U d) x) :
    BoundedPowers l (profileSpectrum hh U d) y := by
  intro k
  obtain ⟨M,hM,hm⟩ := hx k
  obtain ⟨L,hD,hs⟩ := P.steps
  obtain ⟨R,hR,hr⟩ := projectLabels (g := g) (s := s) hf hK
  obtain ⟨C,hC,hb⟩ := field_displacement_bound hh U (R+R) L k
    (add_nonneg hR hR) hD.le (Nat.cast_nonneg _)
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [hm,h,hs,P.actions] with m hi hg hd he t
  obtain ⟨u,hu,hu'⟩ := hi t
  have hp := hr (B m) _ (hz t)
  obtain ⟨w,hw,hw'⟩ := hb (B m) (d m) (fun i => (shiftLevel_one i).trans (hd.1 i))
    hd.2 (tendsto_atTop_mono hd.1 shiftLevel_cofinite) _ (add_le_add hp.1 hp.2) _ _ hu
  rw [hg t,he.2]
  exact ⟨w,hw,hw'.trans (mul_le_mul_of_nonneg_left hu' hC.le)⟩

end PowerControl

variable {c : Constants} {p : Plan c} {a : Site}

namespace Visits

variable (V : Visits p) (a : Site)
def energies (m : ℕ × Wall) := (V.walled a m).dyn.energy

variable (L : Layers p a)

theorem powerControl :
    PowerControl (degreeTail a p.series) c.quantum (p.coordinates a)
      (fun _ => p.basis a) (fun m => (V.walled a m).dyn) L.diagonal := by
  refine ⟨L.steps,?_,degreeEventually.mpr ⟨0,fun d _ he _ w => ?_⟩⟩
  · intro k
    obtain ⟨C,hC,hc⟩ := V.powers a L k
    refine ⟨C,hC,hc.mono fun m hm => ?_⟩
    obtain ⟨h₁,h₂,_⟩ := hm _ (Nat.cast_nonneg k) le_rfl
    exact ⟨h₁,h₂⟩
  · exact ⟨(V.model a d he w).field,(V.model a d he w).displacement⟩

theorem powerEquiv {x : ℕ × Wall → Ω → (p.H a).E} :
    BoundedPowers (degreeTail a p.series) L.scaleAt x ↔
      BoundedPowers (degreeTail a p.series) (V.energies a) x :=
  (V.powerControl a L).powerEquiv

theorem vacuumPowers :
    BoundedPowers (Ω := Ω) (degreeTail a p.series) L.scaleAt
      (fun m _ => (V.walled a m).dyn.S.vacuum) :=
  (V.powerControl a L).vacuumPowers

variable {a L} {x y : ℕ × Wall → Ω → (p.H a).E} {n : ℕ}
    {K : Set (Sample n)} {z : Ω → Sample n}
    (hK : IsCompact K) (hz : ∀ t, z t ∈ K)

include hK hz in
theorem fieldPowers {f : Sample n → Label} (hf : Continuous f)
    (h : ∀ᶠ m in degreeTail a p.series, ∀ t,
      Graph ((V.walled a m).dyn.field (f (z t))).operator (x m t) (y m t))
    (hx : BoundedPowers (degreeTail a p.series) L.scaleAt x) :
    BoundedPowers (degreeTail a p.series) L.scaleAt y :=
  (V.powerControl a L).fieldPowers hK hz hf h hx

include hK hz in
theorem displacementPowers {f : Sample n → Label} (hf : Continuous f)
    (h : ∀ᶠ m in degreeTail a p.series, ∀ t,
      y m t = (V.walled a m).dyn.S.act (.disp (f (z t))) (x m t))
    (hx : BoundedPowers (degreeTail a p.series) L.scaleAt x) :
    BoundedPowers (degreeTail a p.series) L.scaleAt y :=
  (V.powerControl a L).displacementPowers hK hz hf h hx

end Visits
end QG.Cutoffs
