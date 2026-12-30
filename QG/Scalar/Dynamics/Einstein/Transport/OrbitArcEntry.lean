import QG.Scalar.Dynamics.Einstein.Transport.OrbitMotion
import QG.Scalar.Dynamics.Einstein.Opening.OpeningColourCentre
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! The physical interval budget propagates through a bounded
colour path with a uniform cost proportional to the radius squared. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {z : Bool} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

theorem OrbitArc.intervals (h : OrbitArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : OpeningIntervals c L x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ Icc (-1:ℝ) 1) :
    OpeningIntervals c (L ∘ φ) (fun n => f (φ n) (s n)) := by
  obtain ⟨K, hK, hStart⟩ := hx
  obtain ⟨R,hR,move⟩ := h.motion
  refine ⟨K+R^2, by positivity, ?_⟩
  filter_upwards [hφ.eventually move, hφ.eventually hStart,
    (hL.comp hφ).eventually (orbit_force_interval C hw hR)] with n hMotion hStart hForce
  obtain ⟨hn, M, T, hRet, hMotion⟩ := hMotion
  intro lo hi hlo hOrder hHi hWidth
  let S := (legEnergy c) ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  let g (q : ℝ) := openingSpeed C w δ a (j (φ n)) M T hn (h.valid (φ n) q)
  let u (q : ℝ) := openingForce C w δ a (j (φ n)) M T hn (h.valid (φ n) q)
  have hg (q : ℝ) := opening_speed_support C w δ a (j (φ n)) M T hn
    (h.valid (φ n) q) (h.weighted (φ n) q)
  have hu (q : ℝ) := opening_force_valid C w δ a (j (φ n)) M T hn
    (h.valid (φ n) q) (h.weighted (φ n) q)
  have hMove := opening_energy_indicator c hS (A := R^2*L (φ n)^(-1/200:ℝ))
    (zero_lt_one.trans_le hn) (f := f (φ n)) (g := g) (u := u)
    (h.valid (φ n)) (fun q => h.weighted (φ n) q 1)
    (fun q _ => (hg q).1) (fun q _ => (hg q).2.1 1)
    (fun q _ => (hu q).1) (fun q _ => (hu q).2 1)
    (fun q hq => (hMotion q hq).2 1)
    (fun q _ => opening_speed_diagonal C w δ a (j (φ n)) M T hn (h.valid (φ n) q))
    (fun q hq => hForce hn δ a (j (φ n)) z M T hRet (h.valid (φ n) q)
      (h.weighted (φ n) q) (hMotion q hq).1 lo hi hlo hOrder hHi hWidth) (s n) (hs n)
  rw [h.start] at hMove
  calc
    _ ≤ normAmp (S.indicator (toEnergy c (x (φ n)))) + R^2*L (φ n)^(-1/200:ℝ) := hMove
    _ ≤ K*L (φ n)^(-1/200:ℝ) + R^2*L (φ n)^(-1/200:ℝ) :=
      add_le_add (hStart lo hi hlo hOrder hHi hWidth) le_rfl
    _ = _ := by rw [Function.comp_apply, add_mul]

theorem OrbitArc.entry (h : OrbitArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L b x)
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Icc (-1:ℝ) 1) :
    BroadEntry c L b (fun n => f n (q n)) :=
  ⟨h.input hx.input tendsto_id hq, h.intervals hw hL hx.intervals tendsto_id hq⟩

theorem OrbitArc.centre (h : OrbitArc C w δ a j z L x f) {t : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ht : |t| ≤ 1) :
    ∃ (g : ℕ → ℝ → Amp) (α : ℕ → ℝ → ℝ), ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) z (L n) t
      (fun s => toEnergy c (f n s)) (g n) (α n) := by
  obtain ⟨_,_,motion⟩ := h.motion
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp motion
  have choice (n : ℕ) : ∃ g α, n₀ ≤ n → BroadColourCentre C w δ a (j n) z (L n) t
      (fun s => toEnergy c (f n s)) g α := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨hl,M,T,keep,move⟩ := hn₀ n hn
      obtain ⟨g,α,sol⟩ := opening_colour_centre C w hδ ha keep hl (h.valid n)
        (h.weighted n) (fun s hs => (move s hs).2) ht
      exact ⟨g,α,fun _ => sol⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose g α sol using choice
  exact ⟨g,α,eventually_atTop.mpr ⟨n₀,sol⟩⟩

end QG.Scalar.Dynamics.Einstein
