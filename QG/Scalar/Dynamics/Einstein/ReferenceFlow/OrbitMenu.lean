import QG.Scalar.Dynamics.Einstein.Transport.OrbitReached
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPass
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedImpulse
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuBase
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuDrift
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuFlight
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuArc
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadMenus

/-! `sp:II:dy:selected`, `sp:II:dy:subtract`. The same preselection covers unit histories,
shrinking lists and any additional compact laboratory images. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Scattering
open Canonical.RadialDelay (Windows)
open private marked_impulse_compact_labels from QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedImpulse
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {δ a : ℝ} {C : WickVertexCubeFamily N}
  {w : SplittingWindows N c} {A : ℕ → Set RealFrameAmbient}
  {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

structure OrbitMenu (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (δ a : ℝ)
    (A : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  broad : BroadReach C w δ a A P
  reach : ∀ {X : Realized c} {e : Canonical.Background X} {U : Set History},
    Canonical.GoodFamily e U → ∀ W : Windows, OrbitReach (lateShear c) W U P
  arc : ∀ {j : ℕ → ℕ} {i : Bool} {L x f}, Tendsto L atTop atTop → P L x →
    OrbitArc C w δ a j i L x f → ∀ {t : ℕ → ℝ}, (∀ n, t n ∈ Icc (-1:ℝ) 1) →
      P L (fun n => f n (t n))

theorem OrbitMenu.pass (h : OrbitMenu C w δ a A P)
    {j : ℕ → ℕ} {i : Bool} {L x y} (hL : Tendsto L atTop atTop) (hx : P L x)
    (hy : OrbitPass C w δ a j i L x y) : P L y := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hy
  have ht (_ : ℕ) : (if i then (1:ℝ) else -1) ∈ Icc (-1:ℝ) 1 := by cases i <;> norm_num
  exact h.arc hL (h.arc hL hx hf ht) hg ht

theorem orbit_menu (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient)
    (hF : ∀ n H, TotallyBounded H → TotallyBounded (F n H)) :
    ∃ (A : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
      (∀ j, TotallyBounded (A j)) ∧ OrbitMenu C w δ a A P ∧
      ∀ {L x y}, P L x → BroadLabImage F L x y → P L y := by
  obtain ⟨B,hB,_,hLabel⟩ := orbit_menu_base c
  obtain ⟨D,hD,hDrift⟩ := orbit_menu_drift (lateShear c)
  obtain ⟨V,hV,hFlight⟩ := orbit_menu_flight
  obtain ⟨U,hU,hArc⟩ := orbit_menu_arc C w hδ ha
  let K (n : ℕ) (H : Set RealFrameAmbient) :=
    {z | ∃ x ∈ H ∪ B n, ∃ y ∈ H ∪ B n, z = x + y ∨ z = x - y}
  let G (n : ℕ) (H : Set RealFrameAmbient) := K n H ∪ D n H ∪ V n H ∪ U n H ∪ F n H
  have hG (n : ℕ) (H : Set RealFrameAmbient) (hH : TotallyBounded H) : TotallyBounded (G n H) :=
    ((((broad_menu_add (hH.union (hB n))).union (hD n H hH)).union
      (hV n H hH)).union (hU n H hH)).union (hF n H hH)
  obtain ⟨A,P,hA,hBroad,step⟩ := broad_reach C w hδ ha G hG
  have drift {L x y} (hx : P L x) (hy : BroadLabImage D L x y) : P L y :=
    step hx (hy.mono fun _ hn H h => Or.inl (Or.inl (Or.inl (Or.inr (hn H h)))))
  refine ⟨A,P,hA,⟨hBroad,?_,?_⟩,fun hx hy => step hx
    (hy.mono fun _ hn H h => Or.inr (hn H h))⟩
  · intro X e W hW windows
    refine ⟨fun hL _ => hBroad.zero hL,fun hx hφ => hBroad.comp hx hφ.tendsto_atTop,?_,?_,?_⟩
    · intro L d h i y hL hl hd hm _ hy hEntry
      let z n := ((h n)[i]?.getD (0,0)).1
      let u n := toAmp c (y n + energyData c (z n))
      have hz := orbit_marked_impulses hW hL hd hm i
      have hu : BroadEntry c L (fun _ => 1) u := orbit_entry_kick hEntry hz
      obtain ⟨labels,hClosed,hz'⟩ := marked_impulse_compact_labels hW hd hm i
      have hAdd : P L u := by
        apply step hy
        filter_upwards [hLabel hL hClosed hz',hL.eventually_ge_atTop 1] with n hMenu hn H hY
        refine Or.inl (Or.inl (Or.inl (Or.inl
          ⟨_,Or.inl hY,_,Or.inr hMenu,Or.inl ?_⟩)))
        simpa only [u,z,broadLabRead,toAmp_add,kick_toAmp,one_smul] using
          broad_lab_sum hn (hEntry.input.valid n) (hz.input.valid n)
            (hEntry.input.weighted n 2) (hz.input.weighted n 2) 1
      exact drift hAdd (hDrift hL hl hu).1
    · intro L q hL hl hq hx
      exact drift hq (hDrift hL hl hx).2
    · intro L q hL _ hq hx _ s hs
      apply step hq
      filter_upwards [hFlight hL hx.input s hs] with n hn H h
      exact Or.inl (Or.inl (Or.inr (hn H h)))
  · intro j i L x f hL hx hf t ht
    apply step hx
    filter_upwards [hArc hL hf] with n hn H h
    exact Or.inl (Or.inr (hn H h _ (ht n)))

end QG.Scalar.Dynamics.Einstein
