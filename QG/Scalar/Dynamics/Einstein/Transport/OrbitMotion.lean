import QG.Scalar.Dynamics.Einstein.Transport.OrbitArc
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcRadius
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSpeedBound

/-! Both signs of a retained colour at bounded label norm. Choose the
radius at order two before the eventual cutoff for the motion.
Growth and drift are then available at every fixed order. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} (C : WickVertexCubeFamily N)
    {w : SplittingWindows N c} {δ a A R : ℝ}

private theorem orbit_flow (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {x : Amp}, Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
        normAmp (weightAmp (labelWeight 2) x) ≤ R/4 →
      ∃ (f : ℝ → Amp) (hf : ∀ s, Amplitude (f s)), f 0 = x ∧
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) ∧
        ∀ s ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (f s)) ≤ R ∧
          ∀ m, HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L • f u)))
            (ampLp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hL (hf s)))) s := by
  filter_upwards [orbit_speed_bound C hw 2 hδ ha hA hR (by norm_num : (0:ℝ) < 1/4)]
    with L hForce hL j z M T hI hTop x hx hxw hSize
  have hB : 0 < 6*L+L/c.length :=
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (zero_le_one.trans hL) (Real.sqrt_nonneg _))
  obtain ⟨f,hf,h₀,hW,hMove⟩ := orbit_arc_radius hR hB hL
    (fun {_} h => openingSpeed C w δ a j M T hL h)
    (opening_speed_support C w δ a j M T hL) (by
      intro v hv hvW hUnit
      have price := (hForce hL hI hTop hv hvW hUnit).1
      have hu := (opening_force_valid C w δ a j M T hL hv hvW).2 2
      exact ⟨_,hu,opening_speed_diagonal C w δ a j M T hL hv,price.trans
        ((mul_le_mul_of_nonneg_left hUnit (by positivity)).trans_eq (by ring))⟩)
    (opening_speed_lip C w δ a j M T hL hδ ha) hx hxw hSize
  exact ⟨f,hf,h₀,hW,fun s hs => ⟨(hMove s hs).1.trans (half_le_self hR.le),(hMove s hs).2⟩⟩

/-- One path for all orders and both orientations. -/
theorem orbit_motion (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (z : Bool)
    {L : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hIn : MiddleInput (fun _ => 1) x) :
    ∃ f, OrbitArc C w δ a j z L x f := by
  obtain ⟨D,hD,hBound⟩ := hIn.size 2
  let R := 4*(D+1)
  have hR : 0 < R := by unfold R; positivity
  have hSize : ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight 2) (x n)) ≤ R/4 := by
    filter_upwards [hBound] with n hn
    dsimp only [R]
    linarith
  have hx := hIn.valid
  have hxw := hIn.weighted
  choose M T keep using fun n => opening_retained w.d (j n) z (L n)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ((hL.eventually_ge_atTop 1).and
    (hTop.and (hSize.and (hL.eventually (orbit_flow C hw hδ ha hA hR)))))
  have choosePath (n : ℕ) : ∃ (f : ℝ → Amp) (hf : ∀ s, Amplitude (f s)), f 0 = x n ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) ∧
      (n₀ ≤ n → ∀ h : 1 ≤ L n, ∀ s ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (f s)) ≤ R ∧
        ∀ m, HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L n • f u)))
          (ampLp (weightAmp (labelWeight m)
            (openingSpeed C w δ a (j n) (M n) (T n) h (hf s)))) s) := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨hl,top,small,flow⟩ := hn₀ n hn
      obtain ⟨f,hf,start,hW,path⟩ := flow hl (keep n) top (hx n) (hxw n) small
      exact ⟨f,hf,start,hW,fun _ _ => path⟩
    exact ⟨fun _ => x n,fun _ => hx n,rfl,fun _ => hxw n,fun h => (hn h).elim⟩
  choose f hf start weighted path using choosePath
  have growth (m : ℕ) : ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f n s)) ≤ 2*normAmp (weightAmp (labelWeight m) (x n)) := by
    filter_upwards [eventually_ge_atTop n₀,hL.eventually (orbit_speed_bound C hw m hδ ha hA hR
      (by norm_num : (0:ℝ) < 1/2))] with n hn hForce
    obtain ⟨hl,top,_⟩ := hn₀ n hn
    have H := path n hn hl
    let g (s : ℝ) := openingSpeed C w δ a (j n) (M n) (T n) hl (hf n s)
    let u (s : ℝ) := openingForce C w δ a (j n) (M n) (T n) hl (hf n s)
    have hU (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :=
      hForce hl (keep n) top (hf n s) (weighted n s) (H s hs).1
    have hGrow := opening_weighted_growth m (zero_lt_one.trans_le hl) (f := f n) (g := g) (u := u)
      (fun s => weighted n s m)
      (fun s _ => (opening_speed_support C w δ a _ _ _ hl (hf n s) (weighted n s)).2.1 m)
      (fun s _ => (opening_force_valid C w δ a _ _ _ hl (hf n s) (weighted n s)).2 m)
      (fun s hs => (H s hs).2 m)
      (fun s _ => opening_speed_diagonal C w δ a _ _ _ hl (hf n s))
      (fun s hs => (hU s hs).1)
    rwa [start n] at hGrow
  refine ⟨f,start,hf,weighted,⟨R,hR,?_⟩,growth,?_⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    have hl := (hn₀ n hn).1
    exact ⟨hl,M n,T n,keep n,path n hn hl⟩
  intro m ε hε
  filter_upwards [eventually_ge_atTop n₀,growth (m+2),hL.eventually
    (orbit_speed_bound C hw m hδ ha hA hR (half_pos hε))] with n hn hGrow hSpeed
  obtain ⟨hl,top,_⟩ := hn₀ n hn
  have H := path n hn hl
  let g (s : ℝ) := openingSpeed C w δ a (j n) (M n) (T n) hl (hf n s)
  rw [← start n] at hGrow
  have hDrift := opening_weighted_drift m (zero_lt_one.trans_le hl) (ε := ε/2) (f := f n) (g := g)
    (fun s => weighted n s m)
    (fun s _ => (opening_speed_support C w δ a _ _ _ hl (hf n s) (weighted n s)).2.1 m)
    (fun s hs => (H s hs).2 m) hGrow
    (fun s hs => (hSpeed hl (keep n) top (hf n s) (weighted n s) (H s hs).1).2)
  rwa [start n,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hDrift

end QG.Scalar.Dynamics.Einstein
