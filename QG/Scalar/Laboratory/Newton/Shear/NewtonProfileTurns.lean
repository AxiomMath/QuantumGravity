import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered
import QG.Scalar.Laboratory.Newton.Shear.NewtonGlobalArcs
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowPrices

/-! Two unpropagated profile expansions on the actual entrance
and exit arcs. Only the starting amplitude is compared with a
reference. The second starting point is the first endpoint. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- One profile arc with its scaled velocity in the differential
equation and in the displaced row. -/
def NewtonProfileStep (c : Constants) (H : ℕ → ℕ → Op completedHilbert)
    (L t δ p M : ℝ) (f : ℝ → Amp) : Prop :=
  let d := L * normAmp (toEnergy c (f 0))^2
  NewtonRadialArc c L t δ f (fun u => NewtonProfileColumn c H L p M d (f u))

/-- The two masked expansions on the unpropagated joint band.
The comparison with the physical word uses both rows at the
actual meeting radii, in the reverse order on exit. -/
def NewtonProfileTurns (c : Constants) (H : Bool → ℕ → ℕ → Op completedHilbert)
    (W : Windows) (rate : ℕ → ℝ) (C δ L p : ℝ) (reverse : Bool) (x y : Amp) : Prop :=
  let t : ℝ := if reverse then -1 else 1
  ∃ (f g : ℝ → Amp) (M N : ℝ),
    f 0 = x ∧ f t = g 0 ∧ g t = y ∧ 0 ≤ M ∧ 0 ≤ N ∧
    NewtonWindowPrice W rate (1/2) 32 C L M ∧ NewtonWindowPrice W rate (1/2) 32 C L N ∧
    NewtonProfileStep c (H reverse) L t δ p M f ∧
    NewtonProfileStep c (H (!reverse)) L t δ p N g

variable {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {W : Windows} {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}

/-- One starting neighbourhood works before the desired endpoint
accuracy. Both graph prices, the order-two displacement and the
high weight at the exit are then paid on every admissible pair. -/
theorem NewtonProfileArcs.turns
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    {P : Set Amp} (hP : ∀ x ∈ P, X 2 x ∧ 0 < normAmp x) (hc : IsCompact (ampLp '' P))
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {C : ℝ}, 0 ≤ C →
    ∀ᶠ L : ℝ in atTop, ∀ {p : ℝ} {reverse : Bool} {x y : Amp},
      46 ≤ p → normAmp (weightAmp (labelWeight 70) x) ≤ R →
      (∃ z ∈ P, xNorm 2 (toEnergy c x - z) ≤ ρ) →
      NewtonProfileTurns c H W rate C δ L p reverse x y →
      Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
      X 2 (toEnergy c x) ∧ X 2 (toEnergy c y) ∧
      xNorm 2 (toEnergy c y - toEnergy c x) ≤ ε ∧
      normAmp (weightAmp (labelWeight 70) y) ≤ 4 * R ∧
      ∀ {A D : ℝ}, 0 ≤ A → A * L^(1/64:ℝ) ≤ D → D ≤ L^(1/4:ℝ) →
        NewtonColourPair c s visible stage K H near reverse 0 L p A D x y := by
  obtain ⟨τ,hτ,step⟩ := arcs hP hc (R := 2*R) (by positivity)
  refine ⟨τ/2,half_pos hτ,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,applyStep⟩ := step (min ε τ/2) (half_pos (lt_min hε hτ))
  refine ⟨δ,hδ,?_⟩
  intro C hC
  filter_upwards [applyStep, newton_window_prices windows (α := 1/2) (β := 32)
    (by norm_num) (by norm_num) hC 0 (p := 17) le_rfl] with L motion prices
  intro p reverse x y hp hx hNear turns
  let t : ℝ := if reverse then -1 else 1
  have ht : |t| ≤ 1 := by cases reverse <;> norm_num [t]
  obtain ⟨f,g,M,N,hf,join,hg,hM,hN,priceM,priceN,firstArc,lastArc⟩ := turns
  obtain ⟨z,hz,hxz⟩ := hNear
  rw [← hf] at hx hxz
  have firstMove {B : ℝ} (hB : B ≤ L^(1/4:ℝ)) :=
    motion (i := reverse) (f := f) (M := M) ht hp hB (hx.trans (by linarith only [hR]))
      ⟨z,hz,hxz.trans (half_le_self hτ.le)⟩ firstArc
  obtain ⟨_,h₀,h₁,dist₁,size₁,_⟩ := firstMove le_rfl
  have close : xNorm 2 (toEnergy c (f t) - z) ≤ τ := by
    refine (newton_arc_triangle h₁ h₀ (hP z hz).1).trans ?_
    have small := div_le_div_of_nonneg_right (min_le_right ε τ) (by norm_num : (0:ℝ) ≤ 2)
    exact (add_le_add (dist₁.trans small) hxz).trans_eq (add_halves _)
  have size := size₁.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  rw [join] at close size
  have lastMove {B : ℝ} (hB : B ≤ L^(1/4:ℝ)) :=
    motion (i := !reverse) (f := g) (M := N) ht hp hB size ⟨z,hz,close⟩ lastArc
  obtain ⟨_,_,h₂,dist₂,size₂,_⟩ := lastMove le_rfl
  rw [← hg,← hf]
  refine ⟨lastArc.1 t, (lastArc.2.2.2 t right_mem_uIcc).1,h₀,h₂,?_,?_,?_⟩
  · rw [← join] at dist₂
    exact (newton_arc_triangle h₂ h₁ h₀).trans
      ((add_le_add dist₂ dist₁).trans ((add_halves _).trans_le (min_le_left _ _)))
  · exact size₂.trans ((mul_le_mul_of_nonneg_left size (by norm_num)).trans_eq (by ring))
  · intro A D hA budget hD
    have cost₂ := ((prices hM hN priceM priceN).2.1 A hA).trans budget
    have h₂' := cost₂.trans hD
    have h₁' := (le_mul_of_one_le_right (mul_nonneg hA (Real.exp_pos _).le)
      (Real.one_le_exp (by positivity : 0 ≤ N+1))).trans h₂'
    exact ⟨f,g,M,N,rfl,join,rfl,hM,hN,cost₂,(firstMove h₁').1,(lastMove h₂').1⟩

end QG.Scalar.Laboratory
