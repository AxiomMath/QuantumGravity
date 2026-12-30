import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAnnulus
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMenu
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitUnclip
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWindow

/-! The contraction calculation on the selected local Stone groups.
Remove the growing energy window on both variables in the weak limit,
then discard the disjoint shells by exact commutation. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W} {D : Bool → NewtonLocalGroup c}

/-- A single colour, at a radial annulus cutting only finitely
many shells of that colour and containing each of them in full. -/
theorem newton_hit_physical (rot : NewtonLocalRotation Z D) (i : Bool) {V : Set Space3}
    (hV : ∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V))
    (hCut : ∃ m : ℕ, ∀ j, Nat.sqrt (Z.window.d+j) % 2 = (if i then 1 else 0) →
      let A := wickVertexDyadic_annulus ((2:ℝ)^(Z.window.d+j))
        (wickVertexDyadicStageLength (Z.window.J j))
      (j < m ∧ A ⊆ V) ∨ Disjoint A V) :
    NewtonHitContractions (D i) V := by
  apply newton_hit_contractions_of_contact
  intro n f hf hv
  obtain ⟨_,_,U,hU,hlim⟩ := rot
  obtain ⟨K,hK,hBound⟩ := newton_local_prefix Z U hU
  obtain ⟨m,hm⟩ := hCut
  let w := Z.window
  let a : Fin 2 := if i then 1 else 0
  let s (j : ℕ) := (2:ℝ)^(w.d+j)
  let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
  let b := 2*w.C₁+1
  have hb : 0 < b := by dsimp only [b]; linarith [w.energy,c.quantum]
  have hℓ (j : ℕ) : 1 ≤ ℓ j := by
    have hLog := Real.log_nonneg (show 1 ≤ w.J j by linarith [(w.stage j).1])
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J j) by linarith)]
  choose X hX hAct using fun j => newton_hit_window C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    (show 0 < s j by unfold s; positivity) (hℓ j) (w.I j) (w.meets j) n
    (w.cap j) (w.F j) (w.bounded j) (w.C₁/s j) (w.C₂/(s j)^2)
  refine newton_hit_active (V := V) (d := w.d) (n := n) (m := m) (i := a) X ?_
    (newtonHitK (D i) (n+1)) ?_ hf hv
  · intro j hj
    have hi : a.val = if i then 1 else 0 := by cases i <;> rfl
    rcases hm j (hj.trans hi) with ⟨hlt,hs⟩|hd
    · exact Or.inl ⟨hlt,hAct j V hV _ (Or.inl ⟨hs,rfl⟩)⟩
    · exact Or.inr (hAct j V hV _ (Or.inr ⟨hd,rfl⟩))
  let Q := newtonHitQ (n+1)
  let P (l : ℕ) := (completedSectors.fock c.hbar).energy.P (Iic (b*((l:ℝ)+1)))
  let A (k : ℕ) := ∑ j ∈ wickVertexDyadic_colourBlockPrefix w.d a k, X j
  let T := newtonLocalPrefix w U a
  have he (k l : ℕ) : P l * A k * P l = Q * T k l * Q := by
    dsimp only [A,T,newtonLocalPrefix]
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hX j _ (U a l j) (hU a l j)
  refine newton_hit_energy_unclip c.hbar (C := K*((↑(n+1) : ℝ)+1)) hb A
    (newtonHitK (D i) (n+1)) ?_ ?_
  · intro k l
    rw [he]
    have hQ (x : completedHilbert.E) : ‖Q x‖ ≤ ‖x‖ :=
      ((Q.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (newtonHitQ_le _)))
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    exact (hQ _).trans (((hBound a k l).2 _ _ (newtonHitQ_count c (n+1) x)).2.trans
      (mul_le_mul_of_nonneg_left (hQ x) (by positivity)))
  intro v
  have hd := (Q.continuous.tendsto _).comp (hlim i (n+1) _ (newtonHitQ_count c (n+1) v))
  exact hd.congr (fun k => DFunLike.congr_fun (he k (k+1)).symm v)

/-- Both reducing annuli exist for the already chosen splitting.
They are fixed at the dyad before the input and both timings. -/
theorem newton_hit_two_colours (rot : NewtonLocalRotation Z D) :
    ∀ᶠ j : ℕ in atTop, ∃ V₀ V₁ : Set Space3,
      newtonHitBand c j ⊆ V₀ ∧ V₀ ⊆ V₁ ∧ V₁ ⊆ nearBand c j ∧
      NewtonHitContractions (D false) V₀ ∧ NewtonHitContractions (D true) V₁ := by
  filter_upwards [newton_hit_annulus Z.window Z.start] with j hj
  obtain ⟨V₀,V₁,_,_,radial,first,second,third,last,active⟩ := hj
  exact ⟨V₀,V₁,first,second,third.trans last,
    newton_hit_physical rot false (fun p q h => (radial p q h).1) (active false),
    newton_hit_physical rot true (fun p q h => (radial p q h).2) (active true)⟩

end QG.Scalar.Laboratory
