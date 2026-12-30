import QG.Scalar.Geometry.Flow.ReadingJetWords

/-! The commuted linearized Hamiltonian velocity loses no derivatives in
the variable tangent. Only derivatives of the solved base enter its
coefficient bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

def linearizedWordRemainder {n : ℕ} (a : Fin n → Axis) (y v : Amp) : Amp :=
  spatialWord a (G.linearization y v) - G.linearization y (spatialWord a v)

theorem linearizedWordRemainder_smooth {n : ℕ} (a : Fin n → Axis) {y v : Amp}
    (hy : inBall G.radius y) (hys : SmoothEnergy y) (hvs : SmoothEnergy v) :
    SmoothEnergy (G.linearizedWordRemainder a y v) :=
  fun m => x_sub (smooth_spatialWord (G.linearization_smoothEnergy hy hys hvs) a m)
    (G.linearization_smoothEnergy hy hys (smooth_spatialWord hvs a) m)

private theorem spatialAxis_sub_reading (j : Axis) (y v : Amp) :
    spatialAxis j (y - v) = spatialAxis j y - spatialAxis j v := by
  funext k i
  simp only [spatialAxis, Pi.sub_apply, mul_sub]

private theorem spatialWord_zero_reading {n : ℕ} (a : Fin n → Axis) :
    spatialWord a (0 : Amp) = 0 := by
  simpa only [zero_smul] using spatialWord_smul a 0 (0 : Amp)

private theorem linearizedWordRemainder_succ {n : ℕ} (a : Fin n → Axis) (j : Axis) {y v : Amp}
    (hy : inBall G.radius y) (hys : SmoothEnergy y) (hvs : SmoothEnergy v) :
    G.linearizedWordRemainder (Fin.cons j a) y v =ᵐ[volume]
      spatialAxis j (G.linearizedWordRemainder a y v) +
        G.jet y ![spatialAxis j y, spatialWord a v] := by
  filter_upwards [(G.linearization_spatialAxis hy hys (smooth_spatialWord hvs a) j).2]
    with k hk
  simp only [linearizedWordRemainder, spatialWord_cons, spatialAxis_sub_reading, Pi.add_apply,
    Pi.sub_apply, hk]
  abel

theorem linearizedVelocityCommutator_bound (N : ℕ) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ {y v : Amp}, inBall G.radius y → SmoothEnergy y → SmoothEnergy v →
      xNorm (N + 2) y ≤ M →
      (∀ k ≤ N + 1, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) →
      ∀ {n : ℕ}, n + 1 ≤ N → ∀ a : Fin n → Axis,
      normAmp (vectorField (G.linearizedWordRemainder a y v)) ≤ K * xNorm n v := by
  classical
  choose J hJ hjet using fun l => G.jet_word_weak_bound (N := N + 1) hM hC l
  let J₀ := ∑ l ∈ Finset.range (N + 1), J l
  have hJ₀ : 0 ≤ J₀ := Finset.sum_nonneg fun l _ => hJ l
  have hJJ {l : ℕ} (hl : l ≤ N) : J l ≤ J₀ :=
    Finset.single_le_sum (fun l _ => hJ l) (Finset.mem_range.mpr (by omega))
  have hsum (n : ℕ) :
      ∃ A ≥ 0, ∀ l, n + l ≤ N → ∀ {y v : Amp},
        inBall G.radius y → SmoothEnergy y → SmoothEnergy v → xNorm (N+2) y ≤ M →
        (∀ k ≤ N + 1, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) →
        ∀ (a : Fin n → Axis) (b : Fin l → Axis),
        normAmp (spatialWord b (G.linearizedWordRemainder a y v)) ≤ A * xNorm (n+l-1) v := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro l hl y v hy hys hvs hsize hj a b
      simp only [linearizedWordRemainder, spatialWord_zero, sub_self, spatialWord_zero_reading,
        normAmp_zero, zero_mul, le_refl]
    | succ n ih =>
      obtain ⟨A, hA, hsum'⟩ := ih
      refine ⟨A + J₀, add_nonneg hA hJ₀, ?_⟩
      intro l hl y v hy hys hvs hsize hj a b
      let j := a 0
      let d := Fin.tail a
      let r := G.linearizedWordRemainder d y v
      let u : Fin 2 → Amp := ![spatialAxis j y, spatialWord d v]
      have ha : a = Fin.cons j d := (Fin.cons_self_tail a).symm
      have he := spatialWord_ae_congr b (G.linearizedWordRemainder_succ d j hy hys hvs)
      have hu (i : Fin 2) : SmoothEnergy (u i) := by
        fin_cases i
        · exact fun m => (spatialAxis_bound m j (hys (m + 1))).1
        · exact smooth_spatialWord hvs d
      have hcoeff (i : Fin 2) (hi : i ≠ 1) : xNorm (l + 2) (u i) ≤ M := by
        have hi' : i = 0 := by omega
        subst i
        simpa only [u, Matrix.cons_val_zero] using
          (spatialAxis_bound (l + 2) j (hys (l + 3))).2.trans
            ((lower_X (by omega) (hys (N + 2))).2.trans hsize)
      have hy' : xNorm (l + 3) y ≤ M := (lower_X (by omega) (hys (N + 2))).2.trans hsize
      have hjB : normAmp (spatialWord b (G.jet y u)) ≤ J₀ * xNorm (n + l) v := by
        refine (hjet l (by omega : 2 + l ≤ N + 1) hy hys hy' hj hu 1 hcoeff b).trans ?_
        have hu' : xNorm l (u 1) ≤ xNorm (n+l) v := by
          simpa only [u, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_comm l n] using
            (spatialWord_bound l d (hvs (l+n))).2
        exact mul_le_mul (hJJ (by omega)) hu' (xNorm_nonneg _ _) hJ₀
      have hrB : normAmp (spatialWord b (spatialAxis j r)) ≤ A * xNorm (n+l) v := by
        have h := hsum' (l+1) (by omega : n + (l+1) ≤ N) hy hys hvs hsize hj d (Fin.snoc b j)
        simpa only [spatialWord_snoc, show n + (l+1) - 1 = n+l by omega] using h
      have hrX : X 0 (spatialWord b (spatialAxis j r)) := by
        rw [← spatialWord_snoc]
        exact smooth_spatialWord (G.linearizedWordRemainder_smooth d hy hys hvs) (Fin.snoc b j) 0
      have hjX := smooth_spatialWord (G.jet_smoothEnergy hy hys hu) b 0
      rw [ha, normAmp_ae_congr he, spatialWord_add, show n + 1 + l - 1 = n + l by omega]
      calc
        _ ≤ normAmp (spatialWord b (spatialAxis j r)) + normAmp (spatialWord b (G.jet y u)) := by
          simpa only [xNorm_zero_eq_normAmp] using xNorm_add_le hrX hjX
        _ ≤ A * xNorm (n + l) v + J₀ * xNorm (n + l) v := add_le_add hrB hjB
        _ = _ := (add_mul ..).symm
  choose A hA hAB using hsum
  let A₀ := ∑ n ∈ Finset.range (N + 1), A n
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun n _ => hA n
  refine ⟨(Fintype.card Axis : ℝ) * A₀, mul_nonneg (by positivity) hA₀, ?_⟩
  intro y v hy hys hvs hsize hj n hn a
  let R := G.linearizedWordRemainder a y v
  have hrS := G.linearizedWordRemainder_smooth a hy hys hvs
  have hR := vectorField_bound_of_spatial 0 (fun j => (spatialAxis_bound 0 j (hrS 1)).1)
  rw [← xNorm_zero_eq_normAmp]
  refine hR.2.trans ?_
  have hAA : A n ≤ A₀ :=
    Finset.single_le_sum (fun n _ => hA n) (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ ∑ _j : Axis, A₀ * xNorm n v := by
      apply Finset.sum_le_sum
      intro j _
      have h := hAB n 1 hn hy hys hvs hsize hj a (Fin.cons j Fin.elim0)
      change normAmp (spatialAxis j R) ≤ A n * xNorm (n+1-1) v at h
      rw [Nat.add_sub_cancel] at h
      rw [xNorm_zero_eq_normAmp]
      exact h.trans (mul_le_mul_of_nonneg_right hAA (xNorm_nonneg _ _))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
