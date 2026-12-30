import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerInverse
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockInverseCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

/-! The exact lower radial defect and its normalized inverse carry. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical LogMass QG.Spectral
open private rareReturn_lower_displacement rareReturn_lower_preserves_below
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- The actual free-energy defect of the installed lower product is a
column of the fitted radial generator and stays in the same reducing
interval. The clipped symbols only realize maximal graphs there. -/
theorem rareReturn_closing_radial_lower_column
    (R : RadialProduct.Data p A f) (hB : 0 < c.mass * R.M.B) {v : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * R.M.B)) v = v) :
    let E := x.F.energy
    let B := c.mass * R.M.B
    let Y := R.low.apply
    let T := coarseFreeEnergy x (B/32)
    let Hₚ : Spectrum x.H := (Witness.carriedPVM f.radial.symm E).spectral
    let y := T v
    let k := Y.symm (T (Y v)) - y
    Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧ E.P (Iio B) k = k := by
  intro E B Y T Hₚ y k
  let I := Iio B
  have hIp : MeasurableSet I := measurableSet_Iio
  have hY (u : x.H.E) (hu : E.P I u = u) : E.P I (Y u) = Y u :=
    rareReturn_lower_preserves_below Y (rareReturn_lower_displacement R) hu
  have hYInv (u : x.H.E) (hu : E.P I u = u) : E.P I (Y.symm u) = Y.symm u :=
    rareReturn_lower_preserves_below Y.symm
      (lowerClock_displacement_symm _ (rareReturn_lower_displacement R)) hu
  have hA (u : x.H.E) (hu : E.P I u = u) : Graph E.operator u (T u) ∧ E.P I (T u) = T u := by
    have hcap : E.P (Iic B) u = u := by
      have hEq : E.P (Iic B) * E.P I = E.P I := by
        have hSub : I ⊆ Iic B := fun e he => mem_Iic.mpr (show e < B from he).le
        rw [← E.inter _ _ measurableSet_Iic hIp, inter_eq_right.mpr hSub]
      have h := DFunLike.congr_fun hEq u
      change E.P (Iic B) (E.P I u) = E.P I u at h
      rwa [hu] at h
    have h := coarseFreeEnergy_graph x (div_pos hB (by norm_num : (0 : ℝ) < 32)) u
    rw [show 32*(B/32) = B by ring, hcap] at h
    have h' := projectionGraph hIp freqMeas h
    rw [hu] at h'
    exact ⟨h, graphUnique h' h⟩
  have hIn := hA v hv
  have hOut := hA (Y v) (hY v hv)
  have hSum : y+k = Y.symm (T (Y v)) := by dsimp only [k]; abel
  refine ⟨hIn.1, ?_, ?_⟩
  · apply (rareReturn_closing_radial_lower_readback R hv).mpr
    change Graph E.operator (Y v) (Y (y+k))
    simpa only [hSum, LinearIsometryEquiv.apply_symm_apply] using hOut.1
  · exact map_sub (E.P I) _ _ |>.trans
      (congrArg₂ (· - ·) (hYInv _ hOut.2) hIn.2)

private theorem closingClock_free_scaled_energy_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (j a : ℝ) {v z : x.H.E}
    (hz : Graph ((S.fock (L*c.hbar)).energy.power j) v z) :
    Graph ((S.fock (L*c.hbar)).energy.power j) (x.F.free a v) (x.F.free a z) := by
  let E := (S.fock c.hbar).energy
  let D := (S.scaling L).symm
  have hComm (u : x.H.E) : D (x.F.free a u) = (S.fock c.hbar).free (a/L) (D u) := by
    apply (S.scaling L).injective
    change S.scaling L ((S.scaling L).symm (x.F.free a u)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hF, ← S.free_scaling c.quantum hL,
      LinearIsometryEquiv.apply_symm_apply, show L*(a/L) = a by field_simp]
  apply (rareReturn_ordered_scaledGraph S c hL j _ _).mpr
  change Graph (E.power j) (D (x.F.free a v)) (D (x.F.free a z))
  rw [hComm, hComm]
  exact boundedPreserves (powerMeas j) (forwardBB c.hbar (a/L))
    ((rareReturn_ordered_scaledGraph S c hL j v z).mp hz)

/-- The literal inverse clock carry spends only a fixed normalized graph
order and the ordinary displacement cost on its undilated label.
The input graph is on the already applied radial column. -/
theorem rareReturn_closing_clock_inverse_carry_scaled {m : ℕ} {j K : ℝ}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hInv : ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      let U := x.J.trans x.energyMap
      Graph ((S.fock (L*c.hbar)).energy.power j) v z →
        (S.fock (L*c.hbar)).energy.graphBound m (U.symm v) (K*‖z‖))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {α : Amp}, Amplitude α →
      (∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0) →
      ∀ (a : ℝ) {u z : x.H.E},
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
        let W := (1+M)^m * (1+δ^(-3/4 : ℝ))
        Graph ((S.fock (L*c.hbar)).energy.power j) u z →
        x.F.energy.graphBound m (Q (D (x.F.free a u)))
          ((3 + C*(c.hbar*M*W*normAmp α) + c.hbar*M*(normAmp α)^2)^m * K * ‖z‖) := by
  obtain ⟨C, hC, hDisp⟩ := rareReturn_closing_annular_displacement_power S c.quantum m
  refine ⟨C, hC, ?_⟩
  intro L hL α hα hBand a u z D U Q W hz
  have hL₀ := zero_lt_one.trans_le hL
  have hFree := closingClock_free_scaled_energy_graph S hF hL₀ j a hz
  obtain ⟨y, hy, hyN⟩ := hInv hL hFree
  have hComoving := (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mp hy
  obtain ⟨w, hw, hwN⟩ := hDisp hδ hM hα hBand hComoving
  have hEq : Q (D (x.F.free a u)) = S.displacement α ((S.scaling L).symm (U.symm (x.F.free a u))) := by
    let v := U.symm (x.F.free a u)
    change D (S.displacement (dilate L α) (U.symm (D.symm (D (x.F.free a u))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    have hScale := S.scaling_displacement hL₀ hα ((S.scaling L).symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at hScale
    rw [show D (S.displacement (dilate L α) v) = (S.scaling L).symm
      (S.displacement (dilate L α) v) by dsimp only [D]; rw [hF]; rfl]
    rw [← hScale, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨w, ?_, ?_⟩
  · rw [hEq, show x.F.energy = (S.fock c.hbar).energy from congrArg (fun F => F.energy) hF]
    exact hw
  · rw [LinearIsometryEquiv.norm_map] at hwN
    rw [free_norm] at hyN
    rw [mul_assoc]
    have hN : 0 ≤ normAmp α := Real.sqrt_nonneg _
    exact hwN.trans (mul_le_mul_of_nonneg_left hyN (by positivity [c.quantum.le]))

end QG.Scalar.Fields
