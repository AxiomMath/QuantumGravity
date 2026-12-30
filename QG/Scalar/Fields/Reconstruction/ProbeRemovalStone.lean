import QG.Scalar.Fields.Operators.MarkedCentering
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.Fields.Reconstruction.ProbeRemovalQuadratic
import QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight

/-! The physical cut Stone bound on every canonical probe. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The exact physical Stone insertion on the natural infrared domain.
The ordinary energy values are taken in the original cut frame. -/
theorem probeRemoval_physical_stone_graph_price
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {probe : Amp}, Amplitude probe →
      Amplitude (weightAmp (probeRemovalWeight (m+1)) probe) →
      Amplitude (weightAmp (removalWeight) probe) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power ((m+1 : ℕ) : ℝ)) v z →
        ∃ b, Graph (w.Φ probe).operator (x.J v) b ∧
          (S.fock c.hbar).energy.graphBound m (x.J.symm b)
            ((C * normAmp (weightAmp (probeRemovalWeight (m+1)) probe) +
              D * normAmp (weightAmp (removalWeight) probe)) * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  have hE := S.energyScale c.quantum
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, D, hD, hSymbol⟩ :=
    probeRemoval_realizes_symbol a S hs (Removal.graphInverse E) (Removal.graphInverse_self hE.nonnegative)
      hWaves m
  refine ⟨C, hC, D, hD, ?_⟩
  intro probe hp hm h₀ v z hz
  obtain ⟨T, U, _, _, hU, _, hStone, hRewrite, _⟩ :=
    Removal.extend_realization c.quantum hE.nonnegative (hE.core zero_le_one)
      (hSymbol probe hp hm h₀) (cut_graph a S B hp (generators_spec a S B hp).1)
  have hv := (Removal.graphInverse_iff hE.nonnegative (m+1) _ _).mp hz
  rw [Nat.add_comm, Removal.graphInverse_add hE.nonnegative] at hv
  have hCut : Graph (generators a S B probe).1.operator v (T (Removal.graphInverse E m z)) :=
    hv.symm ▸ hStone _
  refine ⟨x.J (T (Removal.graphInverse E m z)), (field_graph x a S B hx w hp freqMeas _ _).mp hCut,
    U z, ?_, (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))⟩
  rw [x.J.symm_apply_apply, hRewrite]
  exact (Removal.graphInverse_iff hE.nonnegative m _ _).mpr rfl

/-- On a canonical probe, the macroscopic marked field costs a
square-root inverse scale on the difference of comparison columns. -/
theorem marked_probe_error_price (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Probe c f) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u z : x.H.E},
      Graph ((S.fock c.hbar).energy.power 2) (x.J.symm u) z →
      ∃ y, Graph (w.Φ (responseProbe L f)).operator u y ∧
        ‖y‖ ≤ (K / Real.sqrt L) * Real.sqrt (‖u‖ * ‖z‖) := by
  obtain ⟨C, hC, D, hD, hPrice⟩ := probeRemoval_physical_stone_graph_price w a S B hx 0
  let K := C * normAmp (weightAmp (probeRemovalWeight 1) f) +
    D * normAmp (weightAmp removalWeight f)
  have hK : 0 ≤ K := by unfold K normAmp; positivity
  have hWeight : probeRemovalWeight 0 = removalWeight := by
    funext k
    simp [probeRemovalWeight]
  refine ⟨K, hK, fun {L} hL {u z} hz => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  let E := (S.fock c.hbar).energy
  have hg0 : Graph (E.power 0) (x.J.symm u) (x.J.symm u) := by rw [powerZero]
  obtain ⟨p, hp, hpn⟩ := powerMidpoint (S.energyScale c.quantum).nonnegative
    (by norm_num : (0 : ℝ) ≤ 2) hg0 hz
  have hp₁ : Graph (E.power ((0 + 1 : ℕ) : ℝ)) (x.J.symm u) p := by
    norm_num at hp ⊢
    exact hp
  have hpBound : ‖p‖ ≤ Real.sqrt (‖u‖ * ‖z‖) := by
    rw [x.J.symm.norm_map] at hpn
    exact (Real.sqrt_le_sqrt hpn).trans' (Real.sqrt_sq (norm_nonneg _)).symm.le
  obtain ⟨hf₁, hn₁⟩ := probeRemoval_dilated_bound hL 1 hf.1 (probeRemoval_of_probe 1 hf)
  obtain ⟨hf₀, hn₀⟩ := probeRemoval_dilated_bound hL 0 hf.1 (probeRemoval_of_probe 0 hf)
  rw [hWeight] at hf₀ hn₀
  obtain ⟨q, hq, v, hv, hvn⟩ := hPrice (dilate_valid hL₀ hf.1) hf₁ hf₀ hp₁
  rw [x.J.apply_symm_apply] at hq
  have hqNorm : ‖q‖ ≤ Real.sqrt L * K * ‖p‖ := by
    rw [Nat.cast_zero, powerZero] at hv
    rw [← x.J.symm.norm_map q, hv]
    refine hvn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [K, Nat.zero_add, mul_add, mul_left_comm] using
      add_le_add (mul_le_mul_of_nonneg_left hn₁ hC.le)
        (mul_le_mul_of_nonneg_left hn₀ hD.le)
  have hs : L • (L⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
  refine ⟨L⁻¹ • q, (marked_dilated_graph w hL₀ hf.1 _ _).mp (hs.symm ▸ hq), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le)]
  have hRoot : 0 < Real.sqrt L := Real.sqrt_pos.2 hL₀
  have hInv : L⁻¹ * Real.sqrt L = (Real.sqrt L)⁻¹ := by
    conv_rhs => rw [← one_div]
    apply (eq_div_iff hRoot.ne').2
    rw [mul_assoc, Real.mul_self_sqrt hL₀.le, inv_mul_cancel₀ hL₀.ne']
  calc
    _ ≤ L⁻¹ * (Real.sqrt L * K * ‖p‖) :=
      mul_le_mul_of_nonneg_left hqNorm (inv_nonneg.mpr hL₀.le)
    _ = (K / Real.sqrt L) * ‖p‖ := by
      rw [← mul_assoc, ← mul_assoc, hInv, div_eq_mul_inv, mul_comm K]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpBound (div_nonneg hK hRoot.le)

end QG.Scalar.Fields
