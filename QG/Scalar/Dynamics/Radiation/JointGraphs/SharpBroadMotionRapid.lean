import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumPlacement

/-! Rapid identity estimates in the laboratory frame give both broad comparisons. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private broadTransport_identity from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

set_option autoImplicit false

/-- The missing short shells can contribute a cubic error on the growing
ball. The joint columns have a fixed energy price up to subpower losses. -/
def BroadColumnPrice (c : Constants) (L : ℕ → ℝ) (a : ℕ → Amp)
    (err : ℕ → completedHilbert.E → ℝ) : Prop :=
  (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v,
    BroadInputs (base c) (L ∘ φ) R D v → ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
      let y := pulseLabFrame (base c) completedSectors (L (φ n)) (a (φ n)) (v n)
      err (φ n) y ≤ L (φ n)^(-93/100+ξ : ℝ)*R n^(3/2:ℝ)*D n) ∧
  ∀ v, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
    ∀ p > (0:ℝ), ∀ᶠ n in atTop,
      err n (pulseLabFrame (base c) completedSectors (L n) (a n) (v n)) ≤ (L n)^(-p)

theorem broadMotion_of_column_price {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert} (hL : Tendsto L atTop atTop)
    (h : BroadColumnPrice c L a (fun n u => ‖U n u - u‖)) :
    BroadMotion (base c) completedSectors L a a U := by
  let W : ℕ → Unitary (base c).H (base c).H := U
  let J (n : ℕ) := pulseLabFrame (base c) completedSectors (L n) (a n)
  let A (n : ℕ) := ((J n).trans (W n)).trans (J n).symm
  let V : ℕ → Unitary (base c).H (base c).H :=
    fun _ => LinearIsometryEquiv.refl ℂ (base c).H.E
  have hFrame (n : ℕ) (v : (base c).H.E) :
      ‖A n v - V n v‖ = ‖W n (J n v) - J n v‖ := by
    change ‖(J n).symm (W n (J n v)) - v‖ = _
    calc
      _ = ‖(J n).symm (W n (J n v)) - (J n).symm (J n v)‖ := by
        rw [LinearIsometryEquiv.symm_apply_apply]
      _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine ⟨⟨V, broadTransport_identity hL, ?_⟩, ?_⟩
  · intro ξ hξ
    obtain ⟨k,hk,hPrice⟩ := broad_diagonal (base c) L
      (fun n R D v => ‖W n (J n v) - J n v‖ ≤ (L n)^(-93/100+ξ:ℝ)*R^(3/2:ℝ)*D)
      (fun φ hφ R D v hv => h.1 φ hφ R D v hv ξ hξ) 1
    refine ⟨k,hk,?_⟩
    filter_upwards [hPrice] with n hn R hR hRange v D hD hv
    rw [hFrame]
    exact hn hR hRange hD hv
  · change BroadVacuum (base c) completedSectors L A
    apply BroadVacuum.of_rapid (V := V) hL (fittedTangentAt_refl completedSectors atTop)
      (fun _ hv => hv) (fun _ hv => hv)
    intro v hv p hp
    filter_upwards [h.2 v hv p hp] with n hn
    rw [hFrame]
    exact hn

theorem broadColumnPrice_of_rapid {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert} (hL : Tendsto L atTop atTop)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v,
      BroadInputs (base c) (L ∘ φ) R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let y : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L (φ n)) (a (φ n)) (v n)
        ‖U (φ n) y - y‖ ≤ L (φ n)^(-p)*D n) :
    BroadColumnPrice c L a (fun n u => ‖U n u - u‖) := by
  constructor
  · intro φ hφ R D v hv ξ hξ
    filter_upwards [h φ hφ R D v hv 1 one_pos,(hL.comp hφ).eventually_ge_atTop 1,hv.1]
      with n hn hl hIn
    have hR := hIn.1
    have hD := hIn.2.2
    have hRate : L (φ n)^(-1 : ℝ) ≤ L (φ n)^(-93/100+ξ : ℝ)*R n^(3/2 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith : (-1 : ℝ) ≤ -93/100+ξ)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hl) _)
          (Real.one_le_rpow hR (by norm_num)))
    exact hn.trans (mul_le_mul_of_nonneg_right hRate ((norm_nonneg _).trans hD))
  · intro v hv p hp
    have hEnergy (m : ℕ) : ∀ᶠ n in atTop, (base c).F.energy.graphBound m (v n) (L n) := by
      filter_upwards [jointColumn_energy (x := base c) v completedSectors hL hv m 1 one_pos]
        with n hn
      rw [Real.rpow_one] at hn
      exact hn
    have hInputs : BroadInputs (base c) L (fun _ => 1) L v := by
      refine ⟨?_, ?_⟩
      · filter_upwards [hL.eventually_ge_atTop 1, hEnergy 0] with n hl hNorm
        exact ⟨le_rfl, Real.one_le_rpow hl (by norm_num),
          graphBound_to_norm_rare (x := base c) (by simpa only [Nat.cast_zero] using hNorm)⟩
      · intro m
        filter_upwards [hL.eventually_ge_atTop 1, hEnergy m] with n hl hn
        obtain ⟨z, hz, hNorm⟩ := hn
        exact ⟨z, hz, hNorm.trans (by simp only [one_pow, mul_one]; linarith)⟩
    have hRapid := h id tendsto_id (fun _ => 1) L v hInputs (p+1) (by positivity)
    filter_upwards [hRapid, hL.eventually_ge_atTop 1] with n hn hl
    refine hn.trans_eq ?_
    change L n ^ (-(p+1))*L n = L n ^ (-p)
    calc
      _ = (L n)^(-(p+1)) * (L n)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (L n)^(-(p+1) + 1) := (Real.rpow_add (zero_lt_one.trans_le hl) _ _).symm
      _ = _ := by
        congr 1
        ring

theorem broadMotion_of_rapid {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert} (hL : Tendsto L atTop atTop)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v,
      BroadInputs (base c) (L ∘ φ) R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let y : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L (φ n)) (a (φ n)) (v n)
        ‖U (φ n) y - y‖ ≤ L (φ n)^(-p)*D n) :
    BroadMotion (base c) completedSectors L a a U := by
  exact broadMotion_of_column_price hL (broadColumnPrice_of_rapid hL h)

end QG.Scalar.Dynamics.Radiation
