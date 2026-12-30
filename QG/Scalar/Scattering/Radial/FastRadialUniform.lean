import QG.Scalar.Scattering.Clustering.FastPacketNet
import QG.Scalar.Scattering.Radial.FastRadialFixed
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Products.OrderedPacketLinear

/-! Uniform signed radial limits on symmetrized smooth packet families. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass Recognition

open private fastRadial_free_cancel fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private ae_invariant_congr from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid

open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

private theorem fastRadial_sector_le {c : Constants} {x : Realized c}
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (m : ℕ) {v : x.H.E}
    {u : Sector (2 + m)} (hu : x.F.wave (2 + m) v =ᵐ[volume] cartesian c u)
    (t : ℝ) (z : ℂ) :
    normSector (cartesian c (timedActiveRadialResidual ϑ (some w) t z u)) ≤
      ‖x.F.free (-(c.hbar * t))
        ((occupationRadialCarrier x ϑ (fun _ => some w) (fun _ => hw)).op
          (x.F.free (c.hbar * t) v)) - z • v‖ := by
  let T := occupationRadialCarrier x ϑ (fun _ => some w) (fun _ => hw)
  let U := x.F.free (c.hbar * t) v
  let d := x.F.free (-(c.hbar * t)) (T.op U) - z • v
  have hTimed : x.F.wave (2 + m) U =ᵐ[volume] cartesian c (labTimedSector t u) :=
    fastRadial_lab_wave hu t
  have hTimedOrdered : Ordered (cartesian c (labTimedSector t u)) :=
    ordered_of_ae_eq ⟨(x.F.valid _ _).1, (x.F.valid _ _).2.2⟩ hTimed
  have hOutput : x.F.wave (2 + m) (T.op U) =ᵐ[volume]
      cartesian c (transform ϑ (some w) (labTimedSector t u)) := by
    refine (T.wave _ _).trans (occupationRadialTransform_congr c ϑ hw
      (ordered_cartesian_invariant_fock_wave c x.F m U) hTimedOrdered ?_)
    exact (ae_invariant_congr c m hTimed).trans (ae_invariant_cartesian c m _)
  have hRestore : x.F.free (c.hbar * t) d = T.op U - z • U := by
    dsimp only [d, U]
    rw [map_sub, map_smul, fastRadial_free_cancel]
  have hCart : cartesian c (timedActiveRadialResidual ϑ (some w) t z u) =
      cartesian c (transform ϑ (some w) (labTimedSector t u)) -
        z • cartesian c (labTimedSector t u) := by
    funext k i
    simp only [timedActiveRadialResidual, cartesian, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_div, mul_div_assoc]
  have hResidual : x.F.wave (2 + m) (x.F.free (c.hbar * t) d) =ᵐ[volume]
      cartesian c (timedActiveRadialResidual ϑ (some w) t z u) := by
    rw [hRestore, hCart]
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    exact (fock_wave_sub x.F _ _ _).trans
      (hOutput.sub ((S.wave_smul (2 + m) z U).trans (hTimed.const_smul z)))
  change normSector (cartesian c (timedActiveRadialResidual ϑ (some w) t z u)) ≤ ‖d‖
  rw [normSector, ← Boson.sectorInner_congr hResidual hResidual, ← free_norm (c.hbar * t) d]
  exact (Real.sqrt_le_sqrt (sectorInner_le_norm x (2 + m) _)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

/-- At either time end the radial residual tends to zero in the Cartesian
sector norm, uniformly on the symmetrized smooth packet family. Positive
dilations change the convergence condition only through the scaled dates. -/
theorem timedActiveRadialResidual_uniform {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) {n : ℕ} (hn : 2 ≤ n)
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (hF : SmoothPackets c F P)
    (a t : ℕ → ℝ) (ha : ∀ᶠ l in atTop, 0 < a l) (out : Bool)
    (ht : Tendsto (fun l => a l * t l) atTop (times out)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ u ∈ F, normSector (cartesian c
      (timedActiveRadialResidual ϑ (some w) (t l) (if out then Complex.I else -Complex.I)
        (rescalePacket (a l) (symmetrize u)))) < ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let z : ℂ := if out then Complex.I else -Complex.I
  let s (r : ℝ) := c.hbar * r
  let T := occupationRadialCarrier x ϑ (fun _ => some w) (fun _ => hw)
  let d (r : ℝ) (v : x.H.E) := x.F.free (-(s r)) (T.op (x.F.free (s r) v)) - z • v
  let B := occupationRadialBound ϑ + ‖z‖
  have hB : 0 ≤ B := add_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)
  have hBound (r : ℝ) (v : x.H.E) : ‖d r v‖ ≤ B * ‖v‖ := by
    calc
      _ ≤ ‖T.op (x.F.free (s r) v)‖ + ‖z‖ * ‖v‖ := by
        simpa only [d, free_norm, norm_smul] using
          norm_sub_le (x.F.free (-(s r)) (T.op (x.F.free (s r) v))) (z • v)
      _ ≤ occupationRadialBound ϑ * ‖v‖ + ‖z‖ * ‖v‖ := by
        apply add_le_add_left
        rw [← free_norm (s r) v]
        exact T.op.le_of_opNorm_le (occupationRadialCarrier_norm_le x ϑ _ _) _
      _ = B * ‖v‖ := (add_mul _ _ _).symm
  have hScale : Tendsto s (times out) (times out) := by
    cases out
    · exact (tendsto_const_mul_atBot_of_pos c.quantum).mpr tendsto_id
    · exact (tendsto_const_mul_atTop_of_pos c.quantum).mpr tendsto_id
  have hOrd (u : Sector (2 + m)) (hu : u ∈ F) : Ordered (cartesian c u) := (hF.1 u hu).2.1
  have hStrong (u : Sector (2 + m)) (hu : u ∈ F) :
      Tendsto (fun l => ‖d (a l * t l) (p.inject (2 + m) u)‖) atTop (𝓝 0) := by
    let v := p.inject (2 + m) u
    have hProj : fockHighCountProjection x.F v = v := by
      apply wave_extensionality x.F
      intro j
      by_cases hj : 2 ≤ j
      · exact fockHighCountProjection_wave_high x.F hj v
      · exact (fockHighCountProjection_wave_low x.F (Nat.lt_of_not_ge hj) v).trans
          ((p.others (2 + m) u (hOrd u hu) j (by omega)).symm)
    have hLim := (occupationRadialCarrier_tendsto x ϑ (fun _ => some w)
      (fun _ => hw) out v).comp (hScale.comp ht)
    change Tendsto (fun l => x.F.free (-(s (a l * t l))) (T.op (x.F.free (s (a l * t l)) v)))
      atTop (𝓝 (z • fockHighCountProjection x.F v)) at hLim
    rw [hProj] at hLim
    simpa only [d, dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hLim
  let η := (ε / 2) / (B + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by linarith)
  obtain ⟨G, hG, hGF, hNet⟩ := smoothPackets_finite_net hP hδ hlegs hF η hη
  have hCenters : ∀ᶠ l in atTop, ∀ v ∈ G, ‖d (a l * t l) (p.inject (2 + m) v)‖ < ε / 2 :=
    (eventually_all_finite hG).mpr fun v hv =>
      (hStrong v (hGF hv)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [ha, hCenters] with l hal hCenters
  intro u hu
  obtain ⟨v, hv, huv⟩ := hNet u hu
  have hOrdSub : Ordered (cartesian c (u - v)) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_packet_linear c (hOrd v (hGF hv)) (hOrd u hu) (-1)
  have hInject : p.inject (2 + m) (u - v) = p.inject (2 + m) u - p.inject (2 + m) v := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_inject_linear p (hOrd v (hGF hv)) (hOrd u hu) (-1)
  have hNear : ‖p.inject (2 + m) u - p.inject (2 + m) v‖ < η :=
    (hInject ▸ inject_norm_le_normSector p hOrdSub).trans_lt huv
  have hSmall : B * ‖p.inject (2 + m) u - p.inject (2 + m) v‖ ≤ ε / 2 := by
    calc
      _ ≤ B * η := mul_le_mul_of_nonneg_left hNear.le hB
      _ ≤ (B + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 2 := mul_div_cancel₀ _ (show B + 1 ≠ 0 by linarith)
  have hDifference (r : ℝ) (v v' : x.H.E) : d r (v - v') = d r v - d r v' := by
    simp only [d, map_sub, smul_sub]
    abel
  have hClose : ‖d (a l * t l) (p.inject (2 + m) u)‖ < ε := by
    rw [← sub_add_cancel (d (a l * t l) (p.inject (2 + m) u))
      (d (a l * t l) (p.inject (2 + m) v)), ← hDifference]
    have hMove := (hBound (a l * t l) (p.inject (2 + m) u - p.inject (2 + m) v)).trans hSmall
    exact (norm_add_le _ _).trans_lt
      (by linarith [hCenters v hv])
  have hWave : x.F.wave (2 + m) (p.inject (2 + m) u) =ᵐ[volume]
      cartesian c (symmetrize u) := by
    rw [fastTimed_cartesian_symmetrize]
    exact p.same (2 + m) u (hOrd u hu)
  have hOrdSymm : Ordered (cartesian c (symmetrize u)) :=
    ordered_of_ae_eq ⟨(x.F.valid _ _).1, (x.F.valid _ _).2.2⟩ hWave
  have hRescale := timedActiveRadialResidual_rescale c ϑ hw hal hn hOrdSymm (t l) z
  change normSector (cartesian c (timedActiveRadialResidual ϑ (some w) (t l) z
    (rescalePacket (a l) (symmetrize u)))) < ε
  have hNormEq : normSector (cartesian c (timedActiveRadialResidual ϑ (some w) (t l) z
      (rescalePacket (a l) (symmetrize u)))) =
      normSector (cartesian c (rescalePacket (a l)
        (timedActiveRadialResidual ϑ (some w) (a l * t l) z (symmetrize u)))) := by
    unfold normSector
    rw [Boson.sectorInner_congr hRescale hRescale]
  rw [hNormEq, ordered_rescale_norm c _ hal]
  exact (fastRadial_sector_le ϑ hw m hWave (a l * t l) z).trans_lt hClose

end QG.Scalar.Scattering
