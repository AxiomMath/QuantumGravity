import QG.Scalar.Fields.Returns.Laws.ScaledHistory
import QG.Scalar.Fields.Operators.InfraredWait
import QG.Scalar.Fields.Peierls.WaitIntegralSmooth

/-! Ordinary-amplitude smoothness of small histories from the time-integrated speed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Canonical.TangentBuffer Boson
open QG.Scalar.Geometry

private theorem weight_zero (v : Amp) : xWeight 0 v = v := by
  funext k
  simp [xWeight, weightedAmp]

private theorem X_zero_iff (v : Amp) : X 0 v ↔ Amplitude v := by rw [X, weight_zero]

private theorem amplitude_ae {u v : Amp} (hu : Amplitude u) (h : u =ᵐ[volume] v) : Amplitude v := by
  refine ⟨fun i => (hu.1 i).ae_eq (h.fun_comp fun z => z i), ?_⟩
  filter_upwards [hu.2, h] with k hk he using he ▸ hk

private theorem ordinary_kick_ae (c : Constants) (a : Label) (b : ℝ) :
    toAmp c (energyData c (b • a)) =ᵐ[volume] b • amplitude c.hbar a := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hs : 0 < Real.sqrt (c.hbar * ‖k‖) := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  rw [energyData_smul]
  change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (b • (Real.sqrt (c.hbar * ‖k‖) • amplitude c.hbar a k)) =
    b • amplitude c.hbar a k
  rw [smul_comm ((Real.sqrt (c.hbar * ‖k‖))⁻¹) b, inv_smul_smul₀ hs.ne']

/-- For every fixed history the actual small-scale endpoint lies in ordinary
amplitude space, and its ordinary coordinates are smooth on one interval. -/
theorem scaled_history_ordinary_smooth {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      (∀ b ∈ U, Amplitude (toAmp c (Canonical.follow e (scaled b d)))) ∧
      ContDiffOn ℝ ∞ (fun b => coordinates 0 (toAmp c (Canonical.follow e (scaled b d)))) U := by
  induction d using List.reverseRecOn with
  | nil =>
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ _ => ?_, ?_⟩
    · have he : toAmp c (0 : Amp) = 0 := by funext k; simp [toAmp, weightedAmp]
      change Amplitude (toAmp c 0)
      rw [he]
      exact zero_amplitude
    · exact contDiffOn_const (c := coordinates 0 (toAmp c 0))
  | append_singleton d a ih =>
    obtain ⟨U, hU, hU₀, hamp, hordinary⟩ := ih
    obtain ⟨r, hr, _, hf, hzero⟩ := scaled_history_smooth e d
    let V := U ∩ Metric.ball (0 : ℝ) r
    have hV : IsOpen V := hU.inter Metric.isOpen_ball
    have hV₀ : 0 ∈ V := ⟨hU₀, Metric.mem_ball_self hr⟩
    let y (b : ℝ) := Canonical.follow e (scaled b d) + energyData c (b • a.1)
    have hk : SmoothEnergy (energyData c a.1) := Canonical.CarrierLabels.smoothLabels c a.1
    have hy : SmoothFamily y V := by
      refine ⟨fun b hb m => ?_, fun m => ?_⟩
      · exact x_add (hf.1 b hb.2 m) (energyData_smul c b a.1 ▸ x_smul b (hk m))
      · refine (((hf.2 m).mono inter_subset_right).add
          (contDiffOn_id.smul (contDiffOn_const (c := coordinates m (energyData c a.1))))).congr
          fun b hb => ?_
        change coordinates m (y b) = coordinates m (Canonical.follow e (scaled b d)) +
          b • coordinates m (energyData c a.1)
        dsimp only [y]
        rw [energyData_smul, coordinates_add (hf.1 b hb.2 m) (x_smul b (hk m)),
          coordinates_smul b (hk m)]
    have hy₀ : y 0 =ᵐ[volume] 0 := by
      simpa only [y, energyData_smul, zero_smul, add_zero] using hzero
    let δ := min e.small (e.time / (|a.2| + 1))
    have hden : 0 < |a.2| + 1 := by positivity
    have hδ : δ ∈ Ioc 0 e.small :=
      ⟨lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hden), min_le_left _ _⟩
    have htime : |a.2| ≤ e.time / δ := by
      apply (le_div_iff₀ hδ.1).mpr
      have hmul := (le_div_iff₀ hden).mp (min_le_right e.small (e.time / (|a.2| + 1)))
      nlinarith [hδ.1]
    have hx : xNorm 6 (y 0) ≤ δ := by
      have hz := xNorm_le_coordinates (hy.1 0 hV₀ 6)
      rw [Canonical.SmallBranch.coordinates_congr (hy.1 0 hV₀ 6) (x_zero 6) hy₀,
        coordinates_zero, norm_zero, mul_zero] at hz
      exact hz.trans hδ.1.le
    obtain ⟨N⟩ := familyBuffer e hV hV₀ hy hx hδ
    let W := Ioo (-N.horizon) N.horizon
    let Y (q : ℝ × ℝ) := e.flow (y q.1) q.2
    have hY (q : ℝ × ℝ) (hq : q ∈ N.domain ×ˢ W) : inBall e.radius (Y q) :=
      ((N.equation q.1 hq.1).2.2.1.2 q.2 ⟨hq.2.1.le, hq.2.2.le⟩).1
    let H (q : ℝ × ℝ) := infraredGenerator c (coordinates 2 (e.grad (Y q)))
    have hH : ContDiffOn ℝ ∞ H (N.domain ×ˢ W) :=
      (infraredGenerator c).contDiff.comp_contDiffOn
        (canonical_gradient_contDiffOn e (N.openDomain.prod isOpen_Ioo) hY (N.planes 2))
    have ht₀ : (0 : ℝ) ∈ W := N.publicTime (by simp [div_nonneg e.positive.2.2.1.le hδ.1.le])
    have ht₁ : a.2 ∈ W := N.publicTime htime
    have hI : [[0, a.2]] ⊆ W := fun _ ht =>
      ⟨(lt_min ht₀.1 ht₁.1).trans_le ht.1, ht.2.trans_lt (max_lt ht₀.2 ht₁.2)⟩
    let I (b : ℝ) := ∫ t in (0 : ℝ)..a.2, H (b,t)
    let F (b : ℝ) := coordinates 0 (toAmp c (Canonical.follow e (scaled b d))) +
      b • coordinates 0 (amplitude c.hbar a.1) + I b
    have hF : ContDiffOn ℝ ∞ F N.domain :=
      (((hordinary.mono (N.contained.trans inter_subset_left)).add
        (contDiffOn_id.smul contDiffOn_const)).add (smooth_wait_integral N.openDomain isOpen_Ioo hI hH))
    have hfollow (b : ℝ) : Canonical.follow e (scaled b (d ++ [a])) = Y (b,a.2) := by
      simpa only [scaled, List.map_append, List.map_cons, List.map_nil, y, Y] using
        (followAppendWait e (scaled b d) (b • a.1, a.2) 0)
    have hlabel := amplitude_valid c.quantum a.1
    have hresult (b : ℝ) (hb : b ∈ N.domain) :
        Amplitude (toAmp c (Y (b,a.2))) ∧ coordinates 0 (toAmp c (Y (b,a.2))) = F b := by
      have hsol := (N.equation b hb).2.2.1
      have hpre := hamp b (N.contained hb).1
      have hlabel' : Amplitude (b • amplitude c.hbar a.1) :=
        (X_zero_iff _).mp (x_smul b ((X_zero_iff _).mpr hlabel))
      have hk' := ordinary_kick_ae c a.1 b
      have hstart : toAmp c (Y (b,0)) =ᵐ[volume]
          toAmp c (Canonical.follow e (scaled b d)) + b • amplitude c.hbar a.1 := by
        filter_upwards [hsol.1, hk'] with k hk₀ hk₁
        unfold toAmp weightedAmp
        change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • Y (b,0) k = _
        rw [show Y (b,0) k = y b k from hk₀]
        change (Real.sqrt (c.hbar * ‖k‖))⁻¹ •
          ((Canonical.follow e (scaled b d)) k + energyData c (b • a.1) k) = _
        rw [smul_add]
        exact congrArg ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • (Canonical.follow e (scaled b d)) k + ·) hk₁
      have hsum := amplitude_add hpre hlabel'
      have h₀ := amplitude_ae hsum hstart.symm
      obtain ⟨hinc, hincEq⟩ := ordinary_increment_of_solved_wait e hsol
        ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩
      have he : toAmp c (Y (b,a.2)) = toAmp c (Y (b,0)) + toAmp c (Y (b,a.2) - Y (b,0)) := by
        funext k
        simp only [toAmp, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub]
        abel
      have hcoords₀ := Canonical.SmallBranch.coordinates_congr ((X_zero_iff _).mpr h₀)
        ((X_zero_iff _).mpr hsum) hstart
      rw [he]
      refine ⟨amplitude_add h₀ hinc, ?_⟩
      rw [coordinates_add ((X_zero_iff _).mpr h₀) ((X_zero_iff _).mpr hinc), hcoords₀,
        coordinates_add ((X_zero_iff _).mpr hpre) ((X_zero_iff _).mpr hlabel'),
        coordinates_smul b ((X_zero_iff _).mpr hlabel), hincEq]
    exact ⟨N.domain, N.openDomain, N.centre, fun b hb => (hfollow b).symm ▸ (hresult b hb).1,
      hF.congr fun b hb => (hfollow b).symm ▸ (hresult b hb).2⟩

end QG.Scalar.Fields
