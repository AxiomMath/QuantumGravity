import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRegular
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTests
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTimeAdd
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTimeSum

/-! The loss in the marked mode and the Fourier index is fixed
by the original expression. The decay order, screen and packet
conditions can then be chosen together. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


variable {ι : Type} {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}

open QG.Scalar.Measurements.Stations Metric

variable {T h : ℝ} {ψ : QuotientPoint → ℝ}

theorem FlightFrameWardSum.slice (hf : FlightFrameWardSum D f)
    (hU : Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h ⊆ D.U)
    (i : ι) (j : ModeIndex) (w : Label) {r : ℝ} (hr : r ∈ Icc 0 h) :
    ContinuousOn (fun t => f i j w (t,r)) (Icc 0 T) := by
  intro t ht
  exact ((hf.smooth i j w (hU (show (t,r) ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h from ⟨ht,hr⟩))).comp
    t (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt

private theorem ward_weight_tests {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K)
    (cut : StationWaveWindow 0 T h ψ)
    {g : E × QuotientPoint × Space3 → ℝ}
    (hg : ∀ x ∈ K, ∀ q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, ∀ n,
      ContDiffAt ℝ ∞ g (x,q,n)) :
    FlightFrameWardFamily T
      (fun (y : ↥(K ×ˢ Icc (0:ℝ) h ×ˢ sphere (0:Space3) 1)) t =>
        (ψ (t,y.val.2.1) : ℂ) * (g (y.val.1,(t,y.val.2.1),y.val.2.2) : ℂ)) := by
  let f : (E × ℝ × Space3) × ℝ → ℂ :=
    fun z => (g (z.1.1,(z.2,z.1.2.1),z.1.2.2) : ℂ)
  refine flight_frame_ward_tests (hK.prod (isCompact_Icc.prod (isCompact_sphere (0:Space3) 1)))
    cut (r := fun z => z.2.1) (fun _ _ => contDiffAt_snd.fst) (f := f) ?_
  intro z hz
  have hf := (hg z.1.1 hz.1.1 (z.2,z.1.2.1) ⟨hz.2,hz.1.2.1⟩ z.1.2.2).comp
    (f := fun p : (E × ℝ × Space3) × ℝ => (p.1.1,(p.2,p.1.2.1),p.1.2.2)) z
    (contDiffAt_fst.fst.prodMk ((contDiffAt_snd.prodMk contDiffAt_fst.snd.fst).prodMk
      contDiffAt_fst.snd.snd))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hf

set_option backward.isDefEq.respectTransparency false in
theorem FlightFrameWardSum.signed (hf : FlightFrameWardSum D f)
    (hT : 0 < T) (cut : StationWaveWindow 0 T h ψ) (hU : Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h ⊆ D.U) :
    ∃ l : ℕ, ∀ (d : ℕ) (packet : ι → ℝ → ℤ → Label → Label → Prop),
    (∀ (i : Option (Index × Index)) (a : Option ScalarModel.Four)
      {Α : Type} {F : Α → ℝ → ℂ}, FlightFrameWardFamily T F →
      ∃ M ≥ (0:ℝ), ∀ x : ι, ∀ r ∈ Icc (0:ℝ) h, ∀ n : Angle,
        ∀ s ≥ (0:ℝ), ∀ (k : ℤ) (w u : Label), packet x s k w u →
        ∀ y, ‖∫ t in (0:ℝ)..T,
          let Y := fun z => (flightFrameWardEntry (D.field (D.mark x) z) i a
            (D.point (D.mark x,(t,r),n.val)) : ℂ)
          F y t * (fourier k (t : AddCircle T) : ℂ) * (Y w + Complex.I * Y u)‖ ≤
            (1+|(k:ℝ)|) * (M * (s⁻¹)^d)) →
      ∃ M ≥ (0:ℝ), ∀ i j, ∀ r ∈ Icc (0:ℝ) h, ∀ s ≥ (0:ℝ),
        ∀ (k : ℤ) (w u : Label), packet i s k w u →
        ‖∫ t in (0:ℝ)..T, (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
          ((f i j w (t,r) : ℂ) + Complex.I * (f i j u (t,r) : ℂ))‖ ≤
          (1+1+(j.degree:ℝ)+|(k:ℝ)|)^l * (M * (s⁻¹)^d) := by
  induction hf with
  | zero =>
    refine ⟨0,fun _ _ _ => ⟨0,le_rfl,?_⟩⟩
    intro i j r hr s hs k w u hp
    simp
  | add hf hg ih jh =>
    obtain ⟨a,fa⟩ := ih
    obtain ⟨b,gb⟩ := jh
    refine ⟨max a b,?_⟩
    intro d packet test
    obtain ⟨A,hA,ha⟩ := fa d packet test
    obtain ⟨B,hB,hb⟩ := gb d packet test
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro i j r hr s hs k w u hp
    have hq : (1:ℝ) ≤ 1+1+(j.degree:ℝ)+|(k:ℝ)| :=
      ((le_add_of_nonneg_right zero_le_one).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _))
    exact flight_frame_ward_time_add hT cut r k (hf.slice hU i j w hr) (hf.slice hU i j u hr)
      (hg.slice hU i j w hr) (hg.slice hU i j u hr) hA hB (pow_nonneg (inv_nonneg.mpr hs) d)
      hq (ha i j r hr s hs k w u hp) (hb i j r hr s hs k w u hp)
  | @entry E _ _ K hK p hp g hg l a v A m C hC hA =>
    refine ⟨m+5,?_⟩
    intro d packet test
    have family := ward_weight_tests hK cut (g := g) (fun x hx q hq => hg x hx q (hU hq))
    obtain ⟨M,hM,est⟩ := test l a family
    have hμ : 0 ≤ solid.real univ + 9 := add_nonneg measureReal_nonneg (by norm_num)
    refine ⟨C * (solid.real univ + 9) * M,mul_nonneg (mul_nonneg hC hμ) hM,?_⟩
    intro i j r hr s hs k w u hw
    let Z (w : Label) (z : ℝ × Angle) :=
      flightFrameWardEntry (D.field (D.mark i) w) l a (D.point (D.mark i,(z.1,r),z.2.val))
    let G (z : ℝ × Angle) := g (p i j,(z.1,r),z.2.val)
    have cont : Continuous (fun z : ℝ × Angle => ((z.1,r),z.2.val)) :=
      (continuous_fst.prodMk continuous_const).prodMk (continuous_subtype_val.comp continuous_snd)
    have hZ (w : Label) : ContinuousOn (Z w) (Icc 0 T ×ˢ univ) := by
      intro z hz
      have h := D.entry (D.site i) w l a
        (hU (show (z.1,r) ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h from ⟨hz.1,hr⟩)) z.2.val
      exact (h.continuousAt.comp (f := fun z : ℝ × Angle => ((z.1,r),z.2.val)) (x := z)
        cont.continuousAt).continuousWithinAt
    have hG : ContinuousOn G (Icc 0 T ×ˢ univ) := by
      intro z hz
      have h := hg _ (hp i j) (z.1,r) (hU ⟨hz.1,hr⟩) z.2.val
      exact (h.continuousAt.comp (f := fun z : ℝ × Angle => (p i j,(z.1,r),z.2.val))
        (x := z) (continuous_const.prodMk cont).continuousAt).continuousWithinAt
    rw [mul_assoc (C * _) M]
    refine flight_frame_ward_time_sum hT cut (hZ w) (hZ u) hG j v r k (hA j) hC
      (mul_nonneg hM (pow_nonneg (inv_nonneg.mpr hs) d)) ?_
    exact fun n => est i r hr n s hs k w u hw ⟨(p i j,r,n.val),hp i j,hr,n.property⟩

end QG.Scalar.Fields
