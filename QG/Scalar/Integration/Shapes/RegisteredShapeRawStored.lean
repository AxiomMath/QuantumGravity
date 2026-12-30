import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredFrame

/-! The original stored angular frame at explicit ports before registration. -/

noncomputable section

open Filter MeasureTheory Set QG.Canonical QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.BH hiding count
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalInstalledStoredFrame (mass_pos)
open QG.Scalar.Microscopic.StoredPartnerColumns (count)
open QG.Scalar.Microscopic.StoredAngularUniformOpening (width)
open QG.Scalar.Microscopic.StoredAngularUniformCut (UniformEnvelope fixedWeights_smooth makeEnvelope)
open QG.Scalar.Binding (vacancyScalarSector)
open private usedWord_encode from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransmissionRapid
open private center_mem_partnerPort from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend
open private width_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {m τ C : ℝ}

/-- The occupied word pays for both angular lines. -/
private theorem original_price_two_ports (P : PartnerPorts.Data x H F d D) :
    2 * (PartnerPorts.bandScale s / P.C) ≤ d.partner := by
  obtain ⟨ν, hν⟩ := P.usedNonempty
  obtain ⟨j, α, hα, σ, henc⟩ := usedWord_encode P hν
  obtain ⟨l, _, i₀, i₁, hαread⟩ := P.angleSupport j.1 α hα
  let L := P.layout
  have hl (q : Fin 2) : L.angularLines q ∈ P.lines := by
    apply P.layoutLines j.2
    unfold PartnerPorts.Layout.lineList
    simp only [List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))
  have hport (q : Fin 2) : PartnerPorts.bandScale s / P.C ≤ mass s (L.angularLines q) :=
    (P.bands _ (hl q) (center_mem_partnerPort (d := d) _)).1
  have hindex : L.angularLines 0 + L.angularLines 1 ≤ index ν := by
    rw [← henc, PartnerPorts.Layout.encode, hαread]
    simp only [QG.Scalar.Microscopic.index_add]
    have hs (z : Bin) : index (Finsupp.single z 1) = z.2 := by
      simp only [index, Finsupp.sum_single_index, mul_zero, mul_one]
    simp only [hs, L]
    omega
  rw [← P.price ν hν]
  have hmass := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hindex) P.spacingPositive.le
  simp only [IdleLaw.mass, Nat.cast_add, add_mul] at hmass hport ⊢
  linarith [hport 0, hport 1]

private theorem collar (P : PartnerPorts.Data x H F d D)
    (hports : 7 * P.C < C) (hdesign : d.C < C) (odd : Bool) :
    Icc (d.partner / count odd / 2) (2 * (d.partner / count odd)) ⊆
      BodyPlacement.partnerBand s C := by
  let N : ℝ := count odd
  let e : ℝ := d.partner
  let h : ℝ := PartnerPorts.bandScale s
  have hN : 0 < N := by cases odd <;> norm_num [N, count]
  have hN₂ : 2 ≤ N := by cases odd <;> norm_num [N, count]
  have hN₇ : N ≤ 7 := by cases odd <;> norm_num [N, count]
  have hp : 0 < P.C := zero_lt_one.trans P.large
  have hh : 0 < h := by unfold h PartnerPorts.bandScale r; positivity
  have he : 0 < e := d.allowed.2.2.2.2.2.2.2.2.1
  have hu : e ≤ d.C * h := d.allowed.2.2.2.2.2.2.2.2.2
  have hl : 2 * (h / P.C) ≤ e := original_price_two_ports P
  have hNp : N * P.C ≤ C :=
    (mul_le_mul_of_nonneg_right hN₇ hp.le).trans hports.le
  have hlo : h / C ≤ e / N / 2 := by
    calc
      h / C ≤ h / (N * P.C) := div_le_div_of_nonneg_left hh.le (mul_pos hN hp) hNp
      _ = (2 * (h / P.C)) / N / 2 := by field_simp
      _ ≤ e / N / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl hN.le) (by norm_num)
  have hhi : 2 * (e / N) ≤ C * h := by
    calc
      2 * (e / N) = e * (2 / N) := by ring
      _ ≤ e := mul_le_of_le_one_right he.le ((div_le_iff₀ hN).mpr (by simpa using hN₂))
      _ ≤ d.C * h := hu
      _ ≤ C * h := mul_le_mul_of_nonneg_right hdesign.le hh.le
  exact fun _ hv => ⟨hlo.trans hv.1, hv.2.trans hhi⟩

/-- The normalized six- or seven-leg envelope from the original port margins. -/
def rawStoredEnvelope (P : PartnerPorts.Data x H F d D)
    (hports : 7 * P.C < C) (hdesign : d.C < C) (hm : 0 < m) (odd : Bool) :
    UniformEnvelope c s d.partner m τ C odd := by
  have he : 0 < d.partner := d.allowed.2.2.2.2.2.2.2.2.1
  have hC : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.large)).trans hports
  refine makeEnvelope he (width_pos (τ := τ) he hm hC odd) (min_le_left _ _)
    (collar P hports hdesign odd) ?_
  have h := min_le_right (d.partner / (64 * count odd)) (C * m ^ (-1 + τ) / 4)
  have hb := mul_nonneg hC.le (Real.rpow_nonneg hm.le (-1 + τ))
  unfold width
  linarith

/-- The entire envelope agrees with the one chosen at an installed opening. -/
theorem rawStoredEnvelope_eq_installed {w : Field x} {f : Factors x} {J : ℝ}
    {B : QG.Canonical.BH.System w f J F} (O : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7 * O.ports.C < C) (hdesign : O.d.C < C) (hm : 0 < m) (odd : Bool) :
    rawStoredEnvelope (τ := τ) O.ports hports hdesign hm odd =
      QG.Scalar.Microscopic.StoredAngularEnvelopeJets.envelope (τ := τ) O hports hdesign hm odd :=
  rfl

/-- The full Haar frame has its original literal scalar wave at every high level. -/
theorem exists_raw_stored (D : PartnerFrame.Data s μ) (P : PartnerPorts.Data x H F d D)
    (hμ : uniformFrames μ) (hports : 7 * P.C < C) (hdesign : d.C < C) :
    ∃ col : HighLevel s → D.Index → x.H.E,
      (∀ i, PartnerFrame.Carries D x (col i)) ∧
      ∀ i a, BodyPlacement.Partner x s d.partner (mass s i.1) τ C (col i a) ∧
        BodyPlacement.Supported x (col i a) (fun n _ _ => n = PartnerBody.scalarCount a) ∧
        x.F.wave (count a.2.2) (col i a) =ᵐ[volume]
          vacancyScalarSector (QG.Scalar.Microscopic.StoredAngularProfiles.wave D
            (rawStoredEnvelope (τ := τ) P hports hdesign (mass_pos i) a.2.2).envelope (a.1, a.2.1)) := by
  let U (i : HighLevel s) (odd : Bool) :=
    (rawStoredEnvelope (τ := τ) P hports hdesign (mass_pos i) odd).envelope
  have h (i : HighLevel s) := QG.Scalar.Microscopic.StoredAngularFock.install x D (U i) fixedWeights_smooth hμ
  choose col hCarry hCol using h
  refine ⟨col, hCarry, fun i a => ⟨(hCol i a).1, ?_, (hCol i a).2⟩⟩
  let G := QG.Scalar.Microscopic.StoredAngularProfiles.profile D (U i a.2.2) (fixedWeights_smooth a.2.2)
    hμ (a.1, a.2.1)
  have hOff := QG.Scalar.Microscopic.PhysicalHighBodyFactorTails.stored_single_sector x G (hCol i a).1.1 (hCol i a).2
  intro n
  by_cases hn : n = count a.2.2
  · exact Eventually.of_forall fun _ _ _ => hn
  · filter_upwards [hOff n hn] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
