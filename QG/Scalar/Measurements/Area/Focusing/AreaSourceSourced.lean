import QG.Scalar.Measurements.Area.Focusing.AreaSourceResolution
import QG.Scalar.Measurements.Area.Focusing.AreaSourcePhysical

/-! The area comparison on the physical source window. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.AreaSource
open scoped Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band} {Y : Profile} {S : Set Species}

/-- Every frozen source clause follows for a window and cutoff with the
stated blank-square domain on its actual readout probes. -/
theorem areaSource_sourced_of_square_domain (B : QG.Canonical.Null.FlatInverse e H I)
    (w : Field x) (A : Window I Y) (hY : smoothList Y I.range) (hS : chosen S Y)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hCut : δ₀ < min A.margin (min (A.lo-I.A) (I.B-A.hi)))
    (hBlank : ∀ L > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ j, j.type ∈ S → ∀ t ∈ Icc A.lo A.hi,
      x.o ∈ ((w.Φ (dilate L (B.test (A.probe δ t j)))).mult
        (fun v : ℝ => ((v^2 : ℝ) : ℂ))).domain) :
    Sourced w I S Y B.test := by
  refine ⟨A, δ₀, hδ₀, hCut, areaSourceLines S, fun _ _ => mem_areaSourceLines, ?_, ?_⟩
  · intro m
    obtain ⟨C,hC,hError⟩ := areaSourceResolved_error A c hY hS m
    exact ⟨C, hC, fun δ hδ J => hError δ hδ.1 J⟩
  · intro L hL δ hδ
    have hIntervals := (lt_min_iff.mp (hδ.2.trans hCut)).2
    exact areaSourceProbe_and_reads_of_square_domain B w A hY S hL hδ.1
      (lt_min_iff.mp hIntervals).1 (lt_min_iff.mp hIntervals).2 (hBlank L hL δ hδ)

/-- On the frozen smooth, chosen profile domain, the blank-square supplier
on one admissible window is exactly the remaining source condition. -/
theorem areaSource_sourced_iff_exists_square_domain (B : QG.Canonical.Null.FlatInverse e H I)
    (w : Field x) (hY : smoothList Y I.range) (hS : chosen S Y) :
    Sourced w I S Y B.test ↔
      ∃ A : Window I Y, ∃ δ₀ > (0 : ℝ), δ₀ < min A.margin (min (A.lo-I.A) (I.B-A.hi)) ∧
        ∀ L > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ j, j.type ∈ S → ∀ t ∈ Icc A.lo A.hi,
          x.o ∈ ((w.Φ (dilate L (B.test (A.probe δ t j)))).mult
            (fun v : ℝ => ((v^2 : ℝ) : ℂ))).domain := by
  constructor
  · rintro ⟨A, δ₀, hδ₀, hCut, _, _, _, hPhysical⟩
    refine ⟨A, δ₀, hδ₀, hCut, fun L hL δ hδ j hj t ht => ?_⟩
    exact (fieldLaw_fourth_iff_square_domain _ x.o).1
      (((hPhysical L hL δ hδ).1 j hj t ht).2.2.1)
  · rintro ⟨A,δ₀,hδ₀,hCut,hBlank⟩
    exact areaSource_sourced_of_square_domain B w A hY hS hδ₀ hCut hBlank

/-- The compact signal data canonically choose a physical window, together
with a common positive cutoff and every required resolution estimate. -/
theorem exists_areaSource_resolved_window (c : Constants)
    (hY : smoothList Y I.range) (hS : chosen S Y) :
    ∃ A : Window I Y, ∃ δ₀ > (0 : ℝ), δ₀ < min A.margin (min (A.lo-I.A) (I.B-A.hi)) ∧
      (∀ J j, j ∈ areaSourceLines S J ↔ j.type ∈ S ∧ j.degree ≤ J) ∧
      ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ J,
        |resolved c A δ (areaSourceLines S J) - coefficient c I Y| ≤
          C * (δ^2 + (1+(J:ℝ))^(-(m:ℤ))) := by
  obtain ⟨A⟩ := exists_areaSourceWindow hY
  obtain ⟨δ₀, hδ₀, hCut⟩ := exists_areaSource_windowCutoff A
  refine ⟨A, δ₀, hδ₀, hCut, fun _ _ => mem_areaSourceLines, fun m => ?_⟩
  obtain ⟨C,hC,hError⟩ := areaSourceResolved_error A c hY hS m
  exact ⟨C, hC, fun δ hδ J => hError δ hδ.1 J⟩


end QG.Scalar.Laboratory
