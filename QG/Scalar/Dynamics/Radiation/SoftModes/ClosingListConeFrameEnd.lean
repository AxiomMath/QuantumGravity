import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListConeFrameAgree
import QG.Geometry.Constraints.EnergyCone

/-! The strong cone coframe inherits the end estimates on weighted labels. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Agreement of the square roots transfers the weighted end frame to strong data. -/
theorem cone_frame_end {c : Constants} (A : ConeFrame c) :
    ∀ᶠ b : FieldInput × FreeData 5 in 𝓝 0, ∀ z : Label, includeLabel 5 z = b.2 →
      coneMetric c b.1 = metric c z (einsteinSolve c z) →
      FrameAtEnd (metric c z (einsteinSolve c z)) (A.F b.1) (A.e b.1) (piTensor c z (einsteinSolve c z)) := by
  let S := einsteinGerm c 5
  let m := fun Z => (readData Z).metric c (readPotential (S.solve Z))
  let P := fun Z => (readData Z).momentum c (readPotential (S.solve Z))
  have hmGerm : MetricGerm 5 m := S.bounds.metric c
  have hPGerm : ∀ i j, SobGerm 6 1 false (fun y x => P y x i j) := S.bounds.momentum c
  obtain ⟨F, e, hF, he, hFrames⟩ := hmGerm.frames
  have hFst : Tendsto (Prod.fst : FieldInput × FreeData 5 → FieldInput) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have hSnd : Tendsto (Prod.snd : FieldInput × FreeData 5 → FreeData 5) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  filter_upwards [hSnd.eventually (frame_near hmGerm hF he hPGerm), hSnd.eventually hFrames,
    cone_frame_agree A hF, hFst.eventually A.square] with b hEnd hFrame hAgree hSquare z hz hMetric
  have hm : m b.2 = metric c z (einsteinSolve c z) := by
    dsimp only [m]
    rw [← hz, readData_include]
    rfl
  have hP : P b.2 = piTensor c z (einsteinSolve c z) := by
    dsimp only [P]
    rw [← hz, readData_include]
    rfl
  rw [hm, hP] at hEnd
  rw [hm] at hFrame
  obtain ⟨hSymm, hOrtho⟩ := hFrame (fun x => Matrix.ext fun i j => metric_symmetric c z _ x j i)
  have hCoframe : A.F b.1 = F b.2 := by
    apply hAgree
    intro x
    have hWeighted := hOrtho.square x
    rw [(hSymm x).eq] at hWeighted
    exact (hSquare x).trans ((congrFun hMetric x).trans hWeighted.symm)
  have hInverse : A.e b.1 = e b.2 := by
    funext x
    change (A.F b.1 x)⁻¹ = e b.2 x
    rw [hCoframe]
    exact Matrix.inv_eq_right_inv (hOrtho.left x)
  rw [hCoframe, hInverse]
  exact hEnd hSymm hOrtho

end QG.Scalar.Dynamics.Radiation
