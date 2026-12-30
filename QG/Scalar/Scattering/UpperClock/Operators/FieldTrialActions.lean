import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialWord
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialStage
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesian

/-! The same Cartesian action gives both ordered stages, for every
chosen Taylor polynomial and every bounded measurable Gram weight. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

theorem fieldTrialStages {c : Constants} (x : Realized c) (out : Bool) :
    FieldTrialWickStageAction x out ∧ FieldTrialGramStageAction x out := by
  have hCartesian : FieldCartesianSeriesAction x out := by
    intro V hV m n R C K hR hmK hC hK r L hr hL f hf
    exact fieldTrialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f hf out
  constructor
  · intro F j hj a ha q r hq hr L hL β ps
    exact fieldAction_trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps hCartesian
  · intro F j hj a ha q r hq hr L hL w W hw hwC
    exact fieldAction_trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC hCartesian

end QG.Scalar.Scattering
