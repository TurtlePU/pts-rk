{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalCodes where
open import NominalModelCodes using (CodeLaws)
import NominalCodeConstruction as Build
import NativeReindexingCodes as Action
import NativeNominalModel as Native
import NativeProjectionLeaves as Leaves
import NominalSubstitutionImages as Images
import NativeSubstitutionImages as Substitution

-- All operations are original native operations. Raw action soundness and
-- variable images are proved at general inputs before specialization.
projections : Build.Projections Native.native
projections = record
  { universe-code = Leaves.universe-code
  ; Pi-code = Leaves.Pi-code
  ; El-code = Leaves.El-code
  ; q-code = Leaves.q-code
  ; wk-images = Leaves.wk-images
  ; lift-wk-images = Images.Laws.lift-wk-images Native.native Substitution.native Leaves.q-code Leaves.wk-images
  ; return-q-images = Images.Laws.return-q-images Native.native Substitution.native Leaves.q-code Leaves.wk-images
  }

native : CodeLaws Native.native
native = Build.construct Native.native Action.native projections
