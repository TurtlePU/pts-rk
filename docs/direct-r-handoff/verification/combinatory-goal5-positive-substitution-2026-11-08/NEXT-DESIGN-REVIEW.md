# Independent review of common-stage successful histories

Read-only assessment by observation_route. Reviewed NEXT-DESIGN.md SHA
`77bfc0cf373456fb9906d1dc3cab8f01166e05655c47683b14f5a836f7834631` against actual `app_with`, `subN_with/subA_with/subW_with`,
PartialSoundness, GP4 and the stage-zero endpoint/validity consumers. No source
edit or compiler run. The design remains unimplemented and unchecked.

**Conclusion:** plausible conditional safety design; no rank or Boolean-coherence
blocker identified. The application realization premise needs the clarification
now included by parent: independent function/argument checking traces (or
acceptance) for application, and replacement checking trace for substitution.

## Separate endpoint folds

- Source checking: HN/HA/HM/HW use their source endpoints. AP lambda uses HN's
  body source at true plus the local annotation trace, giving the literal
  `And alpha true`. AP expansion combines local W with recursive AP function
  source. The new selected-head callback reconstructs its old atomic source
  from HM/HN children and ignores AP for this fold.
- Output checking: HN/HA/HM/HW use target endpoints. The callback uses AP's
  normal output directly. AP lambda combines independent annotation/argument
  traces into WBeta, then recursive HN output into NExpand. AP expansion
  combines local WFunction with recursive AP output. No output checking field
  or simultaneous pair of opened U4 predicates is needed.
- Argument checking: AP uses its local independent argument trace in all three
  clauses; the four substitution motives can be an inhabited U4 family.
- Raw substitution: AP can again have an inhabited U4 motive. Its certificate
  changes while its subject remains literal application of the two substituted
  children. Independent W beta-square guards remain necessary.

## Flat package and literal truth maps

APPack shares one `Q:Bool->U2`. Its three Q-values and the truth map have
sort 2; the continuation has sort 3; the package has sort 4. Guard projections
select a Q-value after opening Q; map projection uses the existing inhabited
constant Unit2. Full eliminator types will have the additional package binder
rank, as GP4 does. Whole graph/constructor ranks still require checking the
actual fields; this calculation is not a new checked theorem.

The three guards are genuinely useful: canonicality of `And alpha beta`
alone does not supply canonicality of each component. Lambda's map decomposes
`Holds(And(And alpha true) beta)`, obtains alpha/beta truth, applies HN's
beta-to-epsilon map, and rebuilds `And(And alpha beta) epsilon`. Expansion
decomposes `And(And omega alpha) beta`, applies AP's alpha-and-beta-to-epsilon
map, and rebuilds `And omega epsilon`. Every required component guard comes
from local checking traces or APPack/GP projections. No Boolean eta or equality
between independent checking witnesses is used. The callback composes the
children's common-source GP conjunction with AP's map; the AP input answers
must remain literally the child answer indices.

## Required boundary

On paper, `apply_at 1` with function `U0`, certificate `NAtomic AVar`, argument
`U0`, and argument certificate `NAtomic ASort` returns an application certificate
immediately. Yet the current trace grammar has no atomic checking trace for
`U0` against `AVar`. This illustrates why raw application success alone cannot
supply the proposed checked AP history; it is not a new compiled regression.

Before all-stage standard realization, prove the structural generalization
that successful subN/subA/subW with *any* application callback implies true
source checking. No callback safety, replacement acceptance or target premise
is needed for that source-only fact. Then maintain canonical point answers in
external realizations, using literal Boolean computation where needed.
Stage erasure is for successful safety only. Failure, reverse stage assignment,
all-stage native history production, runtime/resource bounds and original
internal admission remain distinct obligations.
