(** Recover the actual physical scene on each of the sixteen universally
    quantified coordinates of the weighted family. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderFamily ArithmeticFusedFutureBinderReadback ArithmeticFusedFutureBinderInputs ArithmeticFusedOuterBinderSource
 ArithmeticFusedOuterBinderInputs ArithmeticFusedIndexedMemoryFamily ArithmeticFusedCapturedNumerics.
Module ArithmeticFusedOuterBinderFamily.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Local Abbreviation rn:=rename_term.
Local Abbreviation v0:=ArithmeticFusedFutureBinderFamily.source_parameters.
Local Abbreviation raw:=ArithmeticFusedOuterBinderSource.raw.
Local Abbreviation fam:=ArithmeticFusedOuterBinderInputs.family.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation config:=ArithmeticFusedFutureFamilySetup.configured.
Local Abbreviation cl:=ArithmeticFusedFutureBinderReadback.classifier.
Definition spec G O s k0 n0 w e Z g k C lam p A d (M:config G s k0 n0 w e Z)
 (bo:derives G (Le (normal_bound O) (x0 s))) (bg:derives G (Le g (x0 s)))
 (rr:derives G (ArithmeticFusedFutureBinderFamily.read s k0 n0 e k C p A d))
 (hs:forall i,derives G (raw O s (v0 k0 n0 e k C) w Z g lam p A i)):
 derives G (ArithmeticFusedIndexedMemoryFamily.spec (fam O s (v0 k0 n0 e k C) w Z g) k C (subject lam p) (cl lam p A)).
Proof.
 apply ArithmeticFusedIndexedMemoryFamily.introduce;intros J f mv a bs state nf.
 rewrite ArithmeticFusedOuterBinderInputs.family_ren in state,nf|-*.
 rewrite subject_ren in nf|-*;rewrite ArithmeticFusedFutureBinderReadback.classifier_ren.
 pose (s':=move_setup f s);pose (q:=ArithmeticFusedFutureFamilyInstance.at_setup s' a).
 pose (v':=ArithmeticFusedFutureFamilyInstance.at_frame (rn f k0) (rn f n0) (rn f e) a (rn f k) (rn f C)).
 eapply (ArithmeticFusedOuterBinderSource.within J (rename_parameters f O) q v' (rn f w) (rn f Z) (rn f g) lam (pmap f p) (rn f A) (rn f d)).
 - exact (ArithmeticFusedFutureFamilySetup.at_frame J s' _ _ _ _ _ a _ _
   (ArithmeticFusedFutureFamilySetup.transport G J f s k0 n0 w e Z mv M) bs (and_left _ _ _ (and_left _ _ _ state))).
 - pose proof (mv _ bo) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in h;exact h.
 - pose proof (mv _ bg) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in h;exact h.
 - exact (and_right _ _ _ (and_left _ _ _ state)).
 - exact (and_right _ _ _ state).
 - exact nf.
 - pose proof (mv _ rr) as h;rewrite ArithmeticFusedFutureBinderFamily.read_ren in h;exact h.
 - intros i;pose proof (mv _ (hs i)) as h;rewrite ArithmeticFusedOuterBinderSource.raw_ren in h;destruct i;exact h.
Defined.
End ArithmeticFusedOuterBinderFamily.
Print Assumptions ArithmeticFusedOuterBinderFamily.spec.
