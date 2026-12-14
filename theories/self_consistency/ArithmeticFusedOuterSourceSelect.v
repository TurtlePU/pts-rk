(** The two selected source rules use the same singleton, identity bound and
    physical table choice. A neutral function needs only its codomain checked. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticSourceBinderOffsets ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticIdentityReplaceSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax
 ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterRootNames ArithmeticFusedOuterRootSelect ArithmeticFusedOuterRootOutput
 ArithmeticFusedOuterSourceSortedRoot ArithmeticFusedOuterApplicationFamily ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedIdentityLimit ArithmeticFusedFutureFrameEntries ArithmeticSingleModelSelection ArithmeticTypedSingleModelLimits.
Module ArithmeticFusedOuterSourceSelect.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation one:=(Succ Zero).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source. Local Abbreviation hs:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation frm:=ArithmeticTypedSingleFrame.frame. Local Abbreviation selected:=ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation phys:=ArithmeticFusedOuterRootNames.physical_root. Local Abbreviation price:=ArithmeticFusedOuterRootSelect.priced.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition work (both:bool) P n D A t B c:=And (sorted P (Succ n)(ext D A)B c)
 (if both then And (nf P (Succ n)t)(ty P (Succ n)(ext D A)t B) else Eq Zero Zero).
Lemma work_ren both P n D A t B c f:rename_formula f (work both P n D A t B c)=
 work both (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)(rn f B)(rn f c).
Proof. destruct both;unfold work;cbn [rename_formula];rewrite ArithmeticOuterCodomainVariable.sorted_ren;
 try rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.typing_rename;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition output (both:bool) s n D E t B c:=if both then ArithmeticFusedOuterRootOutput.output s n D E t B c else
 ArithmeticFusedOuterSourceSortedRoot.output s n D E B c.
Definition consumes both G H n D A u I e t B c X:=forall J f,mv G J f->forall W maps tables R N q U Z,
 let E:=ext (rn f I)(rn f u) in let s:=phys (single f H)(rn f n)(rn f D)(rn f A) E (rn f e) W maps tables R N q U Z in
 price s->derives J (selected s)->derives J (output both s (rn f n)(rn f D) E (rn f t)(rn f B)(rn f c))->derives J (rename_formula f X).
Definition at_identity (method:ArithmeticFusedOuterApplicationFamily.physical) both G H n D A u a av I e t B c X
 (m:derives G (hs H))(frame:derives G (frm H one n D A u a av I))(rows:derives G (work both (src H)n D A t B c))
 (use:consumes both G H n D A u I e t B c X):derives G X.
Proof.
 apply (ArithmeticFusedOuterRootSelect.choose_tables G H n D A u I e X);intros J f move W maps tables R N q U Z E s priced paid.
 pose proof (move _ m) as ms;rewrite ArithmeticTypedSingleSetup.conditions_rename in ms.
 pose proof (move _ frame) as fs;rewrite ArithmeticTypedSingleFrame.frame_rename in fs.
 pose proof (move _ rows) as rs;rewrite work_ren in rs.
 apply (use J f move W maps tables R N q U Z priced paid);destruct both;unfold output.
 - eapply ArithmeticFusedOuterRootOutput.compute;[exact method| |exact paid].
   unfold ArithmeticFusedOuterRootOutput.input;pose (classrows:=and_left _ _ _ rs).
   repeat first [exact ms|exact fs|field rs|field classrows|apply and_intro].
 - eapply ArithmeticFusedOuterSourceSortedRoot.compute;[exact method| |exact paid].
   unfold ArithmeticFusedOuterSourceSortedRoot.input;repeat first [exact ms|exact fs|field rs|apply and_intro].
Defined.
Definition choose_frame G H n D A u a av X (m:derives G (hs H))
 (source:derives G (arg (src H)n D u A a av))(small:derives G (Le av one))
 (use:forall J f,mv G J f->forall I,derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (frm (single f H) one (rn f n)(rn f D)(rn f A)(rn f u)(rn f a)(rn f av) I)->derives J (rename_formula f X)):
 derives G X.
Proof.
 eapply (ArithmeticFusedOuterRootIdentity.choose_identity G H n A);[exact m|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ source)))|].
 intros J f move I bound identity;apply (use J f move I bound).
 pose proof (move _ m) as ms;rewrite ArithmeticTypedSingleSetup.conditions_rename in ms.
 pose proof (move _ source) as ds;rewrite ArithmeticSourceBinderOffsets.input_ren in ds.
 eapply ArithmeticFusedOuterRootIdentity.frame_at;[exact ms|exact ds|exact (move _ small)|exact identity].
Defined.
Definition identity_case both G H n D A u e t B c X:=forall J f,mv G J f->forall I,
 derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (ArithmeticIdentityReplaceSyntax.identity (ArithmeticTypedSingleSetup.identity (single f H))(rn f n) I)->
 consumes both J (single f H)(rn f n)(rn f D)(rn f A)(rn f u) I (rn f e)(rn f t)(rn f B)(rn f c)(rename_formula f X).
Definition at_model (method:ArithmeticFusedOuterApplicationFamily.physical) both G H n D A u a av e t B c X
 (m:derives G (hs H))(source:derives G (arg (src H)n D u A a av))(small:derives G (Le av one))
 (rows:derives G (work both (src H)n D A t B c))(use:identity_case both G H n D A u e t B c X):derives G X.
Proof.
 eapply (choose_frame G H n D A u a av X m source small);intros J f move I pay fr.
 pose proof (move _ m) as ms;rewrite ArithmeticTypedSingleSetup.conditions_rename in ms.
 pose proof (move _ rows) as rs;rewrite work_ren in rs.
 eapply at_identity;[exact method|exact ms|exact fr|exact rs|exact (use J f move I pay (ArithmeticTypedSingleFrame.identity_value _ _ _ _ _ _ _ _ _ _ fr))].
Defined.
Definition root_case both G P n D A u e t B c X:=forall J f R V IR IV IT IU IA tags,mv G J f->
 let H:=ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA tags in
 derives J (hs H)->identity_case both J H (rn f n)(rn f D)(rn f A)(rn f u)(rn f e)(rn f t)(rn f B)(rn f c)(rename_formula f X).
Definition run (method:ArithmeticFusedOuterApplicationFamily.physical) both G P n D A u a av e t B c X
 (m:derives G (conditions P))(source:derives G (arg P n D u A a av))(small:derives G (Le av one))
 (rows:derives G (work both P n D A t B c))(use:root_case both G P n D A u e t B c X):derives G X.
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P X m);intros J f R V IR IV IT IU IA tags move hs0.
 pose proof (move _ source) as arg0;rewrite ArithmeticSourceBinderOffsets.input_ren in arg0.
 pose proof (move _ rows) as work0;rewrite work_ren in work0.
 eapply at_model;[exact method|exact hs0|exact arg0|exact (move _ small)|exact work0|exact (use J f R V IR IV IT IU IA tags move hs0)].
Defined.
End ArithmeticFusedOuterSourceSelect.
Print Assumptions ArithmeticFusedOuterSourceSelect.at_identity.
Print Assumptions ArithmeticFusedOuterSourceSelect.choose_frame.
Print Assumptions ArithmeticFusedOuterSourceSelect.run.
