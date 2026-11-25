(** Obtain the identity for a real single substitution at grade at most one.
    Its depth-dependent code bound survives the choice of the worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticFusedIdentityLimit ArithmeticFusedOuterRootOutput
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterRootIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation ident:=ArithmeticTypedSingleSetup.identity.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation rn:=rename_term.
Local Abbreviation frm:=ArithmeticTypedSingleFrame.frame.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in field r].
Definition data H n D A u a av t B c:=And (ArithmeticTypedSingleSetup.conditions H)
 (And (ty (src H) n D A (srt a)) (And (nf (src H) n A)
 (And (ty (src H) n D u A) (And (nf (src H) n u)
 (And (fact (syntax_table (src H)) (Succ (syntax_bound (src H))) Natural [a;av]) (And (Le av one)
 (And (nf (src H) (Succ n) t) (And (ty (src H) (Succ n) (ext D A) t B)
 (And (nf (src H) (Succ n) B) (ty (src H) (Succ n) (ext D A) B (srt c))))))))))).
Lemma data_ren H n D A u a av t B c f:rename_formula f (data H n D A u a av t B c)=data
 (ArithmeticTypedSingleSetup.rename_parameters f H) (rn f n) (rn f D) (rn f A) (rn f u) (rn f a) (rn f av) (rn f t) (rn f B) (rn f c).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticTypedSingleSetup.conditions_rename,!ArithmeticTypedEnvironmentSyntax.typing_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,fact_rename;reflexivity. Qed.
Definition depth_room G H n A (m:derives G (ArithmeticTypedSingleSetup.conditions H)) (nfA:derives G (nf (src H) n A)):
 derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound (ident H))).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A] 0 nfA)|
 exact (ArithmeticTypedSingleSetup.source_normal_cover G H m)]. Defined.
Definition assemble G H n D A u a av I t B c (d:derives G (data H n D A u a av t B c))
 (id:derives G (ArithmeticIdentityReplaceSyntax.identity (ident H) n I)):
 derives G (ArithmeticFusedOuterRootOutput.input H n D A u a av I t B c).
Proof.
 unfold data in d;pose (m:=and_left _ _ _ d).
 assert (room:derives G (Le one (ArithmeticIdentityReplaceSetup.syntax_bound (ident H)))).
 { eapply transitive;[|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ (ArithmeticTypedSingleSetup.identity_model _ _ m))].
 unfold ArithmeticVariableListBounds.limit;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticExponentLaws.lower]. }
 apply and_intro;[exact m|apply and_intro;[|repeat first [field d|apply and_intro]]].
 unfold frm;repeat first [field d|exact room|exact id|apply eq_reflexivity|apply and_intro].
Defined.
Definition choose G H n D A u a av t B c X (d:derives G (data H n D A u a av t B c))
 (use:forall J f,mv G J f->forall I,derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (ArithmeticFusedOuterRootOutput.input (ArithmeticTypedSingleSetup.rename_parameters f H) (rn f n) (rn f D) (rn f A)
 (rn f u) (rn f a) (rn f av) I (rn f t) (rn f B) (rn f c))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (m:=and_left _ _ _ d). pose (id:=ident H). pose (im:=ArithmeticTypedSingleSetup.identity_model G H m).
 pose (rm:=ArithmeticIdentityReplaceSetup.original_model G id im). pose (wm:=ArithmeticIdentityReplaceSetup.source_model G id im).
 pose (cap:=ArithmeticIdentityReplaceSetup.identity_capacity G id im).
 pose (room:=depth_room G H n A m ltac:(unfold data in d;field d)).
 eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G (ArithmeticIdentityReplaceSetup.normal_bound id)
 (ArithmeticIdentityReplaceSetup.syntax_bound id) (ArithmeticIdentityReplaceSetup.syntax_bound id)
 (ArithmeticIdentityReplaceSetup.syntax_table id) (ArithmeticIdentityReplaceSetup.source_table id) n rm wm cap cap room)|].
 match goal with |-derives ?J _=>assert (move:mv G J S) by apply ArithmeticSourceModelWitnesses.under_binder end.
 pose (hs:=ArithmeticTypedSingleSetup.rename_parameters S H).
 assert (idt:derives _ (ArithmeticIdentityReplaceSyntax.identity (ident hs) (shift_term n) (Var 0))) by (eapply and_left;eapply and_right;apply here).
 pose proof (move _ d) as ds;rewrite data_ren in ds. pose (ims:=ArithmeticTypedSingleSetup.identity_model _ _ (and_left _ _ _ ds)).
 eapply (use _ S move (Var 0)).
 - eapply ArithmeticFusedIdentityLimit.identity_bound;[exact (ArithmeticIdentityReplaceSetup.original_model _ _ ims)|
   exact (ArithmeticIdentityReplaceSetup.source_model _ _ ims)| |exact idt].
   eapply transitive;[apply ArithmeticElementaryIdentityExport.limit_monotone;eapply depth_room;[exact (and_left _ _ _ ds)|unfold data in ds;field ds]|
   exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ ims)].
 - eapply assemble;[exact ds|exact idt].
Defined.
End ArithmeticFusedOuterRootIdentity.
Print Assumptions ArithmeticFusedOuterRootIdentity.choose.
