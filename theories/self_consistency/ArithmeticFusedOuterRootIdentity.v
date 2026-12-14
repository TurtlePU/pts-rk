(** Obtain the identity for a real single substitution at grade at most one.
    Its depth-dependent code bound survives the choice of the worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticFusedIdentityLimit ArithmeticFusedOuterRootOutput
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses ArithmeticSourceBinderOffsets.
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
Local Abbreviation argument:=ArithmeticSourceBinderOffsets.input.
Local Ltac entry H:=first [field H|let x:=constr:(and_left _ _ _ H) in field x|let r:=constr:(and_right _ _ _ H) in entry r].
Definition frame_at G H n D A u a av I (m:derives G (ArithmeticTypedSingleSetup.conditions H))
 (arg:derives G (argument (src H) n D u A a av))(small:derives G (Le av one))
 (id:derives G (ArithmeticIdentityReplaceSyntax.identity (ident H) n I)):derives G (frm H one n D A u a av I).
Proof.
 assert (room:derives G (Le one (ArithmeticIdentityReplaceSetup.syntax_bound (ident H)))).
 { eapply transitive;[|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ (ArithmeticTypedSingleSetup.identity_model _ _ m))].
 unfold ArithmeticVariableListBounds.limit;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticExponentLaws.lower]. }
 unfold frm;repeat first [entry arg|exact small|exact room|exact id|apply eq_reflexivity|apply and_intro].
Defined.
Definition assemble G H n D A u a av I t B c (d:derives G (data H n D A u a av t B c))
 (id:derives G (ArithmeticIdentityReplaceSyntax.identity (ident H) n I)):
 derives G (ArithmeticFusedOuterRootOutput.input H n D A u a av I t B c).
Proof.
 unfold data in d;apply and_intro;[field d|apply and_intro;[|repeat first [field d|apply and_intro]]].
 eapply frame_at;[field d|repeat first [field d|apply and_intro]|field d|exact id].
Defined.
Definition choose_identity G H n A X (m:derives G (ArithmeticTypedSingleSetup.conditions H)) (normal:derives G (nf (src H) n A))
 (use:forall J f,mv G J f->forall I,derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (ArithmeticIdentityReplaceSyntax.identity (ident (ArithmeticTypedSingleSetup.rename_parameters f H)) (rn f n) I)->derives J (rename_formula f X)):
 derives G X.
Proof.
 pose (id:=ident H). pose (im:=ArithmeticTypedSingleSetup.identity_model G H m).
 pose (rm:=ArithmeticIdentityReplaceSetup.original_model G id im). pose (wm:=ArithmeticIdentityReplaceSetup.source_model G id im).
 pose (cap:=ArithmeticIdentityReplaceSetup.identity_capacity G id im).
 pose (room:=depth_room G H n A m normal).
 eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G (ArithmeticIdentityReplaceSetup.normal_bound id)
 (ArithmeticIdentityReplaceSetup.syntax_bound id) (ArithmeticIdentityReplaceSetup.syntax_bound id)
 (ArithmeticIdentityReplaceSetup.syntax_table id) (ArithmeticIdentityReplaceSetup.source_table id) n rm wm cap cap room)|].
 match goal with |-derives ?J _=>assert (move:mv G J S) by apply ArithmeticSourceModelWitnesses.under_binder end.
 pose (hs:=ArithmeticTypedSingleSetup.rename_parameters S H).
 assert (idt:derives _ (ArithmeticIdentityReplaceSyntax.identity (ident hs) (shift_term n) (Var 0))) by (eapply and_left;eapply and_right;apply here).
 pose proof (move _ m) as ms;rewrite ArithmeticTypedSingleSetup.conditions_rename in ms. pose (ims:=ArithmeticTypedSingleSetup.identity_model _ _ ms).
 pose proof (move _ normal) as ns;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ns.
 eapply (use _ S move (Var 0)).
 - eapply ArithmeticFusedIdentityLimit.identity_bound;[exact (ArithmeticIdentityReplaceSetup.original_model _ _ ims)|
   exact (ArithmeticIdentityReplaceSetup.source_model _ _ ims)| |exact idt].
   eapply transitive;[apply ArithmeticElementaryIdentityExport.limit_monotone;eapply depth_room;[exact ms|exact ns]|
   exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ ims)].
 - exact idt.
Defined.
Definition choose G H n D A u a av t B c X (d:derives G (data H n D A u a av t B c))
 (use:forall J f,mv G J f->forall I,derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (ArithmeticFusedOuterRootOutput.input (ArithmeticTypedSingleSetup.rename_parameters f H) (rn f n) (rn f D) (rn f A)
 (rn f u) (rn f a) (rn f av) I (rn f t) (rn f B) (rn f c))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (choose_identity G H n A);[unfold data in d;field d|unfold data in d;field d|].
 intros J f move I paid id;pose proof (move _ d) as ds;rewrite data_ren in ds.
 eapply (use J f move I);[exact paid|eapply assemble;[exact ds|exact id]].
Defined.
End ArithmeticFusedOuterRootIdentity.
Print Assumptions ArithmeticFusedOuterRootIdentity.choose.
