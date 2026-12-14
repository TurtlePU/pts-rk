(** For either annotated binder, read both child copies from the physical
    parent copy, with the actual shifted argument shared by its body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticSubstitutionNodeView ArithmeticRankedRedexProgram ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceBinderAction ArithmeticSelectedStampViews ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyBinderParts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation sub0:=ArithmeticOccurrenceCopyDescent.subterm. Local Abbreviation label:=ArithmeticOccurrenceCopyDescent.sublabel.
Local Abbreviation images:=ArithmeticOccurrenceBinderAction.images. Local Abbreviation shifted:=ArithmeticOccurrenceBinderAction.raised.
Definition stamps G p k u A t l r j i bit v o b c(M:derives G(models p))
 (L:derives G(label p k u(binary(tag bit)A t)(bind j i l r)(bind v o b c))):
 derives G(And(Eq j v)(And(Eq i o)(And(label p k u A l b)(label p(Succ k)u t r c)))).
Proof.
 eapply (ArithmeticStampCopyViews.binder G(p 2)(p 3)(p 0)(p 1)u k A t l r j i bit(bind v o b c));[eapply and_right;exact M|exact L|].
 intros K f a z mv eq left right;unfold bind in eq;rewrite !ArithmeticCallSyntax.pair_rename in eq.
 pose (head:=ArithmeticPairDeductions.first _ _ _ _ _ eq);pose (children:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 unfold label;cbn [rename_formula rename_term];rewrite !ArithmeticStampCopyProgram.copied_rename.
 apply and_intro;[apply symmetry;eapply ArithmeticPairDeductions.first;exact head|apply and_intro;[apply symmetry;eapply ArithmeticPairDeductions.second;exact head|]].
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact left]|eapply ArithmeticFactTransport.transport;[|exact right]];
 repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;first[eapply ArithmeticPairDeductions.first;exact children|eapply ArithmeticPairDeductions.second;exact children]].
Defined.
Theorem children G p k x u A t l r j i bit y z v o b c X
 (M:derives G(models p))(H:derives G(moves p k x u(binary(tag bit)A t)(bind j i l r)(binary(tag bit)y z)(bind v o b c)))
 (go:forall K f a,ext G K f->derives K(images(ren f p)(rn f k)(rn f x)(rn f u)(rn f A)(rn f t)(rn f l)(rn f r)(rn f y)(rn f z)(rn f b)(rn f c)a)->
 derives K(rename_formula f X)):derives G X.
Proof.
 pose (D:=stamps G p k u A t l r j i bit v o b c M(and_right _ _ _ H)).
 destruct bit;[pose (q:=LamNode)|pose (q:=PiNode)].
 all:eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G q(p 0)(p 1) k x A t (binary (ArithmeticBinaryConstructors.tag q)y z)(and_left _ _ _ M)(and_left _ _ _ H))].
 all:match goal with |-derives (?C::?J) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_block 3 G (p 0) C);pose (f:=fun i=>3+i);pose proof (here J C) as input;
 pose proof (mv _ D) as stamped;unfold label in stamped;cbn [rename_formula] in stamped;rewrite !ArithmeticStampCopyProgram.copied_rename in stamped;
 pose proof (and_left _ _ _ input) as eq;unfold up in eq;rewrite binary_rename in eq end.
 all:eapply (go _ f(Var 0)mv);apply and_intro;[eapply and_left;eapply and_right;exact input|apply and_intro;apply and_intro].
 all:try solve[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ stamped)))|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ stamped)))].
 all:match goal with
 | |-derives _ (sub0 _ (Succ _) _ _ _) => eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact input]
 | _ => eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact input]
 end;repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;first[eapply binary_first;exact eq|eapply binary_second;exact eq]].
Qed.
End ArithmeticFusedOccurrenceCopyBinderParts.
Print Assumptions ArithmeticFusedOccurrenceCopyBinderParts.children.
