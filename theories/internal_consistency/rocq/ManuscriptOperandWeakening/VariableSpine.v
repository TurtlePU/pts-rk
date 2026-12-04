(** A variable operand of arbitrary six-rule proof shape can cross a younger
    binder. The input classifier and all its intermediate conversions may
    contain free variables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticTypedVariable.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptOperandWeakening Require VariableFrame SpineFrame Spine Newest Install Result Conversion VariablePrice VariableMarks.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation bnk:=SpineFrame.bank.
Lemma change_context G LV LH V H n D E F L c s h T g (d:derives G(Eq D F))(e:derives G(Eq E L))
 (p:derives G(Result.proof_at LV LH V H n D E c s h T g)):derives G(Result.proof_at LV LH V H n F L c s h T g).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ p);intros J f m q cost pair;rewrite Result.proof_ren.
 eapply Result.put;[exact cost|apply and_intro;[|exact(and_right _ _ _ pair)]].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f n;rn f D;rn f E;q;rn f s;rn f T;rn f g]);[|exact(and_left _ _ _ pair)].
 repeat split;first[apply eq_reflexivity|exact(m _ d)|exact(m _ e)|exact tt].
Qed.
Theorem cases:Spine.base_cases(VariableFrame.form Var).
Proof.
 intros G e op a c T U which data fields rec orig pair shift;pose proof(VariableFrame.frame _ _ data)as fr;rewrite VariableFrame.sub in data.
 pose(cvar:=VariableFrame.at_slot _ _ 8 _ (and_left _ _ _ data)eq_refl).
 pose(hd:=transitivity _ _ _ _ (fields 4)cvar).
 destruct op;cbn in which;try solve[exfalso;intuition discriminate].
 1,3,4,5:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact hd];discriminate.
 pose(d:=e 29);pose(id:=ArithmeticTreeDeductions.unary_injective _ TVar _ _ hd).
 pose(cert:=transitivity _ _ _ _ (VariablePrice.equal_code _ _ _ (symmetry _ _ _ id))(fields 3)).
 assert(old:derives G(typed(e 6)(e 1)(e 16)(e 17)(e 18)(node CVar[d])(var d)T(e 25))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [e 16;e 17;e 18;c;e 21;T;e 25]);[|exact(and_left _ _ _ pair)].
   repeat split;first[apply eq_reflexivity|exact(symmetry _ _ _ cert)|exact cvar|exact tt]. }
 assert(edge:derives G(graph(e 0)(e 7)Zero T U)).
 { eapply ArithmeticCallArguments.three_equal;[VariableFrame.slot data 5|apply eq_reflexivity|apply eq_reflexivity|exact shift]. }
 pose(amount:=VariableFrame.listed _ _ _(and_right _ _ _ data)).
 pose(ufit:=ShiftFrame.field _ _ _ _ _ 2 edge).
 assert(room:Install.fit G(e 0)(Newest.fields(e 16)(e 17)(e 18)(e 27)(e 28)U(e 25))).
 { unfold Newest.fields;repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>apply Conversion.nil_fit end.
   all:first[exact ufit|apply amount;cbn[VariableFrame.registers In];tauto]. }
 eapply(SpineFrame.rekey _ e _ _ _ cert).
 eapply change_context with(D:=ext(e 17)(e 27))(E:=ext(e 18)(e 28));[apply symmetry;VariableFrame.slot data 6|apply symmetry;VariableFrame.slot data 7|].
 eapply(Newest.from_typed _ (bnk e)(e 14)(e 15)(e 16)(e 17)(e 18)(e 27)(e 28)(e 25)d T U(e 23)(e 24)
 (SpineFrame.support fr)(SpineFrame.target_labels fr)(SpineFrame.target_room fr));[VariableFrame.slot data 4|exact room|
 VariableFrame.slot data 11|VariableFrame.slot data 12|exact old|exact edge|VariableFrame.slot data 9|].
 pose(lab:=VariableMarks.at_leaf _ _ _ d _ (SpineFrame.source_labels fr)
 (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ cert)(eq_reflexivity _ _)(and_right _ _ _ pair))).
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact lab|apply eq_reflexivity|VariableFrame.slot data 10].
Qed.
Theorem transport G e c T U (env0:derives G(VariableFrame.form e))(pair:derives G(SpineFrame.source e c T))
 (shift:derives G(SpineFrame.edge e T U)):derives G(SpineFrame.result e c U).
Proof. apply(Spine.transport _ VariableFrame.frame cases G e c T U);[rewrite VariableFrame.sub;exact env0|exact pair|exact shift]. Qed.
Print Assumptions transport.
