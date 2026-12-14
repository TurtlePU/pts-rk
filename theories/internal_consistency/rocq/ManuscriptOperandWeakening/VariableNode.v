(** The variable constructor writes a new CVar at the numerical index
    selected by the actual Shift row. Its type lookup and its grade lookup
    are the two telescope-dependent premises at an arbitrary cutoff. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticStructuralCallBounds ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticIndexBump
 ArithmeticShiftFunctionality ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticFactTransport ArithmeticCallArguments.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptOperandWeakening Require Install Result Conversion VariablePrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma inspect G W R k c i u v Z(M:derives G(model W R(Succ W)))
 (N:derives G(fact R(Succ W)Natural[c;i]))(S1:derives G(graph W R k(var c)u))(S2:derives G(graph W R k(var c)v))
 (use:forall J f,TypingViews.moves G J f->forall d j,derives J(Eq(rn f u)(var d))->derives J(Eq(rn f v)(var d))->
 derives J(fact(rn f R)(Succ(rn f W))Natural[d;j])->derives J(ArithmeticIndexBump.bump(rn f k)(rn f i)j)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(equal:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ M S1 S2).
 pose(view:=ArithmeticShiftIndexView.variable_view _ _ _ _ _ _ _ M N S1).
 unfold ArithmeticShiftIndexViewSyntax.result in view;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G W A);pose(data:=here J A)end.
 pose(left:=and_left _ _ _ data);pose(next:=and_right _ _ _ data).
 apply(use _ _ m (Var 1)(Var 0)left);[|exact(and_left _ _ _ next)|exact(and_right _ _ _ next)].
 eapply transitivity;[apply symmetry;exact(m _ equal)|exact left].
Qed.
Lemma written G a V H n D E g k c i d j T u v(F:derives G(funded a))
 (labels:derives G(CertificateLabels.model V H))(labelroom:derives G(Le(Workspace.price(a 6))V))
 (old:derives G(Le(node CVar[c])(a 0)))(shown:Install.fit G(a 6)[Succ n;D;E;T;g])
 (C:derives G(fact(a 7)(Succ(a 6))Natural[c;i]))(N:derives G(fact(a 7)(Succ(a 6))Natural[d;j]))
 (indices:derives G(ArithmeticIndexBump.bump k i j))(es:derives G(Eq u(var d)))(eh:derives G(Eq v(var d)))
 (wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)D E))
 (grade:derives G(lookup(a 10)(a 11)E j g))(classifier:derives G(fact(a 9)(Succ(a 8))Lookup[D;j;T])):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CVar[c])u v T g).
Proof.
 pose(M:=base _ _ F);pose(price:=VariablePrice.moved _ _ _ _ _ _ _ _ (shift_raw _ _ M)C N indices).
 pose(paid:=RawBuild.written_room _ a _ _ M old price).
 pose(db:=ShiftFrame.field _ _ _ _ _ 0 N);pose(jb:=ShiftFrame.field _ _ _ _ _ 1 N).
 pose(reg:=fun z=>nth z[Succ n;D;E;d;j;T;g]Zero).
 assert(du:derives G(Le(var d)(a 6))).
 { eapply transitive with(t:=node CVar[d]);[apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticTreeDeductions.numeral_order;cbn;lia|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|exact paid]. }
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ (node CVar[d])price);apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ n;D;E;node CVar[d];var d;T;g]);[|apply(Install.typing _ _ _ _ _ (a 6) ax_var reg (target_six _ _ M)(six_room _ _ M))].
   + repeat split;first[apply eq_reflexivity|apply symmetry,es|exact tt].
   + apply Install.at_field;repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>apply Conversion.nil_fit end.
     all:first[assumption|apply shown;cbn[In];tauto].
   + change(Install.fit G(a 6)[Succ n;D;E;node CVar[d];var d;T;g]).
     repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>apply Conversion.nil_fit end.
     all:first[assumption|apply shown;cbn[In];tauto].
   + cbn;auto 10.
   + apply and_intro;[exact wf|apply and_intro;[exact grade|apply eq_reflexivity]].
   + apply and_intro;[exact(to_end _ _ _ _ F N)|apply and_intro;[exact classifier|apply eq_reflexivity]].
 - eapply two_equal;[apply eq_reflexivity|apply symmetry,eh|].
   apply(CertificateLabels.var_row _ _ _ _ labels);eapply transitive;[apply Install.label_address|exact labelroom].
   apply Conversion.cons_fit;[exact paid|apply Conversion.cons_fit;[exact du|apply Conversion.nil_fit]].
Qed.
