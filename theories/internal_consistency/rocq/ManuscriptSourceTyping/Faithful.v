(** The faithful telescope invariant quantifies over original lookup values
    and independently chosen formation witnesses of those values. Its outputs
    are the tagged type lookup and the numeric grade lookup at one index. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticTyping Require HeadFacts.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticHornModelSubstitution ArithmeticNormalLookupValues ArithmeticTypedVariable
 ArithmeticTreeCodes ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation raw W R op xs:=(fact R(Succ W)op xs).
Definition cap Q:=Add Q(Storage.ceiling Q).
Definition formed Q R H d C T k cf A h g:=And(raw Q R Tree[cf;tj d C T(unary TSort k)])
 (And(raw Q R Natural[k;g])(TagPackets.ready_formula Q H cf A h)).
Definition input Q R H d C (p:nat->term):=And(raw Q R Lookup[C;p 0;p 1])(formed Q R H d C(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)).
Definition output W P V K D E i A g:=And(raw W P Lookup[D;i;A])(HeadFacts.lookup V K E i g).
Definition branch Q R H W P V K d C D E p:=
 Imp(input Q R H d C p)(output W P V K D E (p 0)(p 4)(p 6)).
Definition faithful Q R H W P V K d C D E:=ArithmeticBoundedQuantifierBlocks.alls 7(cap Q)
 (branch(up 7 Q)(up 7 R)(up 7 H)(up 7 W)(up 7 P)(up 7 V)(up 7 K)(up 7 d)(up 7 C)(up 7 D)(up 7 E)Var).
Lemma small Q R H W P V K d C D E:bounded(faithful Q R H W P V K d C D E).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold branch,input,formed,output,TagPackets.ready_formula,Storage.paid;
 repeat first[apply fact_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
Lemma branch_sub Q R H W P V K d C D E p f:subst_formula f(branch Q R H W P V K d C D E p)=
 branch(st f Q)(st f R)(st f H)(st f W)(st f P)(st f V)(st f K)(st f d)(st f C)(st f D)(st f E)(fun j=>st f(p j)).
Proof. unfold branch,input,formed,output,HeadFacts.lookup;cbn [subst_formula];rewrite !fact_subst,TagPackets.formula_sub;
 unfold tj;cbn[map subst_term];rewrite !ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Theorem read G Q R H W P V K d C D E i T k cf A h g
 (F:derives G(faithful Q R H W P V K d C D E))(lookup:derives G(raw Q R Lookup[C;i;T]))
 (S:derives G(formed Q R H d C T k cf A h g)):derives G(output W P V K D E i A g).
Proof.
 pose(a:=fun j=>nth j[i;T;k;cf;A;h;g]Zero).
 pose(num:=and_left _ _ _(and_right _ _ _ S)). pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ S))).
 pose(low:=ArithmeticAdditionCancellation.extend_right G Q (Storage.ceiling Q)).
 pose(high:=ArithmeticDigitBounds.extend_left G Q (Storage.ceiling Q)).
 assert (room:forall j,j<7->derives G(Le(a j)(cap Q))).
 { intros [|[|[|[|[|[|[|j]]]]]]] lim;try lia;
  first[eapply transitive;[exact(Payment.within _ _ _ _ _ 1 lookup)|exact low]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 2 lookup)|exact low]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 0 num)|exact low]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 0 (and_left _ _ _ S))|exact low]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 1 tag)|exact high]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 2 tag)|exact high]|
   eapply transitive;[exact(Payment.within _ _ _ _ _ 1 num)|exact low]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 7 G(cap Q)_ a room F)as f.
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in f.
 exact(imp_elim _ _ _ f(and_intro _ _ _ lookup S)).
Qed.
Theorem empty G Q R H W P V K d D E (raw_model:derives G(model Q R(Succ Q))):
 derives G(faithful Q R H W P V K d(atom GEmpty)D E).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 match goal with |-derives (?A::?J) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G (cap Q) A);
 pose proof (m _ raw_model) as M;rewrite model_rename in M;
 eapply ArithmeticNormalLookupValues.empty_lookup;[exact M|exact (and_left _ _ _ (here J A))] end.
Qed.
Print Assumptions read.
Print Assumptions empty.
