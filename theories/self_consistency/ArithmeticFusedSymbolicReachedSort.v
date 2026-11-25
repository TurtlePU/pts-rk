(** A sort terminal is discharged at every substitution cutoff. The formed
    output classifier supplies target well-formedness. Both sort endpoints
    are identified by the original substitution and ReadN rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicReachedMotive ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticCapturedBinderRows
 ArithmeticParallelPassObservation ArithmeticSortEndpointTyping ArithmeticOperationLeaves ArithmeticRigidReadback ArithmeticTypingContext ArithmeticTypingLeafValues
 ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFactTransport.
Module ArithmeticFusedSymbolicReachedSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort).
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation s0:=(srt(nc 0)).
Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius. Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation result:=ArithmeticFusedSymbolicReachedMotive.result.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition fixed G Q n k U t raw h z a (mq:derives G (conditions Q))(rr:derives G (row Q n k U t raw h z))(shape:derives G (Eq t(srt a))):
 derives G (Eq (srt a) z).
Proof.
 assert (lit:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [k;U;srt a;raw])) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact rr];eqs).
 pose (eq:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ mq) lit).
 eapply (ArithmeticRigidReadback.leaf G false);[exact (normal_model _ _ mq)|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact rr];eqs].
Qed.
Definition typed G Q Z p q (s:nat->term) D C a (mq:derives G (conditions Q))(mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (st:derives G (state Q p q s))(shape:derives G (Eq (s 4)(srt a)))(w:derives G (win (normal_bound Q)(s 1)D))
 (form:derives G (ty Z (s 0)D(s 11)C)):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (src:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st)))).
 assert (lit:derives G (ty Q (Succ(s 0))(s 1)(srt a)(s 5))) by (eapply ArithmeticFactTransport.transport;[|exact src];eqs).
 pose (sc:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mq) lit).
 pose (receipts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st))).
 pose (term:=fixed G Q (s 0)(s 2)(s 3)(s 4)(s 6)(s 7)(s 8)a mq (and_left _ _ _ (and_left _ _ _ receipts)) shape).
 pose (classifier:=fixed G Q (s 0)(s 2)(s 3)(s 5)(s 9)(s 10)(s 11)(nc 0) mq (and_left _ _ _ (and_right _ _ _ receipts)) (symmetry _ _ _ sc)).
 pose (bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 pose (B:=normal_bound Q). pose (L:=radius B).
 assert (primary:derives G (Le B L)) by apply ArithmeticTermTowerBounds.increasing.
 assert (ba:derives G (Le a L)).
 { eapply transitive;[unfold srt,unary;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply left_equality;[apply symmetry;exact term|]. eapply transitive;[field bs|exact primary]. }
 assert (room:derives G (ArithmeticFusedSpineSortResult.ArithmeticFusedSpineSortResult.room Z Q (s 0)D a)).
 { eapply ArithmeticSortEndpointTyping.funding;[exact mz|exact mq|field pay|field pay|eapply transitive;[field bs|exact primary]|
   eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact w|field bs]|exact ba]. }
 pose (wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ (s 11) C (normal_model _ _ mz) form).
 pose (value:=ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ room wf lit).
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact value];eqs.
Qed.
Definition terminal G Q Z p q root (s:nat->term) a (mq:derives G (conditions Q))(mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (st:derives G (state Q p q s))(shape:derives G (Eq (s 4)(srt a))):derives G (result Q Z p q root s).
Proof. apply ArithmeticFusedSymbolicReachedMotive.intro;intros J f D C m hit w norm form.
 pose proof (m _ shape) as e;cbn [rename_formula] in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 eapply (typed J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)D C (rn f a));
 [rewrite <-conditions_rename;apply m;exact mq|rewrite <-conditions_rename;apply m;exact mz|rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay|
 rewrite <-ArithmeticFusedSymbolicSite.state_ren;apply m;exact st|exact e|exact w|exact form].
Qed.
End ArithmeticFusedSymbolicReachedSort.
Print Assumptions ArithmeticFusedSymbolicReachedSort.terminal.
