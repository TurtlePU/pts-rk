(** Formation is unconditional on application-free input, at any finite
    product depth. The grammar's actual least table and the original source
    clock form one bounded EFA induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductInduction
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetEvidence ArithmeticTypedHeadCases ArithmeticSortedHeadExclusion
 ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticCapturedBinderRows ArithmeticParallelPassObservation
 ArithmeticAuxiliaryTypingConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationProductTrees.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module H:=ArithmeticFusedPathDeclarationProductClock.ArithmeticFusedPathDeclarationProductClock.
Module R:=ArithmeticFusedPathDeclarationProductRanks.ArithmeticFusedPathDeclarationProductRanks. Module I:=ArithmeticFusedPathDeclarationProductInduction.ArithmeticFusedPathDeclarationProductInduction.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module B:=ArithmeticBinaryConstructors.ArithmeticBinaryConstructors. Module A:=ArithmeticBinderSkeletonGrammar.ArithmeticBinderSkeletonGrammar.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let x:=fresh in pose proof(m _ h)as x;rewrite law in x;exact x.
Definition classify G Q n C t g X kind a b (grammar:derives G(A.model(normal_bound Q)X))(old:derives G(ArithmeticTypedEnvironmentSyntax.typing Q n C t(srt g)))
 (seen:derives G(mem X t))(shape:derives G(Eq t(binary(B.tag kind)a b))):derives G(A.outcome kind X a b).
Proof.
 pose(field:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[n;C;t;srt g]2 old).
 pose(size:=left_equality _ _ _ _ shape field).
 eapply(A.classify G(normal_bound Q)X kind a b grammar);[eapply transitive;[apply ArithmeticCallBounds.forget_successor,B.first_bound|exact size]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,B.second_bound|exact size]|eapply ArithmeticBinderSkeletonSyntax.member_eq;[exact shape|exact seen]].
Qed.
Definition dispatch G Q K N F T A0 budget v r s j (sup:R.resources G Q K N F T A0 budget v r)
 (model:derives G(A.model(normal_bound Q)(r 6)))(ih:derives G(H.grow true Q K N F v r j))(st:derives G(D.state Q K N F v r s))
 (stamp:derives G(Eq(s 0)(Succ j)))(kept:derives G(mem(r 6)(s 5))):derives G(D.result F s).
Proof.
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st))).
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ(s 1))(s 2)(s 5)(srt(s 6))_ (and_left _ _ _ (R.ready sup))old).
 - intros J g flag a m eq;rewrite D.result_ren. pose proof(m _ st)as state;rewrite D.state_ren in state.
   eapply(R.leaf _ _ _ _ _ _ _ _ _ _ (ren g s)(R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup)state flag a);destruct flag;exact eq.
 - intros J g kind a b m eq;rewrite D.result_ren. pose(basis:=R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup).
   pose proof(m _ st)as state;rewrite D.state_ren in state. pose(src:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ state))).
   pose(ch:=classify J(rename_parameters g Q)(Succ(rn g(s 1)))(rn g(s 2))(rn g(s 5))(rn g(s 6))(rn g(r 6))kind a b ltac:(take m model A.model_rename)src ltac:(take m kept ArithmeticFiniteSetActions.member_rename)eq).
   destruct kind.
   + eapply(I.product_for true _ _ _ _ _ _ _ _ _ _ (ren g s)(rn g j)a b basis);[take m ih (H.grow_ren true)|exact(and_left _ _ _ ch)|exact(and_right _ _ _ ch)|exact state|exact(m _ stamp)|exact eq].
   + apply false_elim;eapply(ArithmeticSortedHeadExclusion.lambda J(rename_parameters g Q)(Succ(rn g(s 1)))(rn g(s 2))a b(rn g(s 6))(and_left _ _ _ (R.ready basis))).
     eapply ArithmeticFactTransport.transport;[|exact src];eqs.
   + apply false_elim;exact ch.
Qed.
Definition step G Q K N F T A0 budget v r j (sup:R.resources G Q K N F T A0 budget v r)
 (model:derives G(A.model(normal_bound Q)(r 6)))(ih:derives G(H.grow true Q K N F v r j)):derives G(H.grow true Q K N F v r(Succ j)).
Proof.
 apply H.gintro;intros J f s m stamp;unfold H.checked,H.gate;apply imp_intro,imp_intro.
 match goal with |-derives ?Y _=>assert(push:mv G Y f)by(intros U d;apply under,under,m;exact d)end.
 eapply(dispatch _ _ _ _ _ _ _ _ _ _ s(rn f j)(R.later _ _ _ _ _ _ _ _ _ _ _ _ push sup));[take push model A.model_rename|take push ih (H.grow_ren true)|apply here|apply under,under;exact stamp|apply under,here].
Qed.
Definition marked (r:nat->term)X i:=if Nat.eqb i 6 then X else r i.
Theorem subtree G Q K N F T A0 budget v r X s (sup:R.resources G Q K N F T A0 budget v r)(grammar:derives G(A.model(normal_bound Q)X))
 (st:derives G(D.state Q K N F v r s))(kept:derives G(mem X(s 5))):derives G(D.result F s).
Proof.
 pose(a:=marked r X).
 assert(basis:R.resources G Q K N F T A0 budget v a)by(constructor;[exact(R.ready sup)|exact(R.incl sup)|exact(R.paid sup)|exact(R.qsize sup)|exact(R.compact sup)|exact(R.ksize sup)|exact(R.normal sup)|exact(R.credit sup)]).
 assert(same:derives G(D.state Q K N F v a s)).
 {rewrite(I.state_ext _ _ _ _ _ a r s);[exact st|intros [|[|[|[|i]]]] lt0;try lia;reflexivity]. }
 assert(all:derives G(All(H.gpredicate true Q K N F v a))).
 {apply H.gall;intros J g i m;apply(step _ _ _ _ _ _ _ _ _ _ i(R.later _ _ _ _ _ _ _ _ _ _ _ _ m basis));take m grammar A.model_rename. }
 pose proof(all_elim _ _ (s 0) all)as row;rewrite H.ginst in row;exact(H.guse true _ _ _ _ _ _ _ _ s row(eq_reflexivity _ _)(R.qsize sup)(R.ksize sup)same kept).
Qed.
End ArithmeticFusedPathDeclarationProductTrees.
Print Assumptions ArithmeticFusedPathDeclarationProductTrees.subtree.
