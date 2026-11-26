(** Transfer the shifted activation to both real children. The source
    stamps are reused literally, including in the next binder context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedUniformObserver ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyShiftActive ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation obs:=(ArithmeticFusedOccurrenceCopyInduction.observer 6). Local Abbreviation pack:=(ArithmeticFusedOccurrenceCopyInduction.pack 6).
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyShiftActive.active. Local Abbreviation scoped:=ArithmeticFusedOccurrenceCopyShiftActive.scoped. Local Abbreviation moved:=ArithmeticFusedOccurrenceCopyShiftActive.moved.
Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark. Local Abbreviation next:=ArithmeticFusedOccurrenceCopyTreeView.next.
Definition insert G Q p a m u l n t cap g h cut
 (old:derives G(ent(pars p)cap n t l g h))(cert:derives G(good Q p n t l))
 (depth:derives G(Eq m(Add n(a 5))))(guard:derives G(Le cut n))(H:derives G(moved(pack p a)cut t u))(D:derives G(scoped(pack p a)m u)):
 derives G(active Q(pack p a)m u l).
Proof.
 pose (s:=fun i=>nth i [n;t;cap;g;h;cut] Zero);pose (e:=pack p a).
 assert (E:forall j,obs e j=p j) by (apply ArithmeticFusedOccurrenceCopyInduction.recover).
 eapply (ArithmeticFusedOccurrenceCopyShiftActive.pack G Q e m u l s);unfold ArithmeticFusedOccurrenceCopyShiftActive.body.
 rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ E).
 apply and_intro;[unfold ent,pars,ArithmeticUniformStampObservers.rank_size,ArithmeticRankedUniformObserver.size;repeat rewrite E;exact old|].
 apply and_intro;[exact cert|apply and_intro;[exact depth|apply and_intro;[exact guard|apply and_intro;[exact H|exact D]]]].
Defined.
Definition node (b v:bool):=if b then if v then ArithmeticBinaryConstructors.LamNode else ArithmeticBinaryConstructors.PiNode else ArithmeticBinaryConstructors.AppNode.
Theorem children G Q p a b v m n t z u y l r j i d gt gz ht hz cut
 (M:derives G(ArithmeticCheckerFacts.model(a 0)(a 1)(Succ(a 0))))
 (old:derives G(good Q p n(binary(tag b v)t z)(mark b j i l r)))
 (L:derives G(ent(pars p)d n t l gt ht))(R:derives G(ent(pars p)d(next b n)z r gz hz))
 (E:derives G(Eq m(Add n(a 5))))(B:derives G(Le cut n))
 (mvL:derives G(moved(pack p a)cut t u))(mvR:derives G(moved(pack p a)(next b cut)z y))
 (new:derives G(scoped(pack p a)m(binary(tag b v)u y))):
 derives G(And(active Q(pack p a)m u l)(active Q(pack p a)(next b m)y r)).
Proof.
 pose (D:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p b v n t z l r j i old).
 pose (sc:=ArithmeticScopeViews.node_children G(node b v)(a 0)(a 1)m u y M ltac:(destruct b,v;exact new)).
 apply and_intro;[eapply (insert G Q p a m u l n t d gt ht cut);[exact L|eapply and_left;exact D|exact E|exact B|exact mvL|eapply and_left;exact sc]|].
 eapply (insert G Q p a(next b m)y r(next b n)z d gz hz(next b cut));[exact R|eapply and_right;exact D| | |exact mvR|destruct b,v;eapply and_right;exact sc].
 - destruct b;[eapply transitivity;[apply successor;exact E|apply symmetry,ArithmeticSuccessorDeductions.left_successor]|exact E].
 - destruct b;[apply ArithmeticSuccessorDeductions.successor_monotone;exact B|exact B].
Qed.
End ArithmeticFusedOccurrenceCopyShiftChildren.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftChildren.children.
