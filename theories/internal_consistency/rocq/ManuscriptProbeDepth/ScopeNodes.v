(** Read the raw scope of the full tagged term, including both numeric
    annotations on a product's left application spine. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require Export DepthCalls.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticScopeConstructors ArithmeticScopeCarrier ArithmeticBinaryConstructors
 ArithmeticModelCarrier ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality.
Definition frame (e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))
 (And(model(e 2)(e 3)(Succ(e 2)))(And(model(e 4)(e 5)(Succ(e 4)))
 (And(Le(e 2)(e 4))(Le(ArithmeticScopeCarrier.scope_limit(e 0))(e 4))))).
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. unfold frame,TypingProgram.model,model;cbn [subst_formula];rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticHornModelSubstitution.original_operator_subst,
 ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(act f e).
Proof. rewrite <-(frame_sub e),ArithmeticFormulaActions.rename_subst_formula,frame_sub;reflexivity. Qed.
Definition subject i a:=nth 1(snd(output i a))Zero.
Definition scan G e i a:=forall j n t y,nth_error(kids i a)j=Some(Code,[n;t;y])->
 derives G(fact(e 5)(Succ(e 4))Scope[n;t]).
Lemma write G e i a (E:In i(groups Erasure))(M:derives G(frame e))
 (N:derives G(Le(a 0)(e 0)))(T:derives G(Le(subject i a)(e 0)))
 (O:TypingViews.premises G(e 3)(Succ(e 2))(ext i a))(D:derives G(guard i a))(C:scan G e i a):
 derives G(fact(e 5)(Succ(e 4))Scope[a 0;subject i a]).
Proof.
 assert(Raw:derives G(model(e 4)(e 5)(Succ(e 4)))) by(take M).
 assert(Num:forall j x z,nth_error(ext i a)j=Some(Natural,[x;z])->derives G(fact(e 5)(Succ(e 4))Natural[x;z])).
 { intros j x z h;eapply ArithmeticModelCarrier.original_fact;[take M|take M|exact Raw|exact(O j _ _ h)]. }
 assert(Fit:forall t,derives G(Le t(subject i a))->derives G(Le(invoke Scope[a 0;t])(e 4))).
 { intros t H;eapply ArithmeticScopeCarrier.head_bound;[take M|exact N|eapply transitive;[exact H|exact T]]. }
 destruct i;[| | | | |exfalso;cbn [groups In] in E;intuition discriminate].
 - eapply(ArithmeticScopeConstructors.leaf _ false);[exact Raw|exact(Num 0 _ _ eq_refl)|apply eq_reflexivity|apply Fit,reflexive].
 - eapply(ArithmeticScopeConstructors.leaf _ true);[exact Raw|exact(Num 0 _ _ eq_refl)|exact D|apply Fit,reflexive].
 - eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode);
   [exact Raw| |exact(C 1 _ _ _ eq_refl)|apply Fit,reflexive].
   eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);
   [exact Raw| |exact(C 0 _ _ _ eq_refl)|apply Fit,ArithmeticCallBounds.forget_successor,bin_left].
   eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact Raw| | |].
   + eapply(ArithmeticScopeConstructors.leaf _ false);[exact Raw|exact(Num 0 _ _ eq_refl)|apply eq_reflexivity|].
     apply Fit. eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left].
     eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left]. apply ArithmeticCallBounds.forget_successor,bin_left.
   + eapply(ArithmeticScopeConstructors.leaf _ false);[exact Raw|exact(Num 1 _ _ eq_refl)|apply eq_reflexivity|].
     apply Fit. eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left].
     eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left]. apply ArithmeticCallBounds.forget_successor,bin_right.
   + apply Fit. eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left]. apply ArithmeticCallBounds.forget_successor,bin_left.
 - eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode);
   [exact Raw|exact(C 0 _ _ _ eq_refl)|exact(C 1 _ _ _ eq_refl)|apply Fit,reflexive].
 - eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);
   [exact Raw|exact(C 0 _ _ _ eq_refl)|exact(C 1 _ _ _ eq_refl)|apply Fit,reflexive].
Qed.
Print Assumptions write.
