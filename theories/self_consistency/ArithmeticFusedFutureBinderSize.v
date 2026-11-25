(** Bound the assembled rank-one binder by the original visible input.
    In a temporary checker EA constructs the actual parent replacement
    from its two children and the lifted environment. The uniform counted
    rank-one bound then applies before the final checker's parent head is
    installed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticHereditaryConstructors ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticTypedModelSyntax
 ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice.
Module ArithmeticFusedFutureBinderSize.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Module C:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Local Abbreviation rn:=rename_term.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation sc K n t:=(fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;t]).
Definition kind (lambda:bool):=if lambda then LamNode else PiNode.
Definition bind (lam:bool):=binary (tag (kind lam)).
Lemma bind_ren b x y f:rn f (bind b x y)=bind b (rn f x) (rn f y).
Proof. apply binary_rename. Qed.
Definition budget K b n E A B x u:=ArithmeticFusedZeroSelection.sum [syntax_bound K;worker_bound K;invoke Scope [n;bind b x u];
 ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [one;n;E;bind b A B;bind b x u]].
Lemma budget_ren K b n E A B x u f:rn f (budget K b n E A B x u)=budget (rename_parameters f K) b (rn f n) (rn f E) (rn f A) (rn f B) (rn f x) (rn f u).
Proof. unfold budget,ArithmeticFusedZeroSelection.sum,ArithmeticHereditaryProgram.query;cbn [fold_right rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite !bind_ren;reflexivity. Qed.
Definition input K b m n k E A B x u Y:=And (conditions K) (And (sc K k (bind b A B)) (And (sc K n x) (And (sc K (Succ n) u)
 (And (scoped K n k E) (And (Le n m) (And (Le E m) (And (Le (bind b A B) m) (And (replaced K one n E A x) (And (ArithmeticSupportedLiftResult.shifted K E Y)
 (replaced K one (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted Y) B u)))))))))).
Lemma input_ren K b m n k E A B x u Y f:rename_formula f (input K b m n k E A B x u Y)=input (rename_parameters f K) b (rn f m) (rn f n) (rn f k) (rn f E) (rn f A) (rn f B) (rn f x) (rn f u) (rn f Y).
Proof. unfold input;cbn [rename_formula];rewrite conditions_rename,!fact_rename,scoped_rename,!replaced_rename,ArithmeticSupportedLiftResult.shifted_rename;cbn [rename_term map];rewrite !bind_ren,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition witness G K b m n k E A B x u Y R N U I (M:derives G (input K b m n k E A B x u Y))
 (V:derives G (T.point (budget K b n E A B x u) R N U I)):derives G (Le (bind b x u) (C.code m)).
Proof.
 pose (c:=budget K b n E A B x u);pose (J:=T.instance c R N U I). pose proof (and_left _ _ _ M) as mk.
 assert (mj:derives G (conditions J)) by exact (T.ready _ _ _ _ _ _ V).
 assert (ns:derives G (Le (syntax_bound K) (syntax_bound J))) by (eapply transitive;[|apply T.syntax_cover];unfold c,budget;ArithmeticFusedZeroSelection.pick).
 assert (nw:derives G (Le (worker_bound K) (worker_bound J))) by (unfold J,c,budget;ArithmeticFusedZeroSelection.pick).
 assert (wk:forall op xs,derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) op xs)->
 derives G (ArithmeticHereditaryFacts.fact (worker_table J) (Succ (worker_bound J)) op xs)) by (intros op xs h;exact (ArithmeticTypedDestinationCarriers.worker G K J op xs mk mj ns nw h)).
 assert (raw:forall op xs,derives G (fact (syntax_table K) (Succ (syntax_bound K)) op xs)->derives G (fact (syntax_table J) (Succ (syntax_bound J)) op xs)) by
 (intros op xs h;eapply ArithmeticModelCarrier.original_fact;[exact ns|exact (original_model _ _ mk)|exact (original_model _ _ mj)|exact h]).
 assert (scop:derives G (sc J n (bind b x u))).
 { eapply (ArithmeticScopeConstructors.node G (kind b));[exact (original_model _ _ mj)|eapply raw;field M|destruct b;eapply raw;field M|].
   eapply transitive;[|apply T.syntax_cover];unfold c,budget;ArithmeticFusedZeroSelection.pick. }
 assert (head:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [one;n;E;bind b A B;bind b x u]) (worker_bound J))) by (unfold J,c,budget;ArithmeticFusedZeroSelection.pick).
 assert (rep:derives G (replaced J one n E (bind b A B) (bind b x u))).
 { destruct b;[eapply ArithmeticHereditaryConstructors.replace_lambda|eapply ArithmeticHereditaryConstructors.replace_product];
 first [exact (worker_model _ _ mj)|exact head|solve [eapply wk;field M]]. }
 eapply (ArithmeticFusedRankOneReplaceBound.bound _ (syntax_bound J) (syntax_table J) (worker_bound J) (worker_table J) m n k E (bind b A B) (bind b x u)).
 unfold ArithmeticFusedRankOneReplaceBound.input;repeat first [exact (original_model _ _ mj)|exact (worker_model _ _ mj)|exact scop|exact rep|solve [eapply raw;field M]|
 solve [eapply wk;field M]|field M|apply and_intro].
Defined.
Definition bound G K b m n k E A B x u Y (M:derives G (input K b m n k E A B x u Y)):derives G (Le (bind b x u) (C.code m)).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (budget K b n E A B x u));intros J f move R N U I V _.
 pose proof (move _ M) as M';rewrite input_ren in M'. cbn [rename_formula];rewrite bind_ren,C.code_rename. rewrite budget_ren in V.
 exact (witness _ (rename_parameters f K) b (rn f m) (rn f n) (rn f k) (rn f E) (rn f A) (rn f B) (rn f x) (rn f u) (rn f Y) R N U I M' V).
Defined.
End ArithmeticFusedFutureBinderSize.
Print Assumptions ArithmeticFusedFutureBinderSize.bound.
