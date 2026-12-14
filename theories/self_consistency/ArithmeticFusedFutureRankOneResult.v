(** Repack the genuine two results of a rank-one computation at the
    original visible price. The source typing scopes both inputs, and
    normal replacement scopes both outputs of the very same witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticJointApplicationAssembly
 ArithmeticFusedEnvironmentWidth ArithmeticFusedRankOneReplaceBound ArithmeticJointApplicationBounds ArithmeticWorkerBodyRankOneOrigin ArithmeticTypingScopes ArithmeticScopeCarrier ArithmeticNormalCallBounds.
Module ArithmeticFusedFutureRankOneResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticTypedReplacementSyntax.ArithmeticTypedReplacementSyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation vis O:=(Add (normal_bound O) (syntax_bound O)).
Local Abbreviation rn:=rename_term.
Local Abbreviation sc N n t:=(fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;t]).
Local Abbreviation pair O J k C n D E t A x y:=(R.point O J (worker_bound J) (worker_table J) one k C n D E t A x y).
Local Abbreviation outcome O J B k C n D E t A:=(R.result O J B (worker_bound J) (worker_table J) one k C n D E t A).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition ready O J m k C n E t A:=And (conditions O) (And (conditions J) (And (Le (ArithmeticScopeCarrier.scope_limit (vis O)) (syntax_bound J))
 (And (Le (ArithmeticNormalCallBounds.both_head (vis O) (vis O)) (normal_bound J)) (And (typing O k C t A) (And (scoped J n k E)
 (And (ArithmeticHereditaryNormalSyntax.environment J n E) (And (Le n m) (And (Le E m) (And (Le t m) (Le A m)))))))))).
Lemma ready_ren O J m k C n E t A f:rename_formula f (ready O J m k C n E t A)=ready (rename_parameters f O) (rename_parameters f J) (rn f m) (rn f k) (rn f C) (rn f n) (rn f E) (rn f t) (rn f A).
Proof. unfold ready;cbn [rename_formula];rewrite !conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename,typing_rename,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Definition output G J m k n E t y (MJ:derives G (conditions J)) (ST:derives G (sc J k t)) (ES:derives G (scoped J n k E))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.environment J n E)) (bn:derives G (Le n m)) (be:derives G (Le E m)) (bt:derives G (Le t m)) (rep:derives G (replaced J one n E t y)):
 derives G (Le y (ArithmeticFusedEnvironmentWidth.limit m)).
Proof.
 assert (sy:derives G (sc J n y)) by (exact (ArithmeticWorkerBodyRankOneOrigin.scoped G J n y MJ
 (ArithmeticJointApplicationBounds.worker_field G J ArithmeticHereditaryProgram.Replace [one;n;E;t;y] 1 rep) (ArithmeticJointApplicationBounds.worker_field G J ArithmeticHereditaryProgram.Replace [one;n;E;t;y] 4 rep)
 (ArithmeticHereditaryNormal.replace_normal G J one n E t y MJ rep NF))).
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left]. eapply (ArithmeticFusedRankOneReplaceBound.bound G (syntax_bound J) (syntax_table J) (worker_bound J) (worker_table J) m n k E t y).
 unfold ArithmeticFusedRankOneReplaceBound.input;repeat first [exact (original_model _ _ MJ)|exact (worker_model _ _ MJ)|assumption|apply and_intro].
Defined.
Definition bounds G O J m k C n D E t A x y (H:derives G (ready O J m k C n E t A)) (V:derives G (pair O J k C n D E t A x y)):derives G (And (Le x (ArithmeticFusedEnvironmentWidth.limit m)) (Le y (ArithmeticFusedEnvironmentWidth.limit m))).
Proof.
 assert (mo:derives G (conditions O)) by (field H). assert (mj:derives G (conditions J)) by (field H).
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound O) (syntax_bound O) (syntax_bound J) (normal_bound J) (syntax_table O) (syntax_table J) (normal_table O) (normal_table J) k C t A
 ltac:(field H) ltac:(field H) (original_model _ _ mo) (original_model _ _ mj) (normal_model _ _ mo) (normal_model _ _ mj) ltac:(field H)) as SC.
 apply and_intro.
 - eapply (output _ J m k n E t x);[exact mj|field (and_right _ _ _ SC)|field H|field H|field H|field H|field H|field V].
 - eapply (output _ J m k n E A y);[exact mj|field (and_right _ _ _ SC)|field H|field H|field H|field H|field H|field V].
Defined.
Definition witness G O J m k C n D E t A x y (H:derives G (ready O J m k C n E t A)) (V:derives G (pair O J k C n D E t A x y)):derives G (outcome O J (ArithmeticFusedEnvironmentWidth.limit m) k C n D E t A).
Proof.
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ _ _ _ H V) as b.
 eapply ArithmeticJointApplicationAssembly.result_of_point;[exact (and_left _ _ _ b)|exact (and_right _ _ _ b)|exact V].
Defined.
Definition repack G O J m B k C n D E t A (H:derives G (ready O J m k C n E t A)) (V:derives G (outcome O J B k C n D E t A)):
 derives G (outcome O J (ArithmeticFusedEnvironmentWidth.limit m) k C n D E t A).
Proof.
 pose proof (push 2 B G _ H) as HH;unfold raise in HH;rewrite ready_ren in HH.
 eapply (eliminate 2 B);[|exact V]. unfold raise;rewrite R.result_rename,ArithmeticFusedEnvironmentWidth.limit_ren.
 exact (witness _ (up_parameters 2 O) (up_parameters 2 J) (up 2 m) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 A) (Var 1) (Var 0) (under _ _ _ HH) (here _ _)).
Defined.
End ArithmeticFusedFutureRankOneResult.
Print Assumptions ArithmeticFusedFutureRankOneResult.repack.
