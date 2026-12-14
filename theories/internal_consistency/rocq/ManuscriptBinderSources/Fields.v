(** Source registers in the two original dependent congruence rules. All
    reconstructed guards keep the original decoded domain and codomain grades. *)
From Stdlib Require Import List Lia.
From ManuscriptChangedDomain Require Guards Finish.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptSourceTypingCases Require Grade.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition op (product:bool):=if product then RuleGraph.product_eq else RuleGraph.lambda_eq.
Definition values(product:bool)(a:env) g k:=
 if product then [a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7;a 7;a 7;a 8;a 9;a 10;a 11;a 13;a 12]
 else [a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 6;a 7;a 8;a 9;a 10;a 11;a 12;g;k].
Definition regs product a g k i:=nth i(values product a g k)Zero.
Lemma label product a g k:Finish.judgment product(regs product a g k)=RuleGraph.label(op product)a.
Proof. destruct product;reflexivity. Qed.
Local Ltac open_rule r h:=unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 r make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let next:=constr:(and_right _ _ _ h)in pull next].
Lemma product_source G W R a (guard:derives G(RuleGraph.guard W R RuleGraph.product_eq a)):
 Guards.source G W R(regs true a(a 13)(a 12)).
Proof. open_rule ArithmeticCheckerRules.rule_product_equality guard;constructor;pull guard. Qed.
Lemma lambda_source G W R a g k (guard:derives G(RuleGraph.guard W R RuleGraph.lambda_eq a))
 (rank:derives G(row W R Natural[g;k]))(mx:derives G(row W R Maximum[Succ(a 11);a 12;k])):
 Guards.source G W R(regs false a g k).
Proof. open_rule ArithmeticCheckerRules.rule_lambda_equality guard;constructor;first[assumption|pull guard]. Qed.
Lemma bounded G W R product a g k (v:=regs product a g k)
 (guard:derives G(RuleGraph.guard W R(op product)a))(src:Guards.source G W R v):Workspace.small G v W.
Proof.
 destruct src as [dn cx ds A A' B B' u left right rank max].
 assert(body:derives G(row W R Scope[Succ(v 2);v 8])).
 { destruct product;[exact B'|cbn [op] in guard;open_rule ArithmeticCheckerRules.rule_lambda_equality guard;pull guard]. }
 intros i;destruct product;do 16(destruct i as [|i];[
  multimatch goal with H:derives _ (fact _ _ _ _) |- _=>
   first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)|exact(Workspace.field _ _ _ _ _ 2 H)]end|]);
 destruct i;apply zero.
Qed.
Print Assumptions product_source.
Print Assumptions lambda_source.
