(** On either side of rule 15 the second child of the new rule 7 is
    the original proof of A = B : U_g, with its original physical key. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticClauseInvariant
 ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition subject (side:bool)(a:env):=if side then a 5 else a 4.
Definition typing side (a:env):=tj(a 0)(a 1)(subject side a)(a 6).
Definition target side (a:env):=tj(a 0)(a 1)(subject side a)(a 7).
Definition equation (a:env):=ej(a 0)(a 1)(a 6)(a 7)(U(a 8)).
Definition cast side (a:env)i:=nth i[a 0;a 1;a 2;Zero;subject side a;a 6;a 7;a 8;a 9]Zero.
Definition root (a:env)p r:=RuleGraph.digit RuleGraph.conversion_eq a[p;r].
Definition key side (a:env)k r:=RuleGraph.digit RuleGraph.conversion(cast side a)[k;r].
Definition clock p r:=codes[p;r].
Lemma charge G a p r:le G(Succ(clock p r))(root a p r).
Proof.
 exact(transitive _ _ _ _ (ArithmeticPairDeductions.right_bound G(RuleGraph.key RuleGraph.conversion_eq a)(clock p r))
  (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(RuleGraph.label RuleGraph.conversion_eq a)
    (pair_term(RuleGraph.key RuleGraph.conversion_eq a)(clock p r))))).
Qed.
Lemma slots G p r:(le G p(clock p r)*le G r(clock p r))%type.
Proof. exact(RuleStorage.component [p;r] 0 G,RuleStorage.component [p;r] 1 G). Qed.
Lemma typing_ren side a f:rn f(typing side a)=typing side(act f a).
Proof. destruct side;unfold typing;rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Lemma target_ren side a f:rn f(target side a)=target side(act f a).
Proof. destruct side;unfold target;rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Lemma equation_ren a f:rn f(equation a)=equation(act f a).
Proof. unfold equation;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac guards cl:=cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules cl make
 ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
Local Ltac open_guards h:=unfold RuleGraph.guard in h;
 cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_equality_conversion make
 ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)| let r:=constr:(and_right _ _ _ h)in part r].
Theorem guard G W R side a (old:derives G(RuleGraph.guard W R RuleGraph.conversion_eq a)):
 derives G(RuleGraph.guard W R RuleGraph.conversion(cast side a)).
Proof.
 open_guards old;unfold RuleGraph.guard;guards ArithmeticCheckerRules.rule_conversion;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 destruct side;repeat first[part old|apply eq_reflexivity|apply and_intro].
Qed.
Theorem bounded G W R side a (old:derives G(RuleGraph.guard W R RuleGraph.conversion_eq a)):
 Workspace.small G(cast side a)W.
Proof.
 open_guards old.
 assert(N:derives G(row W R Natural[a 0;a 2]))by(part old).
 assert(C:derives G(row W R Context[a 2;a 1]))by(part old).
 assert(A:derives G(row W R Scope[a 2;a 6]))by(part old).
 assert(B:derives G(row W R Scope[a 2;a 7]))by(part old).
 assert(F:derives G(row W R Scope[a 2;a 4]))by(part old).
 assert(T:derives G(row W R Scope[a 2;a 5]))by(part old).
 assert(H:derives G(row W R Natural[a 8;a 9]))by(part old).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];unfold cast;cbn[nth];try(destruct i;apply zero).
 all:first[apply zero|exact(Workspace.field _ _ _ _ _ 0 N)|exact(Workspace.field _ _ _ _ _ 1 N)|
 exact(Workspace.field _ _ _ _ _ 1 C)|exact(Workspace.field _ _ _ _ _ 1 A)|exact(Workspace.field _ _ _ _ _ 1 B)|
 exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)|
 destruct side;[exact(Workspace.field _ _ _ _ _ 1 T)|exact(Workspace.field _ _ _ _ _ 1 F)]].
Qed.
Print Assumptions guard.
Print Assumptions charge.
