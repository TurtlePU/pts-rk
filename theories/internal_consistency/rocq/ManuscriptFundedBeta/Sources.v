(** Scopes for the three visible terms of the equality judgment in rule 11.
    Both hidden result scopes use the old guard's actual zero substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticScopeConstructors ArithmeticSubstitutionScope
 ArithmeticContextInsertionSyntax ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Definition redex (a:env):=ap(lam(a 4)(a 6))(a 7).
Lemma redex_ren a f:rename_term f(redex a)=redex(act f a).
Proof. unfold redex;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition scopes W R(a:env):=And(row W R Scope[a 2;redex a])
 (And(row W R Scope[a 2;a 12])(row W R Scope[a 2;a 13])).
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Theorem visible G W R C S a (raw:derives G(model W R(Succ W)))(dst:derives G(model C S(Succ C)))
 (room:le G(Workspace.price W)C)(scope_room:le G(ArithmeticScopeCarrier.scope_limit W)C)
 (old:derives G(RuleGraph.guard W R RuleGraph.beta a)):derives G(scopes C S a).
Proof.
 unfold RuleGraph.guard in old;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_beta
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in old.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in old;cbn [map subst_term]in old.
 pose(copy:=fun op xs (h:derives G(row W R op xs))=>ArithmeticScopeCarrier.lift_fact _ _ _ _ _ op xs scope_room raw dst h).
 assert(sa:derives G(row W R Scope[a 2;a 4]))by(pull old).
 assert(st:derives G(row W R Scope[Succ(a 2);a 6]))by(pull old).
 assert(su:derives G(row W R Scope[a 2;a 7]))by(pull old).
 assert(fit:Workspace.small G (fun i=>nth i[a 2;a 4;a 6;a 7]Zero)W).
 { intros [|[|[|[|i]]]];cbn[nth];first[exact(Workspace.field _ _ _ _ _ 0 sa)|exact(Workspace.field _ _ _ _ _ 1 sa)|
   exact(Workspace.field _ _ _ _ _ 1 st)|exact(Workspace.field _ _ _ _ _ 1 su)|destruct i;apply zero]. }
 pose(v:=fun i=>nth i[a 2;a 4;a 6;a 7]Zero).
 assert(lfit:le G(invoke Scope[a 2;lam(a 4)(a 6)])C).
 { pose(d:=Workspace.pay G(invoke Scope[Var 0;lam(Var 1)(Var 2)])v W ltac:(vm_compute;lia)fit).
   rewrite ArithmeticCallSyntax.invoke_subst in d;cbn [map]in d;rewrite ArithmeticContextInsertionSyntax.binary_subst in d.
   exact(transitive _ _ _ _ d room). }
 assert(rfit:le G(invoke Scope[a 2;redex a])C).
 { pose(d:=Workspace.pay G(invoke Scope[Var 0;ap(lam(Var 1)(Var 2))(Var 3)])v W ltac:(vm_compute;lia)fit).
   rewrite ArithmeticCallSyntax.invoke_subst in d;cbn [map]in d;rewrite !ArithmeticContextInsertionSyntax.binary_subst in d.
   exact(transitive _ _ _ _ d room). }
 pose(arg:=copy _ _ su).
 pose(fn:=ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode C S _ _ _ dst(copy _ _ sa)(copy _ _ st)lfit).
 apply and_intro;[exact(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode C S _ _ _ dst fn arg rfit)|].
 apply and_intro;[eapply (ArithmeticSubstitutionScope.scope_substitute G W C R S(a 2)Zero(a 7)(a 5)(a 12))|eapply (ArithmeticSubstitutionScope.scope_substitute G W C R S(a 2)Zero(a 7)(a 6)(a 13))];
 first[exact scope_room|exact raw|exact dst|apply zero|exact arg|pull old].
Qed.
Print Assumptions visible.
