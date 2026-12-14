(** The four original rule-11 slots, in the order stored in Children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticScopeConstructors
 ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticCallArguments ArithmeticTermTowerBounds
 ArithmeticHornInstanceSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).

Definition lambda (a:env) i := nth i [a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 8;a 9;a 10;a 11] Zero.
Definition subject (a:env) := binary TLam (a 4) (a 6).
Definition app (a:env) i := nth i [a 0;a 1;a 2;Zero;a 4;a 5;subject a;a 7;a 12] Zero.
Definition first (a:env) := tj (a 0) (a 1) (a 4) (U (a 8)).
Definition second (a:env) := tj (a 3) (ext (a 1) (a 4)) (a 5) (U (a 9)).
Definition third (a:env) := tj (a 3) (ext (a 1) (a 4)) (a 6) (a 5).
Definition fourth (a:env) := tj (a 0) (a 1) (a 7) (a 4).
Definition left (a:env) := RuleGraph.label RuleGraph.application (app a).
Definition right (a:env) := tj (a 0) (a 1) (a 13) (a 12).
Definition root (a:env) p f t u := RuleGraph.digit RuleGraph.beta a [p;f;t;u].
Definition ports W R (a:env) p f t u := And (row W R Tree[p;first a])
 (And (row W R Tree[f;second a]) (And (row W R Tree[t;third a]) (row W R Tree[u;fourth a]))).
Lemma ports_ren W R a p f t u v : rename_formula v (ports W R a p f t u) =
 ports (rename_term v W) (rename_term v R) (act v a) (rename_term v p) (rename_term v f) (rename_term v t) (rename_term v u).
Proof. unfold ports,first,second,third,fourth;cbn [rename_formula];rewrite !fact_rename;cbn [map].
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Local Ltac open_guards k rule h :=
 unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules rule
 ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac pull h := first[exact h|exact(and_left _ _ _ h)| let r:=constr:(and_right _ _ _ h) in pull r].
Lemma bounded G W R (a:env) (guard:derives G(RuleGraph.guard W R RuleGraph.beta a)):
 forall i, i<14 -> le G (a i) W.
Proof.
 open_guards RuleGraph.beta ArithmeticCheckerRules.rule_beta guard.
 assert (depth:derives G(row W R Natural[a 0;a 2])) by (pull guard).
 assert (ctx:derives G(row W R Context[a 2;a 1])) by (pull guard).
 assert (ds:derives G(row W R Natural[a 3;Succ(a 2)])) by (pull guard).
 assert (left_rank:derives G(row W R Natural[a 8;a 10])) by (pull guard).
 assert (right_rank:derives G(row W R Natural[a 9;a 11])) by (pull guard).
 assert (family:derives G(row W R Substitute[Zero;a 7;a 5;a 12])) by (pull guard).
 assert (body:derives G(row W R Substitute[Zero;a 7;a 6;a 13])) by (pull guard).
 assert (dom:derives G(row W R Scope[a 2;a 4])) by (pull guard).
 intros i bound;do 14 (destruct i as [|i];[multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>
 first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)|exact(Workspace.field _ _ _ _ _ 2 H)|exact(Workspace.field _ _ _ _ _ 3 H)] end|]);lia.
Qed.
Lemma scopes G W R Q S (a:env) (src:derives G(model W R(Succ W)))(dst:derives G(model Q S(Succ Q)))
 (room:le G(Workspace.price W)Q)(guard:derives G(RuleGraph.guard W R RuleGraph.beta a)):
 derives G(row Q S Scope[a 2;subject a]).
Proof.
 pose(fit:=bounded _ _ _ _ guard).
 pose(old:=Carriers.guards _ _ _ _ _ _ _ src dst
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)room)guard).
 open_guards RuleGraph.beta ArithmeticCheckerRules.rule_beta old.
 pose(v:=fun i=>nth i[a 2;a 4;a 6]Zero).
 assert(bounds:Workspace.small G v W).
 { intros [|[|[|i]]];cbn[v nth];first[apply fit;lia|destruct i;apply zero]. }
 eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode Q S (a 2) (a 4) (a 6));
 [exact dst|pull old|pull old|].
 pose(b:=Workspace.pay G(invoke Scope[Var 0;binary TLam(Var 1)(Var 2)])v W ltac:(vm_compute;lia)bounds).
 rewrite ArithmeticCallSyntax.invoke_subst in b;cbn [map] in b;rewrite ArithmeticContextInsertionSyntax.binary_subst in b.
 exact(transitive _ _ _ _ b room).
Qed.
Lemma locals G W R (a:env)(guard:derives G(RuleGraph.guard W R RuleGraph.beta a)):
 (Workspace.small G(lambda a)(Board.b W)*Workspace.small G(app a)(Board.b W))%type.
Proof.
 pose(fit:=bounded _ _ _ _ guard). pose(inc:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(v:=fun i=>nth i[a 4;a 6]Zero).
 assert(bounds:Workspace.small G v W).
 { intros [|[|i]];cbn[v nth];first[apply fit;lia|destruct i;apply zero]. }
 pose(b:=Workspace.pay G(binary TLam(Var 0)(Var 1))v W ltac:(vm_compute;lia)bounds).
 rewrite ArithmeticContextInsertionSyntax.binary_subst in b.
 assert(cap:le G(subject a)(Board.b W)).
 { exact(transitive _ _ _ _ b(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G W)). }
 split;intro i;unfold lambda,app;do 11 (destruct i as [|i];[cbn[nth];first[exact cap|apply zero|eapply transitive;[apply fit;lia|exact inc]]|]);
 destruct i;apply zero.
Qed.
Lemma guards G Q S (a:env)(g:derives G(RuleGraph.guard Q S RuleGraph.beta a))(sc:derives G(row Q S Scope[a 2;subject a])):
 (derives G(RuleGraph.guard Q S RuleGraph.abstraction(lambda a))*derives G(RuleGraph.guard Q S RuleGraph.application(app a)))%type.
Proof.
 open_guards RuleGraph.beta ArithmeticCheckerRules.rule_beta g.
 split;unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_lambda
 ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;
 repeat(apply and_intro;[first[exact sc|pull g]|]);apply eq_reflexivity.
Qed.
Print Assumptions guards.
