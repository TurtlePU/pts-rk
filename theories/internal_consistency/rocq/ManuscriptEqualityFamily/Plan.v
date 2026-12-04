(** d, context, depth, successor code, domain, body, old and new argument,
    old and new result, domain sort and value, body sort and value. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Inductive step:=context|universe|function|fixed_function|reverse_argument|congruence|
 contract_old|contract_new|reverse_new|to_old_redex|to_old_value.
Definition op s:=match s with context=>RuleGraph.extend|universe=>RuleGraph.sort|function=>RuleGraph.abstraction|
 fixed_function=>RuleGraph.reflexivity_rule|reverse_argument|reverse_new=>RuleGraph.symmetry|congruence=>RuleGraph.application_eq|
 contract_old|contract_new=>RuleGraph.beta|to_old_redex|to_old_value=>RuleGraph.transitivity_rule end.
Definition fn(v:env):=lam(v 4)(v 5).
Definition red(v:env)u:=app(fn v)u.
Definition fields s (v:env):list term:=let d:=v 0 in let D:=v 1 in let n:=v 2 in let ds:=v 3 in
 let A:=v 4 in let B:=v 5 in let u:=v 6 in let u':=v 7 in let T:=v 8 in let T':=v 9 in
 let alpha:=v 10 in let i:=v 11 in let g:=v 12 in let j:=v 13 in let F:=fn v in let S:=U g in
 match s with
 |context=>[d;D;n;ds;A;alpha;i]
 |universe=>[ds;binary GExtend D A;Succ n;Zero;g;j]
 |function=>[d;D;n;ds;A;S;B;alpha;nc 0;i;Zero]
 |fixed_function=>[d;D;n;Zero;F;pi A S]
 |reverse_argument=>[d;D;n;Zero;u;u';A]
 |congruence=>[d;D;n;Zero;A;S;F;F;u';u;S]
 |contract_old=>[d;D;n;ds;A;S;B;u;alpha;nc 0;i;Zero;S;T]
 |contract_new=>[d;D;n;ds;A;S;B;u';alpha;nc 0;i;Zero;S;T']
 |reverse_new=>[d;D;n;Zero;red v u';T';S]
 |to_old_redex=>[d;D;n;Zero;T';red v u';red v u;S]
 |to_old_value=>[d;D;n;Zero;T';red v u;T;S]
 end.
Definition regs s v i:=nth i(fields s v)Zero.
Definition label s v:=RuleGraph.label(op s)(regs s v).
Definition kids s v:=RuleGraph.kids(op s)(regs s v).
Lemma fits G W v s (small:Workspace.small G v W):Workspace.small G(regs s v)(Workspace.price W).
Proof.
 intros idx. pose(field:=regs s Var idx).
 assert(size:ArithmeticTermTowerBounds.height field<=256).
 { unfold field,regs;destruct s;cbn [fields];do 14 (destruct idx as [|idx];[try (vm_compute;lia)|]);destruct idx;vm_compute;lia. }
 pose(cost:=Workspace.pay G field v W size small).
 replace (regs s v idx) with (subst_term v field);[exact cost|].
 unfold field,regs;destruct s;cbn [fields];
 do 14 (destruct idx as [|idx];[reflexivity|]);destruct idx;reflexivity.
Qed.
