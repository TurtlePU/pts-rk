(** Original checker registers. The codomain reflexivity for rule 13 is
    formed in the source extension, before symmetry reverses the products. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).

(** d, D, n, ds, A, A', B, B', t, t', alpha, beta, their decoded
    values, and the chosen product grade code and its decoded value. *)
Inductive step:=base_sort|left_pi|right_pi|right_lambda|body_refl|product_path|reverse_path|cast_right.
Definition op s:=match s with
 |base_sort=>RuleGraph.sort|left_pi|right_pi=>RuleGraph.product
 |right_lambda=>RuleGraph.abstraction|body_refl=>RuleGraph.reflexivity_rule
 |product_path=>RuleGraph.product_eq|reverse_path=>RuleGraph.symmetry|cast_right=>RuleGraph.conversion end.
Definition fields s(v:env):list term:=
 let d:=v 0 in let D:=v 1 in let n:=v 2 in let ds:=v 3 in
 let A:=v 4 in let A':=v 5 in let B:=v 6 in let B':=v 7 in let t':=v 9 in
 let a:=v 10 in let b:=v 11 in let i:=v 12 in let j:=v 13 in let g:=v 14 in let k:=v 15 in
 match s with
 |base_sort=>[d;D;n;Zero;g;k]
 |left_pi=>[d;D;n;ds;A;B;a;b;i;j;k;g]
 |right_pi=>[d;D;n;ds;A';B';a;b;i;j;k;g]
 |right_lambda=>[d;D;n;ds;A';B;t';a;b;i;j]
 |body_refl=>[ds;ext D A;Succ n;Zero;B;U b]
 |product_path=>[d;D;n;ds;A;A';B;B;a;b;i;j;k;g]
 |reverse_path=>[d;D;n;Zero;pi A B;pi A' B;U g]
 |cast_right=>[d;D;n;Zero;lam A' t';pi A' B;pi A B;g;k]
 end.
Definition regs s v i:=nth i(fields s v)Zero.
Definition label s v:=RuleGraph.label(op s)(regs s v).
Definition kids s v:=RuleGraph.kids(op s)(regs s v).
Lemma fits G W v s (small:Workspace.small G v W):Workspace.small G(regs s v)(Workspace.price W).
Proof.
 intros i;set(field:=regs s Var i).
 assert(fee:ArithmeticTermTowerBounds.height field<=256).
 { unfold field,regs;destruct s;cbn [fields];do 14(destruct i as [|i];[try(vm_compute;lia)|]);destruct i;vm_compute;lia. }
 pose(cost:=Workspace.pay G field v W fee small).
 replace(regs s v i)with(subst_term v field);[exact cost|].
 unfold field,regs;destruct s;cbn[fields];do 14(destruct i as [|i];[reflexivity|]);destruct i;reflexivity.
Qed.
