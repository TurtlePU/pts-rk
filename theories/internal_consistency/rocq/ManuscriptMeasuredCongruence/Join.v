(** Convert the newly constructed right application to the left classifier.
    The two application proofs use their independently selected operators. *)
From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptMeasuredCongruence Require Board Rows Children.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph CutCollect CutEmit CutState CutRequests.
From ManuscriptFormationOperator Require Side.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation root a p r:=(RuleGraph.digit node a[p;r]).
Section Writing.
Context {G W R lo out a p r} (source:derives G(model W R(Succ W)))
 (parent:derives G(fact R(Succ W)Tree[root a p r;RuleGraph.label node a]))
 (gd:derives G(Rows.src W R a))(fund:derives G(Ports.ticket W R lo out node a[p;r])).
Context {e z dest}(D:Board.world G e z dest)(inc:le G(Workspace.price lo)z).
Local Notation t:=(Children.child_height p r).
Local Notation c:=(root a p r).
Local Notation low:=(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G lo)inc).
Local Notation oldcap:=(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 parent)(and_left _ _ _ fund)).
Local Notation guards:=(Children.guards source gd fund D low).
Lemma original_field i (v:i<11)(live:i<>3):le G(a i)lo.
Proof. exact(transitive _ _ _ _ (Rows.bounded _ _ _ _ gd i v live)(and_left _ _ _ fund)). Qed.
Lemma call_fit:le G(Rows.call a true)z.
Proof.
 pose(args:=fun i=>match i with 0=>a 7|_=>a 9 end).
 eapply transitive;[|exact inc].
 exact(Workspace.pay G(binary TApp (Var 0)(Var 1))args lo ltac:(vm_compute;lia)
   ltac:(intros [|i];apply original_field;lia)).
Qed.
Lemma call_scope:derives G(row e Scope[a 2;Rows.call a true]).
Proof.
 pose(args:=fun i=>nth i[a 2;a 7;a 9]Zero).
 assert(fit:Workspace.small G args lo)by(intros [|[|[|i]]];cbn[args nth];first[apply original_field;lia|destruct i;apply zero]).
 apply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ (a 2)(a 7)(a 9)(Board.raw _ _ _ _ D)
  (Rows.scope_op _ _ _ _ true guards)(Rows.scope_arg _ _ _ _ true guards)).
 eapply transitive;[exact(Workspace.pay G(invoke Scope[Var 0;binary TApp(Var 1)(Var 2)])args lo ltac:(vm_compute;lia)fit)|].
 exact(transitive _ _ _ _ inc(snd(fst(Board.input _ _ _ _ D)))).
Qed.
Theorem finish Y g j h
 (new_bound:le G Y z)(g_bound:le G g z)(j_bound:le G j z)
 (cut:derives G(Rows.sub(e 5)(e 6)(a 9)(a 5)Y))
 (ns:derives G(row e Scope[a 2;Y]))(os:derives G(row e Scope[a 2;a 10]))
 (num:derives G(row e Natural[g;j]))
 (room:le G(Succ t)h)(paid:le G(Succ h)c)
 (family:derives G(CutState.answer e(ej(a 0)(a 1)Y(a 10)(U g))h)):
 derives G(PacketSchedule.packet Joint.joint dest c(RuleGraph.label node a)).
Proof.
 pose(left:=Children.application source parent gd fund D low false (a 10)(transitive _ _ _ _ (original_field 10 ltac:(lia)ltac:(lia))low)(Rows.old_cut _ _ _ _ guards)).
 pose(right:=Children.application source parent gd fund D low true Y new_bound cut).
 pose(cz:=transitive _ _ _ _ oldcap low).
 pose(cq:=transitive _ _ _ _ cz(snd(fst(Board.input _ _ _ _ D)))).
 pose(hw:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ paid)cq).
 pose(right':=CutRequests.retarget _ _ _ _ _ _ (eq_reflexivity _ _)room hw right).
 set(v:=Rows.cast a Y g j).
 assert(small:Workspace.small G v(e 7)).
 { intros i;eapply transitive;[|exact(Board.loc D)].
   destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];unfold v,Rows.cast;cbn[nth];
   first[exact call_fit|exact new_bound|exact g_bound|exact j_bound|apply zero|
   eapply transitive;[apply original_field;lia|exact low]|destruct i;apply zero]. }
 assert(written:derives G(CutState.answer e(tj(a 0)(a 1)(Rows.call a true)(a 10))c)).
 { apply(CutEmit.replay G e RuleGraph.conversion v h c(Board.tables D)small paid(transitive _ _ _ _ cz(Board.clock D))
    (Rows.conversion _ _ _ _ _ _ _ guards call_scope ns os num)(eq_reflexivity _ _)).
   intros [|[|i]] label slot;try(destruct i;discriminate);inversion slot;subst;assumption. }
 pose(lc:=CutRequests.retarget _ _ _ _ _ _ (eq_reflexivity _ _)(transitive _ _ _ _ room(ArithmeticCallBounds.forget_successor _ _ _ paid))cq left).
 exact(Joint.equality _ _ _ _ _ _ _ _ (Board.save _ _ _ _ _ _ D lc)(Board.save _ _ _ _ _ _ D written)).
Qed.
End Writing.
Print Assumptions finish.
