(** Substitution on a zero-rank product retains the two rank constants
    and uses the actual lifted replacement on the right. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Payment.
From ManuscriptArithmeticPass Require Import Workspace DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require Import Untagged UntaggedNodes SubstituteView.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticNumericConstructors
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rank0:=(TypingProgram.sort(nc 0)).
Local Abbreviation ranks:=(TypingProgram.ap rank0 rank0).
Lemma address G B U k v s t (K:derives G(Le k B))(V:derives G(Le v B))(S:derives G(Le s B))(T:derives G(Le t B))
 (fits:derives G(Le(Workspace.price B)U)):derives G(Le(invoke Substitute[k;v;s;t])U).
Proof.
 pose(a:=fun i=>nth i[k;v;s;t]Zero).
 eapply transitive;[|exact fits].
 pose proof(Workspace.pay G (invoke Substitute[Var 0;Var 1;Var 2;Var 3])a B ltac:(vm_compute;lia)
 ltac:(intros [|[|[|[|i]]]];first[exact K|exact V|exact S|exact T|destruct i;apply zero]))as A.
 rewrite ArithmeticCallSyntax.invoke_subst in A;exact A.
Qed.
Theorem joined G q B U P k v w a b x y (M:derives G(model U P(Succ U)))
 (fits:derives G(Le(Workspace.price B)U))(K:derives G(Le k B))(V:derives G(Le v B))
 (old:derives G(Le(Untagged.target(mode_shape q)a b)B))(new:derives G(Le(Untagged.target(mode_shape q)x y)B))
 (guard:derives G(fact P(Succ U)Code[v]))(lifted:derives G(ArithmeticSubstitutionBinaryConstructors.link q P(Succ U)v w))
 (L:derives G(graph U P k v a x))(R:derives G(graph U P(next q k)w b y)):
 derives G(graph U P k v(Untagged.target(mode_shape q)a b)(Untagged.target(mode_shape q)x y)).
Proof.
 pose(full:=address G B U k v _ _ K V old new fits).
 destruct q;[|exact(ArithmeticSubstitutionConstructors.node _ LamNode _ _ _ _ _ _ _ _ _ M lifted L R full)|
 exact(ArithmeticSubstitutionConstructors.node _ AppNode _ _ _ _ _ _ _ _ _ M lifted L R full)].
 assert(left:forall a b,derives G(Le(TypingProgram.prod(nc 0)(nc 0)a b)B)->derives G(Le(TypingProgram.ap ranks a)B))
 by(intros l r bound;eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (first_bound G TPi (TypingProgram.ap ranks l) r))|exact bound]).
 pose(A:=left _ _ old);pose(Y:=left _ _ new).
 assert(prefix:derives G(Le ranks B))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (first_bound G TApp ranks a))|exact A]).
 assert(rank:derives G(Le rank0 B))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (first_bound G TApp rank0 rank0))|exact prefix]).
 assert(natfit:derives G(Le(invoke Natural[nc 0;Zero])U)).
 { eapply transitive;[|exact fits];pose proof(Workspace.pay G (invoke Natural[nc 0;Zero]) (fun _=>Zero) B
   ltac:(vm_compute;lia) (fun _=>zero _ _))as F;exact F. }
 pose(z:=ArithmeticNumericConstructors.zero G U P M natfit).
 pose(s:=ArithmeticSubstitutionConstructors.copy G false U P k v (nc 0) Zero M guard z (eq_reflexivity _ _)
 (address _ _ _ _ _ _ _ K V rank rank fits)).
 pose(id:=eq_reflexivity G v).
 pose(h:=ArithmeticSubstitutionConstructors.node G AppNode U P k v v _ _ _ _ M id s s (address _ _ _ _ _ _ _ K V prefix prefix fits)).
 pose(d:=ArithmeticSubstitutionConstructors.node G AppNode U P k v v _ _ _ _ M id h L (address _ _ _ _ _ _ _ K V A Y fits)).
 exact(ArithmeticSubstitutionConstructors.node G PiNode U P k v w _ _ _ _ M lifted d R full).
Qed.
Print Assumptions joined.
