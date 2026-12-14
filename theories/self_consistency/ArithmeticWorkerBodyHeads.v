(** Pay for the literal queries of a generated beta step in the same worker
    and normal tables. The 90 rows are reserved once, above the output-data
    digit. Components of the generated lambda and product retain their
    smaller input bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticFusedIdentityLimit
 ArithmeticFusedWorkerStep ArithmeticFusedWorkerRow ArithmeticTermTowerBounds ArithmeticTowerFixedIteration
 ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticTowerRowSyntax ArithmeticWorkerBodyReserve ArithmeticWorkerBodyEnvironment
 ArithmeticInductionSyntax ArithmeticTypedSingleSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedBetaReset
 ArithmeticAdditionCancellation.
Module ArithmeticWorkerBodyHeads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedWorkerStep.ArithmeticFusedWorkerStep ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits.

Inductive call:=subject_sub | classifier_sub | application | subject_replace | classifier_replace | result_type | enclosing_replace.
Definition head (c:call) (s:nat->term):=
 let q:=s 0 in let n:=s 1 in let D:=s 2 in let Ann:=s 3 in let t:=s 4 in let C:=s 5 in
 let U:=s 6 in let E:=s 7 in let f:=s 8 in let u:=s 9 in let B:=s 10 in
 let env:=binary GExtend (ArithmeticFusedIdentityLimit.bound n) U in
 match c with
 | subject_sub=>sub q n t U B | classifier_sub=>sub q n C U B | application=>app q n Ann t U B
 | subject_replace=>ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [q;n;env;t;B]
 | classifier_replace=>ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [q;n;env;C;B]
 | result_type=>ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;B;B]
 | enclosing_replace=>ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;B]
 end.

Lemma head_subst c s : subst_term s (head c Var)=head c s.
Proof.
 destruct c;unfold head,sub,app,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];
 rewrite ?ArithmeticContextInsertionSyntax.binary_subst,?ArithmeticFusedIdentityLimit.bound_subst;reflexivity.
Qed.
Lemma head_height c : height (head c Var)<=90.
Proof. destruct c;vm_compute;lia. Qed.
Definition head_bound G c s B (values:forall j,derives G (Le (s j) B)) :
 derives G (Le (head c s) (iterate 90 B)).
Proof.
 pose proof (expression_bound (head c Var) G s B values) as H;rewrite head_subst in H.
 eapply transitive;[exact H|apply height_monotone,head_height].
Defined.

Definition package N J B q n D Ann t C U E f u:=
 And (And (Le t J) (Le C J))
  (And (guards N B q n Ann t C U) (And (reset_room N B q n D t C U)
   (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;B]) (worker_bound N)))).

Definition at_rows G h M b T i B Z N J q n D Ann t A C U E f u
 (seg:derives G (segment h M b T)) (space:derives G (Le (advance 90 i) h))
 (base:derives G (digitF T b i B)) (top:derives G (digitF T b (advance 90 i) Z))
 (worker:derives G (Le Z (worker_bound N))) (normal:derives G (Le Z (normal_bound N)))
 (smaller:derives G (Le J B)) (lam:derives G (Le (binary TLam Ann t) J)) (pi:derives G (Le (binary TPi A C) J))
 (rank:derives G (Le q B)) (scope:derives G (Le n B)) (ctx:derives G (Le D B))
 (arg:derives G (Le U B)) (env:derives G (Le E B)) (source:derives G (Le (binary TApp f u) B)) :
 derives G (package N J B q n D Ann t C U E f u).
Proof.
 pose proof (repeated 90 G h M b T i Z B seg space top base) as EQ.
 assert (left:forall tag a d K,derives G (Le (binary tag a d) K)->derives G (Le a K)).
 { intros tag a d K H;eapply transitive;[|exact H];exact (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G tag a d)). }
 assert (right:forall tag a d K,derives G (Le (binary tag a d) K)->derives G (Le d K)).
 { intros tag a d K H;eapply transitive;[|exact H];exact (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G tag a d)). }
 pose proof (right _ _ _ _ lam) as body;pose proof (right _ _ _ _ pi) as classifier.
 pose (s:=fun j=>nth j [q;n;D;Ann;t;C;U;E;f;u;B] Zero).
 assert (values:forall j,derives G (Le (s j) B)).
 { intros [|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]];cbn [s nth];try assumption.
   - eapply transitive;[eapply left;exact lam|exact smaller].
   - exact (transitive _ _ _ _ body smaller).
   - exact (transitive _ _ _ _ classifier smaller).
   - eapply left;exact source.
   - eapply right;exact source.
   - apply reflexive.
   - destruct j;apply ArithmeticOrderDeductions.zero. }
 assert (price:forall c,derives G (Le (head c s) Z)).
 { intro c;eapply right_equality;[apply symmetry;exact EQ|apply head_bound;exact values]. }
 assert (W:forall c,derives G (Le (head c s) (worker_bound N))) by (intro c;eapply transitive;[apply price|exact worker]).
 unfold package;apply and_intro;[apply and_intro;assumption|apply and_intro].
 - apply and_intro;[exact (W subject_sub)|apply and_intro;[exact (W classifier_sub)|exact (W application)]].
 - apply and_intro;[|exact (W enclosing_replace)].
   apply and_intro;[exact (transitive _ _ _ _ body smaller)|apply and_intro;[exact (transitive _ _ _ _ classifier smaller)|]].
   apply and_intro;[exact (W subject_replace)|apply and_intro;[exact (W classifier_replace)|]].
   eapply transitive;[exact (price result_type)|exact normal].
Defined.
(** The generated rank drop. i is the entering data index, k the reserved
    output-data index. The newly allocated environment uses the digit at
    jump R i. Both recursive results and their table heads use the original
    supplied segment. *)
Definition beta_at_rows G H h M b T R i k w J B Z q n D Ann t A C U E f u av bv
 (HS:derives G (segment h M b T)) (HR:derives G (Le (ArithmeticWorkerBodyReserve.room R i (Succ q)) k))
 (top_room:derives G (Le (advance 90 k) h))
 (DW:derives G (digitF T b i w)) (DJ:derives G (digitF T b (ArithmeticWorkerBodyReserve.jump R i) J))
 (DB:derives G (digitF T b k B)) (DZ:derives G (digitF T b (advance 90 k) Z))
 (worker:derives G (Le Z (worker_bound (ArithmeticTypedSingleSetup.target H))))
 (normal:derives G (Le Z (normal_bound (ArithmeticTypedSingleSetup.target H))))
 (lam:derives G (Le (binary TLam Ann t) J)) (pi:derives G (Le (binary TPi A C) J))
 (scope:derives G (Le n w)) (ctx:derives G (Le D w)) (domain:derives G (Le A w)) (arg:derives G (Le U w))
 (rank:derives G (Le q B)) (env:derives G (Le E B)) (subject:derives G (Le (binary TApp f u) B))
 (IH:derives G (ArithmeticInductionSyntax.before (ArithmeticFusedWorkerRow.property
   (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) J B) (Succ q)))
 (HM:derives G (ArithmeticTypedSingleSetup.conditions H))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) n D U A))
 (HL:derives G (ArithmeticFusedBetaReset.lower H q n D Ann t A C U av bv)) :
 derives G (And (completed (ArithmeticTypedSingleSetup.target H) B q n D Ann t C U)
  (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;B])
   (worker_bound (ArithmeticTypedSingleSetup.target H)))).
Proof.
 assert (KH:derives G (Le k h)).
 { eapply transitive;[|exact top_room];eapply right_equality;[apply symmetry,advance_add|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticWorkerBodyReserve.index_limit _ _ _ _ _ (ArithmeticWorkerBodyReserve.next_room _ _ _ _ _ HR)) as JK.
 pose proof (ArithmeticWorkerBodyEnvironment.digit_order G h M b T _ _ J B HS JK KH DJ DB) as JB.
 pose proof (ArithmeticWorkerBodyEnvironment.digit_order G h M b T _ _ w B HS
  (ArithmeticWorkerBodyReserve.index_limit _ _ _ _ _ HR) KH DW DB) as WB.
 pose proof (ArithmeticWorkerBodyReserve.grow G h M b T R i w J _ HS (transitive _ _ _ _ JK KH) DW DJ
  (ArithmeticWorkerBodyReserve.data G n D A U w scope ctx domain arg)) as BL.
 pose proof (at_rows G h M b T k B Z (ArithmeticTypedSingleSetup.target H) J q n D Ann t A C U E f u
  HS top_room DB DZ worker normal JB lam pi rank (transitive _ _ _ _ scope WB)
  (transitive _ _ _ _ ctx WB) (transitive _ _ _ _ arg WB) env subject) as P.
 apply and_intro;[|do 3 eapply and_right;exact P].
 apply (consume G H J B q n D Ann t A C U av bv);[exact IH|exact HM|eapply and_left;eapply and_right;exact P|
  eapply and_left;do 2 eapply and_right;exact P|exact BL|eapply and_left;exact P|exact TU|exact HL].
Defined.
End ArithmeticWorkerBodyHeads.
Print Assumptions ArithmeticWorkerBodyHeads.head_bound.
Print Assumptions ArithmeticWorkerBodyHeads.at_rows.
Print Assumptions ArithmeticWorkerBodyHeads.beta_at_rows.
