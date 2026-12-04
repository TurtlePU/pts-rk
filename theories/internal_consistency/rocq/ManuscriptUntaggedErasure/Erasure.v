From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticArgumentPruning ArithmeticNumericEnvelopes ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceCoherence Require Untagged UntaggedNodes UntaggedView.
From ManuscriptUntaggedErasure Require Import Window Services ChurchScope ErasureStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
From ManuscriptSourceCoherence Require UntaggedFunction.
From ManuscriptUntaggedErasure Require Import Leaves Join.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Definition task e x n v:=Imp(sc(e 1)(e 2)n x)(Imp(Untagged.row(e 3)(e 4)x v)(result e n x v)).
Definition schema (_:bool):=task(fun j=>Var(3+j))(Var 2)(Var 0)(Var 1).
Lemma instance_at e x b a:instance 2 schema b e x a=task e x(a 0)(a 1).
Proof. unfold instance,schema,task,sc,Untagged.row;cbn [subst_formula];rewrite !fact_subst,result_sub;reflexivity. Qed.
Lemma bounded_task b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply Window.small]]. Qed.
Lemma read_at G e x n v (M:derives G(models e))(I:derives G(at_index(both 2 schema)e x))
 (S:derives G(sc(e 1)(e 2)n x))(T:derives G(Untagged.row(e 3)(e 4)x v)):derives G(result e n x v).
Proof.
 pose(a:=fun i=>nth i[n;v]Zero).
 assert(Bd:forall i,i<2->derives G(Le(a i)(e 0))).
 { intros [|[|j]] h;try lia.
   - eapply transitive;[exact(Payment.within _ _ _ _ _ 0 S)|take M].
   - eapply transitive;[exact(Payment.within _ _ _ _ _ 1 T)|take M]. }
 pose proof(BoundedWalk.read G 2 schema true e x a I Bd)as H;rewrite instance_at in H;exact(imp_elim _ _ _(imp_elim _ _ _ H S)T).
Qed.
Lemma child G e parent x n v (M:derives G(models e))(I:derives G(past(both 2 schema)e parent))
 (lt:derives G(Le(Succ x)parent))(S:derives G(sc(e 1)(e 2)n x))(T:derives G(Untagged.row(e 3)(e 4)x v)):
 derives G(result e n x v).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I lt)as h;rewrite prop_inst in h;exact(read_at _ _ _ _ _ M h S T). Qed.
Lemma binary G e q parent n x y v (M:derives G(models e))(I:derives G(past(both 2 schema)e parent))
 (key:derives G(Eq(binary(tag q)x y)parent))(S:derives G(sc(e 1)(e 2)n(binary(tag q)x y)))
 (T:derives G(Untagged.row(e 3)(e 4)(binary(tag q)x y)v)):derives G(result e n(binary(tag q)x y)v).
Proof.
 eapply(UntaggedNodes.binary_node _ _ _ q _ _ _ _ (tags _ _ M) T).
 intros J f a b move left right shape.
 pose proof(move _ M)as F;rewrite models_ren in F. pose proof(move _ I)as ih;rewrite past_ren in ih.
 pose proof(move _ S)as sc0;rewrite sc_ren,ArithmeticBinaryConstructors.binary_rename in sc0.
 pose proof(move _ key)as top;cbn [rename_formula]in top;rewrite ArithmeticBinaryConstructors.binary_rename in top.
 pose(vs:=fun i=>nth i[rn f n;rn f x;rn f y;a;b]Zero).
 rewrite result_ren,ArithmeticBinaryConstructors.binary_rename;eapply Window.change;[apply eq_reflexivity|exact shape|].
 apply(Join.both_rows J(act f e) q vs).
 - exact(and_intro _ _ _ F(and_intro _ _ _ sc0(and_intro _ _ _ left right))).
 - pose(scoped:=ArithmeticScopeViews.node_children J q _ _ _ _ _(source_raw _ _ F)sc0).
   eapply(child _ _ _ _ _ _ F ih);[eapply right_equality;[exact top|apply ArithmeticBinaryConstructors.first_bound]|exact(l _ _ _ scoped)|exact left].
 - pose(scoped:=ArithmeticScopeViews.node_children J q _ _ _ _ _(source_raw _ _ F)sc0).
   eapply(child _ _ _ _ _ _ F ih);[eapply right_equality;[exact top|apply ArithmeticBinaryConstructors.second_bound]|exact(r _ _ _ scoped)|exact right].
Qed.
Lemma step G e x n v (M:derives G(models e))(I:derives G(past(both 2 schema)e x))
 (S:derives G(sc(e 1)(e 2)n x))(T:derives G(Untagged.row(e 3)(e 4)x v)):derives G(result e n x v).
Proof.
 eapply(RawViews.open_scope _ _ _ _ _ _ (source_raw _ _ M) S);intros J f move q a b key parts.
 pose proof(move _ M)as F;rewrite models_ren in F. pose proof(move _ I)as ih;rewrite past_ren in ih.
 pose proof(move _ T)as t;rewrite UntaggedView.row_ren in t. pose proof(move _ S)as s;rewrite sc_ren in s.
 pose(row:=UntaggedFunction.same_input _ _ _ _ _ _ (symmetry _ _ _ key)t).
 pose(scope:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ key)s).
 rewrite result_ren;eapply Window.change;[exact key|apply eq_reflexivity|].
 destruct q.
 - eapply Window.change;[apply eq_reflexivity|exact(UntaggedNodes.literal_leaf _ _ _ false _ _ (tags _ _ F) row)|].
   exact(Leaves.sort_row _ (act f e)_ _ b F scope parts).
 - eapply Window.change;[apply eq_reflexivity|exact(UntaggedNodes.literal_leaf _ _ _ true _ _ (tags _ _ F) row)|].
   exact(Leaves.variable _ (act f e)_ _ b F scope parts).
 - exact(binary J(act f e)ArithmeticBinaryConstructors.PiNode _ _ _ _ _ F ih key scope row).
 - exact(binary J(act f e)ArithmeticBinaryConstructors.LamNode _ _ _ _ _ F ih key scope row).
 - exact(binary J(act f e)ArithmeticBinaryConstructors.AppNode _ _ _ _ _ F ih key scope row).
Qed.
Lemma point G e x b (F:derives G(subst_formula e(models Var)))(I:derives G(past(both 2 schema)e x)):
 derives G(instance 2 schema b e x Var).
Proof. rewrite models_sub in F;rewrite instance_at;apply imp_intro,imp_intro;eapply step;
 [apply under,under;exact F|apply under,under;exact I|apply under,here|apply here]. Qed.
Definition job W R V H U P S K i:=nth i[Add W V;W;R;V;H;U;P;S;K]Zero.
Theorem from_rows G W R V H U P S K n x v
 (src:derives G(old W R))(zero_tags:derives G(Untagged.table V H))
 (receiver:derives G(old U P))(six:derives G(TypingProgram.model S P(Succ U)K))
 (raw_room:derives G(Le(width W V)U))(six_room:derives G(Le(width W V)S))
 (scoped:derives G(sc W R n x))(tagged:derives G(Untagged.row V H x v)):
 derives G(result(job W R V H U P S K)n x v).
Proof.
 pose(e:=job W R V H U P S K).
 assert(M:derives G(models e)).
 { exact(and_intro _ _ _ src(and_intro _ _ _ zero_tags(and_intro _ _ _ receiver(and_intro _ _ _ six
   (and_intro _ _ _(ArithmeticAdditionCancellation.extend_right G W V)(and_intro _ _ _(ArithmeticDigitBounds.extend_left G W V)
   (and_intro _ _ _ raw_room six_room))))))). }
 assert(F:derives G(subst_formula e(models Var)))by(rewrite models_sub;exact M).
 pose proof(all_elim _ _ x(BoundedWalk.all 2 schema(models Var) bounded_task point G e F))as I;rewrite prop_inst in I.
 exact(read_at _ _ _ _ _ M I scoped tagged).
Qed.
Print Assumptions from_rows.
