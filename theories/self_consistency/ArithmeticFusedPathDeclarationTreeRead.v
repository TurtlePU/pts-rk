(** Substituting a variable into an application-free binder tree preserves
    membership of the actual readback result in the same finite grammar.
    Every binder uses the variable produced by its own original Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticShiftVariableShape ArithmeticFusedPathDeclarationTreeReadClock ArithmeticFusedPathDeclarationTreeReadLeaves
 ArithmeticTypedSourcePackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticCallBounds ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationTreeRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module A:=ArithmeticBinderSkeletonGrammar.ArithmeticBinderSkeletonGrammar. Module B:=ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module C:=ArithmeticFusedPathDeclarationTreeReadClock.ArithmeticFusedPathDeclarationTreeReadClock. Module L:=ArithmeticFusedPathDeclarationTreeReadLeaves.ArithmeticFusedPathDeclarationTreeReadLeaves.
Local Abbreviation before:=ArithmeticInductionSyntax.before. Local Abbreviation rn:=rename_term. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Abbreviation var:=(unary TVar). Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition under_shift G Q X n k name u t raw h z (mq:derives G(conditions Q))(earlier:derives G(C.at_code Q X t))
 (size:derives G(Le t(normal_bound Q)))(keep:derives G(mem X t))(shift:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Shift[Zero;var name;u]))
 (op:derives G(row Q n k u t raw h z)):derives G(mem X z).
Proof.
 pose(choice:=ArithmeticShiftVariableShape.variable_view G _ _ Zero name u(original_model _ _ mq)shift).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact choice];unfold ArithmeticQuantifierBlocks.raise.
 pose(f:=fun i=>1+i). match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(syntax_bound Q)F);pose(eq:=here K F)end.
 rewrite ArithmeticFiniteSetActions.member_rename. pose proof(m _ op)as read;rewrite ArithmeticCapturedBinderRows.row_ren in read.
 eapply(C.use J(rename_parameters f Q)(rn f X)(rn f t)(rn f n)(rn f k)(Var 0)(rn f raw)(rn f h)(rn f z));[take m earlier C.at_ren|exact(m _ size)|take m keep ArithmeticFiniteSetActions.member_rename|].
 assert(sh:derives J(Eq(rn f u)(var(Var 0))))by exact eq. apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ read)];eqs|exact(and_right _ _ _ read)].
Qed.
Definition bind G Q X t n k name raw h z flag U B0 (mq:derives G(conditions Q))(model:derives G(A.model(normal_bound Q)X))(ih:derives G(before(C.property Q X)t))
 (size:derives G(Le t(normal_bound Q)))(kept:derives G(mem X t))(op:derives G(row Q n k(var name)t raw h z))(shape:derives G(Eq t(binder flag U B0))):derives G(mem X z).
Proof.
 pose(bs:=left_equality _ _ _ _ shape size).
 assert(left:derives G(Le(Succ U)t))by(eapply right_equality;[apply symmetry;exact shape|destruct flag;apply B.first_bound]).
 assert(right:derives G(Le(Succ B0)t))by(eapply right_equality;[apply symmetry;exact shape|destruct flag;apply B.second_bound]).
 pose(bu:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ left)size). pose(bv:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ right)size).
 pose(children:=ArithmeticBinderSkeletonSyntax.member_eq _ _ _ _ shape kept).
 assert(both:derives G(ArithmeticBinderSkeletonSyntax.children X U B0))by
 (destruct flag;[exact(A.classify G(normal_bound Q)X B.LamNode U B0 model bu bv children)|exact(A.classify G(normal_bound Q)X B.PiNode U B0 model bu bv children)]).
 pose(small:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ op)).
 pose(fitu:=C.child _ _ _ _ _ ih left). pose(fitb:=C.child _ _ _ _ _ ih right).
 eapply(ArithmeticCapturedBinderRows.project G Q flag n k(var name)t U B0 raw h z _ mq shape op).
 intros J g ur dr br dh db a b m _ out _ shift first second;rewrite ArithmeticFiniteSetActions.member_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in first,shift.
 pose(P:=rename_parameters g Q).
 assert(ku:derives J(mem(rn g X)a))by(eapply(C.use J P(rn g X)(rn g U)(rn g n)(rn g k)(rn g name)dr dh a);[take m fitu C.at_ren|exact(m _ bu)|take m (and_left _ _ _ both) ArithmeticFiniteSetActions.member_rename|exact first]).
 assert(kb:derives J(mem(rn g X)b))by(eapply(under_shift J P(rn g X)(Succ(rn g n))(Succ(rn g k))(rn g name)ur(rn g B0)br db b);[take m mq conditions_rename|take m fitb C.at_ren|exact(m _ bv)|take m (and_right _ _ _ both) ArithmeticFiniteSetActions.member_rename|exact shift|exact second]).
 eapply ArithmeticBinderSkeletonSyntax.member_eq;[apply symmetry;exact out|].
 assert(bound:derives J(Le(binder flag a b)(A.width(normal_bound P))))by(eapply left_equality;[exact out|exact(transitive _ _ _ _ (m _ small)(L.capacity J(normal_bound P)))]).
 destruct flag;[apply(A.binder_member J(normal_bound P)(rn g X)true a b)|apply(A.binder_member J(normal_bound P)(rn g X)false a b)];first[take m model A.model_rename|exact ku|exact kb|exact bound].
Qed.
Definition step G Q X t n k name raw h z (mq:derives G(conditions Q))(model:derives G(A.model(normal_bound Q)X))(ih:derives G(before(C.property Q X)t))
 (size:derives G(Le t(normal_bound Q)))(kept:derives G(mem X t))(op:derives G(row Q n k(var name)t raw h z)):derives G(mem X z).
Proof.
 eapply(L.cases G(normal_bound Q)X t _ model size kept).
 - intros J g flag a m shape;rewrite ArithmeticFiniteSetActions.member_rename.
   eapply(L.leaf J(rename_parameters g Q)(rn g X)(rn g n)(rn g k)(rn g name)(rn g t)(rn g raw)(rn g h)(rn g z)flag a);
   [take m mq conditions_rename|take m model A.model_rename|pose proof(m _ op)as rr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in rr;exact rr|exact shape].
 - intros J g flag a b m shape;rewrite ArithmeticFiniteSetActions.member_rename.
   eapply(bind J(rename_parameters g Q)(rn g X)(rn g t)(rn g n)(rn g k)(rn g name)(rn g raw)(rn g h)(rn g z)flag a b);
   [take m mq conditions_rename|take m model A.model_rename|pose proof(m _ ih)as i;rewrite ArithmeticInductionSyntax.before_rename,C.prop_ren in i;exact i|exact(m _ size)|take m kept ArithmeticFiniteSetActions.member_rename|
    pose proof(m _ op)as rr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in rr;exact rr|exact shape].
Qed.
Definition at_step G Q X t (mq:derives G(conditions Q))(model:derives G(A.model(normal_bound Q)X))(ih:derives G(before(C.property Q X)t)):derives G(C.at_code Q X t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 pose(f:=fun i=>6+i). match goal with |-derives ?J _=>assert(m:ArithmeticSourceModelWitnesses.extends G J f)by(intros B e;do 3 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact e)end.
 eapply(step _ (rename_parameters f Q)(rn f X)(rn f t)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[take m mq conditions_rename|take m model A.model_rename|
 pose proof(m _ ih)as i;rewrite ArithmeticInductionSyntax.before_rename,C.prop_ren in i;exact i|apply under,under,here|apply under,here|apply here].
Qed.
Theorem output G Q X t n k name raw h z (mq:derives G(conditions Q))(model:derives G(A.model(normal_bound Q)X))
 (size:derives G(Le t(normal_bound Q)))(kept:derives G(mem X t))(op:derives G(row Q n k(var name)t raw h z)):derives G(mem X z).
Proof.
 assert(all:derives G(All(C.property Q X))).
 {eapply ArithmeticStrongInduction.course_of_values;[apply C.at_bounded|apply all_intro,imp_intro].
  pose proof(renaming _ _ S mq)as mr;rewrite conditions_rename in mr. pose proof(renaming _ _ S model)as mm;rewrite A.model_rename in mm. eapply(at_step _ (rename_parameters S Q)(shift_term X)(Var 0));[apply under;exact mr|apply under;exact mm|rewrite <-C.past;apply here]. }
 pose proof(all_elim _ _ t all)as j;rewrite C.property_inst in j;exact(C.use _ _ _ _ _ _ _ _ _ _ j size kept op).
Qed.
End ArithmeticFusedPathDeclarationTreeRead.
Print Assumptions ArithmeticFusedPathDeclarationTreeRead.output.
